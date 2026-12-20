"""Tests for ``scripts.bridge``."""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import jsonschema
import pytest

import bridge
import ingest_cert
from bridge import _scan_unknown_certs, main
from tests.evidence_fixtures import evidence_generation, write_synthetic_v1_certificate
from ingest_cert import collect_unknown_atoms
from translator_acceptance import evaluate_replay_evidence, validate_replay_evidence

EXECUTION_SCHEMA = json.loads(
    (
        Path(__file__).resolve().parents[1]
        / "schema"
        / "bridge-execution.schema.json"
    ).read_text()
)
EXECUTION_VALIDATOR = jsonschema.Draft202012Validator(EXECUTION_SCHEMA)


def assert_execution_schema(execution: dict) -> None:
    EXECUTION_VALIDATOR.validate(execution)


def _atom(name: str, z3: str = "unknown") -> dict:
    return {
        "name": name,
        "requires": "x > 0",
        "ensures": "result >= x",
        "z3_check_result": z3,
        "status": "unknown" if z3 == "unknown" else "verified",
        "content_hash": "h",
        "proof_hash": "p",
        "dependencies": [],
        "effects": [],
        "evidence_generation": evidence_generation(),
        # mumei stamps the translator contract on every atom; without it
        # the bridge marks the atom stale instead of promoting it.
        "translator_version": bridge.TRANSLATOR_VERSION,
        "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
    }


def _lake_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def _have_lake() -> bool:
    return shutil.which("lake", path=_lake_env()["PATH"]) is not None


def _cert(file: str, atoms: list) -> dict:
    return {
        "version": "1.0",
        "timestamp": "1970-01-01T00:00:00Z",
        "mumei_version": "synthetic-v1-consumer-fixture",
        "z3_version": "synthetic-v1-consumer-fixture",
        "file": file,
        "atoms": atoms,
        "package_name": "x",
        "package_version": "0",
        "certificate_hash": "",
        "all_verified": False,
    }


def _synthetic_std_math_abs_fixture(tmp_path: Path) -> Path:
    source = Path(__file__).resolve().parent / "fixtures" / "std_math_abs.proof-cert.json"
    return write_synthetic_v1_certificate(
        tmp_path / "std_math_abs.synthetic-v1.proof-cert.json",
        json.loads(source.read_text()),
    )


def test_scan_unknown_certs_finds_only_unknown(tmp_path: Path):
    certs_dir = tmp_path / "std" / "certs"
    certs_dir.mkdir(parents=True)
    (certs_dir / "ok.json").write_text(
        json.dumps(_cert("std/ok.mm", [_atom("a", z3="unsat")]))
    )
    (certs_dir / "status_only.json").write_text(
        json.dumps(
            _cert(
                "std/status_only.mm",
                [
                    {
                        **_atom("status_only", z3="unsat"),
                        "status": "unknown",
                        "escalation_reason": "manual_review_requested",
                    }
                ],
            )
        )
    )
    (certs_dir / "todo.json").write_text(
        json.dumps(_cert("std/todo.mm", [_atom("b", z3="unknown")]))
    )
    (certs_dir / "class_unknown.json").write_text(
        json.dumps(
            _cert(
                "std/class_unknown.mm",
                [
                    {
                        **_atom("class_unknown", z3="unsat"),
                        "z3_result_class": "unknown",
                    }
                ],
            )
        )
    )
    found = _scan_unknown_certs(certs_dir)
    assert [p.name for p, _ in found] == [
        "class_unknown.json",
        "todo.json",
    ]


def test_select_proof_strategy_uses_translator_ir_lowering_rules():
    atom = SimpleNamespace(
        translator_ir={
            "lowering_rules": [
                "finite_field_lowering",
                "crypto_primitive_lowering",
                "implication_lowering",
            ],
            "proof_trace_hints": ["try finite-field closure lemmas"],
        }
    )

    strategy = bridge.select_proof_strategy(atom)

    assert strategy["strategy"] == "finite_field+crypto+implication"
    assert strategy["imports"] == [
        "MumeiLean.Algebra",
        "MumeiLean.Crypto",
        "MumeiLean.Quantifiers",
    ]
    assert "try finite-field closure lemmas" in strategy["hints"]


def test_resolve_mathlib_imports_from_lowering_rules():
    atom = SimpleNamespace(
        translator_ir={
            "lowering_rules": [
                "finite_field_lowering",
                "group_theory_lowering",
                "crypto_primitive_lowering",
            ]
        }
    )

    imports = bridge.resolve_mathlib_imports(atom)

    assert imports == [
        "import Mathlib.Algebra.Group.Basic",
        "import Mathlib.Data.Int.ModEq",
        "import Mathlib.Data.Nat.Totient",
        "import Mathlib.Data.ZMod.Basic",
    ]


def test_main_dry_run_writes_generated_files(tmp_path: Path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Gen",
            "--no-build",
        ]
    )
    assert rc == 0
    assert (out_dir / "Gen" / "Std" / "Math.lean").exists()


def test_main_dry_run_generates_theorems_for_unknown_only(tmp_path: Path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(
            _cert(
                "std/math.mm",
                [
                    _atom("open_obligation", z3="unknown"),
                    _atom("closed_obligation", z3="unsat"),
                ],
            )
        )
    )
    out_dir = tmp_path / "generated"

    rc = main(
        [
            "--cert",
            str(cert_path),
            "--out-dir",
            str(out_dir),
            "--module-prefix",
            "Gen",
            "--no-build",
        ]
    )

    assert rc == 0
    text = (out_dir / "Gen" / "Std" / "Math.lean").read_text(encoding="utf-8")
    assert "open_obligation_correct" in text
    assert "closed_obligation_correct" not in text


def test_main_dry_run_with_pilot_fixture(tmp_path: Path):
    """PR 3: end-to-end pilot of forall(..) + arr[i] translation.

    The fixture under ``tests/fixtures/pilot_proof_cert.json`` carries
    two ``unknown`` atoms (``pilot_array_identity``, ``pilot_array_offset``)
    whose contracts use the new ``forall`` and ``arr[i]`` shapes. A
    dry-run bridge invocation must produce a Lean source file that
    references both translated theorems and contains no UNK / sorry
    fallbacks for the contract bodies themselves.
    """
    fixture = (
        Path(__file__).resolve().parent / "fixtures" / "pilot_proof_cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    pilot_lean = out_dir / "Generated" / "Std" / "Pilot.lean"
    assert pilot_lean.exists(), f"expected {pilot_lean} to be written"
    text = pilot_lean.read_text()
    # Both atoms produced theorem declarations.
    assert "pilot_array_identity_correct" in text
    assert "pilot_array_offset_correct" in text
    # Translator emitted the new forall / arr[i] shapes (Unicode ∀ + parens).
    assert "∀ i : Int" in text
    # PR 4: ``arr`` is used in ``arr[i]`` position which lowers to
    # ``arr.get! i`` (List.get! semantics), so it must be typed as a
    # ``List Int``, not a scalar ``Int``. Otherwise the generated
    # theorem fails to type-check (cannot call ``.get!`` on an Int).
    assert "(arr : List Int)" in text, text
    # And the lowered ``arr.get! i`` form must appear in the body.
    assert "arr.get!" in text, text
    # Neither atom should be flagged as a partial / unproven translation:
    # both are entirely within the v1+forall+arr[i] surface.
    assert "TODO: unproven" not in text


def test_main_dry_run_with_len_function_contract(tmp_path: Path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(
            _cert(
                "std/functions.mm",
                [
                    {
                        **_atom("len_guard", z3="unknown"),
                        "requires": "n >= 0",
                        "ensures": "len(arr) >= n",
                    }
                ],
            )
        )
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (out_dir / "Generated" / "Std" / "Functions.lean").read_text()
    assert "open MumeiLean" in text
    assert "mumei_len arr" in text
    assert "TODO: unproven" not in text


def test_main_dry_run_with_body_semantics_fixture(tmp_path: Path):
    fixture = _synthetic_std_math_abs_fixture(tmp_path)
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (out_dir / "Generated" / "Std" / "Math" / "Abs.lean").read_text()
    assert "known_witness_used=true" not in text
    assert "h_body : result = absSaturatingResult x" in text
    assert "def absSaturatingResult (x : Int) : Int :=" in text
    assert "exact MumeiLean.StdMathAbs.abs_saturating_correct" not in text
    assert "sorry" not in text


def test_main_dry_run_with_bounded_mul_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "std_math_patterns_bounded_mul.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (out_dir / "Generated" / "Std" / "Math" / "Patterns.lean").read_text()
    assert "known_witness_used=true" not in text
    assert "def boundedMulWithOverflowCheckResult" in text
    assert "h_body : result = boundedMulWithOverflowCheckResult a b limit" in text
    assert "mumei_arith_deep" in text
    assert "sorry" not in text


def test_main_dry_run_with_perform_sequence_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "defi_invariants_perform_sequence.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (out_dir / "Generated" / "Defi" / "Invariants.lean").read_text()
    assert "known_witness_used=true" not in text
    assert "def ceiCompliantWithdrawResult (balance amount : Int) : Int :=" in text
    assert "balance - amount" in text
    assert (
        "h_body : result = ceiCompliantWithdrawResult balance amount" in text
    )
    assert "perform" not in text
    assert "sorry" not in text


def test_main_dry_run_with_let_sequence_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "concurrency_linear_ownership_let_sequence.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (
        out_dir / "Generated" / "Concurrency" / "Linear_ownership.lean"
    ).read_text()
    assert "known_witness_used=true" not in text
    assert "def moveOnceResult (buf : Int) : Int :=" in text
    assert "(mumei_len buf)" in text
    assert "h_body : result = moveOnceResult buf" in text
    assert "def readBeforeMoveResult (buf : Int) : Int :=" in text
    assert "h_body : result = readBeforeMoveResult buf" in text
    assert "let owned" not in text
    assert "sorry" not in text


def test_main_dry_run_with_nested_if_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "arithmetic_saturating_nested_if.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (
        out_dir / "Generated" / "Arithmetic" / "Saturating.lean"
    ).read_text()
    assert "known_witness_used=true" not in text
    assert "def clampToRangeResult (lo hi x : Int) : Int :=" in text
    assert "if x < lo then lo else if x > hi then hi else x" in text
    assert "h_body : result = clampToRangeResult lo hi x" in text
    assert "sorry" not in text


def test_main_dry_run_with_struct_projection_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "concurrency_task_struct_projection.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (
        out_dir / "Generated" / "Concurrency" / "Task_struct_capture_double_move_fail.lean"
    ).read_text()
    assert "known_witness_used=true" not in text
    # The struct param `p : Point` is replaced by the projected Int binder.
    assert "def takePointResult (p_x : Int) : Int :=" in text
    assert "(p_x ≥ 0) → (result ≥ 0)" in text
    assert "h_body : result = takePointResult p_x" in text
    assert ": Point" not in text
    assert "sorry" not in text


def test_main_dry_run_with_crypto_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "std_crypto_primitives_constant_time_eq.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (out_dir / "Generated" / "Std" / "Crypto" / "Primitives.lean").read_text()
    assert "known_witness_used=true" not in text
    assert "def constantTimeEqFlagResult" in text
    assert "if left = right then 1 else 0" in text
    assert "h_body : result = constantTimeEqFlagResult left right" in text
    assert "mumei_arith_deep" in text
    assert "sorry" not in text


def test_main_dry_run_with_finite_field_body_semantics_fixture(tmp_path: Path):
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "std_algebra_finite_field_ff_zero_eq_zero.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    text = (
        out_dir / "Generated" / "Std" / "Algebra" / "Finite_field.lean"
    ).read_text()
    assert "known_witness_used=true" not in text
    assert "def ffZeroEqZeroResult" in text
    assert "MumeiLean.Algebra.mumei_ff_zero p" in text
    assert "h_body : result = ffZeroEqZeroResult p" in text
    assert "MumeiLean.Algebra.ff_eq_refl 0 p" in text
    assert "sorry" not in text


def _semantic_anchor_fixture(name: str) -> Path:
    return Path(__file__).resolve().parent / "fixtures" / "semantic_anchor" / name


def _semantic_anchor_args(tmp_path: Path, replay_path: Path, out_cert: Path | None = None) -> list[str]:
    cert = write_synthetic_v1_certificate(
        tmp_path / "bounded_increment.synthetic-v1.proof-cert.json",
        json.loads(_semantic_anchor_fixture("bounded_increment.proof-cert.json").read_text()),
    )
    args = [
        "--cert", str(cert),
        "--out-dir", str(tmp_path / "generated"),
        "--module-prefix", "Generated",
        "--repo-dir", str(Path(__file__).resolve().parents[1]),
        "--replay-evidence", str(replay_path),
        "--canonical-contract-report", str(_semantic_anchor_fixture("bounded_increment.canonical-contract.json")),
        "--external-proofs", str(_semantic_anchor_fixture("bounded_increment.external-proofs.json")),
    ]
    if out_cert is not None:
        args.extend(["--lean-cert-out", str(out_cert)])
    else:
        args.append("--no-export")
    return args


def test_bounded_integer_anchor_dry_run_records_replayable_input_output_pair(tmp_path: Path):
    replay_path = tmp_path / "replay.json"
    rc = main(_semantic_anchor_args(tmp_path, replay_path) + ["--no-build"])

    assert rc == 0
    evidence = json.loads(replay_path.read_text())
    assert validate_replay_evidence(evidence) == []
    pair = evidence["pairs"][0]
    assert pair["canonical_contract"]["hash_algorithm"] == "sha256(canonical-contract-json-v1)"
    assert pair["semantic_anchor"]["status"] == "established"
    assert pair["proof_origin"]["kind"] == "agent_generated_candidate"
    assert "MumeiLean.Algebra.arith_add_upper_bound" in pair["output"]["theorem_source"]
    helper_names = {
        entry["name"] for entry in pair["semantic_anchor"]["bridge_inventory"]["entries"]
    }
    assert "arith_add_upper_bound" in helper_names

    result = evaluate_replay_evidence(evidence)["results"][0]
    assert result["semantic_correspondence"]["established"] is True
    assert result["kernel_acceptance"]["state"] == "not_run"
    assert result["certificate_promotion"]["state"] == "blocked"
    assert result["production_correctness_claim"] == "not_established"


def test_canonical_contract_report_duplicate_keys_fail_closed(tmp_path: Path):
    replay_path = tmp_path / "replay.json"
    duplicate_report = tmp_path / "duplicate-canonical.json"
    source = _semantic_anchor_fixture("bounded_increment.canonical-contract.json").read_text()
    duplicate_report.write_text(
        source.replace('"atoms": [', '"atoms": [], "atoms": [', 1),
        encoding="utf-8",
    )
    args = _semantic_anchor_args(tmp_path, replay_path)
    args[args.index("--canonical-contract-report") + 1] = str(duplicate_report)

    with pytest.raises(ValueError, match="duplicate JSON object key"):
        main(args + ["--no-build"])
    assert not replay_path.exists()


@pytest.mark.skipif(not _have_lake(),
                    reason="lake not on PATH; skipping live bridge E2E")
@pytest.mark.skipif(os.environ.get("MUMEI_LEAN_SKIP_LIVE") == "1",
                    reason="MUMEI_LEAN_SKIP_LIVE=1 set")
@pytest.mark.lake_available
def test_bounded_integer_anchor_bridge_e2e_replays_to_kernel_accepted_evidence(tmp_path: Path):
    replay_path = tmp_path / "replay.json"
    out_cert = tmp_path / "bounded_increment.lean-cert.json"
    repo_root = Path(__file__).resolve().parents[1]
    args = _semantic_anchor_args(tmp_path, replay_path, out_cert)
    args[args.index("--out-dir") + 1] = str(repo_root / "generated")

    rc = main(args)

    assert rc == 0
    exported = json.loads(out_cert.read_text())
    atom = next(a for a in exported["atoms"] if a["name"] == "bounded_increment")
    assert atom["z3_check_result"] == "lean_verified"
    assert atom["lean_metadata"]["lean_theorem_name"] == (
        "Generated.Pilot.Bounded_increment.bounded_increment_correct"
    )

    evidence = json.loads(replay_path.read_text())
    assert validate_replay_evidence(evidence) == []
    report = evaluate_replay_evidence(evidence)
    result = report["results"][0]
    assert result["kernel_acceptance"] == {"state": "passed", "accepted": True}
    assert result["axiom_audit"] == {"state": "passed", "passed": True}
    assert result["semantic_correspondence"] == {
        "state": "established",
        "established": True,
        "anchor_present": True,
        "anchor_current": True,
    }
    assert result["proof_origin"] == {
        "kind": "agent_generated_candidate",
        "agent_generated_candidate": True,
    }
    assert result["certificate_promotion"] == {"state": "permitted", "permitted": True}
    assert result["semantic_equivalence"]["established"] is False
    assert result["production_correctness_claim"] == "not_established"


@pytest.mark.skipif(not _have_lake(),
                    reason="lake not on PATH; skipping live bridge E2E")
@pytest.mark.skipif(os.environ.get("MUMEI_LEAN_SKIP_LIVE") == "1",
                    reason="MUMEI_LEAN_SKIP_LIVE=1 set")
@pytest.mark.lake_available
def test_body_semantics_bridge_e2e_exports_lean_verified(tmp_path: Path):
    fixture = _synthetic_std_math_abs_fixture(tmp_path)
    out_cert = tmp_path / "std_math_abs.lean-cert.json"
    repo_root = Path(__file__).resolve().parents[1]
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(repo_root / "generated"),
            "--repo-dir", str(repo_root),
            "--lean-cert-out", str(out_cert),
            "--module-prefix", "Generated",
        ]
    )
    assert rc == 0
    payload = json.loads(out_cert.read_text())
    atom = next(a for a in payload["atoms"] if a["name"] == "abs_saturating")
    assert atom["z3_check_result"] == "lean_verified"
    assert atom["status"] == "verified"
    assert atom["lean_metadata"]["lean_theorem_name"] == (
        "Generated.Std.Math.Abs.abs_saturating_correct"
    )
    assert atom["lean_metadata"]["known_witness_used"] is False


def test_body_semantics_export_path_marks_verified_with_clean_lake_log(
    tmp_path: Path, monkeypatch
):
    fixture = _synthetic_std_math_abs_fixture(tmp_path)
    out_cert = tmp_path / "std_math_abs.lean-cert.json"
    _patch_lake(monkeypatch, rc=0, log="")
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(tmp_path / "generated"),
            "--lean-cert-out", str(out_cert),
            "--module-prefix", "Generated",
        ]
    )
    assert rc == 0
    payload = json.loads(out_cert.read_text())
    atom = next(a for a in payload["atoms"] if a["name"] == "abs_saturating")
    assert atom["z3_check_result"] == "lean_verified"
    assert atom["lean_metadata"]["proof_path"].endswith(
        "Generated/Std/Math/Abs.lean"
    )
    assert atom["lean_metadata"]["lean_module"] == "Generated.Std.Math.Abs"
    assert (
        atom["lean_metadata"]["lean_theorem_name"]
        == "Generated.Std.Math.Abs.abs_saturating_correct"
    )
    assert atom["lean_metadata"]["known_witness_used"] is False


def test_candidate_status_accepts_generated_theorem_names():
    atom = SimpleNamespace(
        name="abs_saturating",
        module_key="std/math/abs",
        translator_version=bridge.TRANSLATOR_VERSION,
        bridge_lemma_hash=bridge.BRIDGE_LEMMA_HASH,
        manual_lemma_reason=None,
        is_partial_translation=False,
        requires_translation=SimpleNamespace(is_partial=False),
        ensures_translation=SimpleNamespace(is_partial=False),
        body_translation=None,
    )

    status = bridge._candidate_status(
        atom,
        ["Generated.Std.Math.Abs.abs_saturating_correct"],
        [],
    )

    assert status == "lean_verified"


@pytest.mark.parametrize(
    ("field", "value"),
    [
        ("translator_version", "stale-translator-version"),
        ("bridge_lemma_hash", "stale-bridge-lemma-hash"),
    ],
)
def test_stale_source_contract_is_not_lean_verified(
    tmp_path: Path,
    field: str,
    value: str,
):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(
            _cert(
                "std/math.mm",
                [
                    {
                        **_atom("inc", z3="unknown"),
                        field: value,
                    }
                ],
            )
        )
    )
    out_cert = tmp_path / "out.lean-cert.json"

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
            "--no-build",
        ]
    )

    assert rc == 0
    payload = json.loads(out_cert.read_text())
    atom = payload["atoms"][0]
    assert atom["z3_check_result"] == "unknown"
    assert atom["lean_metadata"]["status"] == "stale_translator"
    assert atom["lean_result_metadata"]["status"] == "stale_translator"


def test_stale_source_contract_both_fields_is_not_lean_verified(
    tmp_path: Path,
):
    """Both translator_version and bridge_lemma_hash stale at once must still
    resolve to stale_translator (not a partial/accidental promotion)."""
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(
            _cert(
                "std/math.mm",
                [
                    {
                        **_atom("inc", z3="unknown"),
                        "translator_version": "stale-translator-version",
                        "bridge_lemma_hash": "stale-bridge-lemma-hash",
                    }
                ],
            )
        )
    )
    out_cert = tmp_path / "out.lean-cert.json"

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
            "--no-build",
        ]
    )

    assert rc == 0
    payload = json.loads(out_cert.read_text())
    atom = payload["atoms"][0]
    assert atom["z3_check_result"] == "unknown"
    assert atom["lean_metadata"]["status"] == "stale_translator"
    assert atom["lean_result_metadata"]["status"] == "stale_translator"


def test_stale_lean_result_contract_is_not_lean_verified(
    tmp_path: Path,
    monkeypatch,
):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_cert = tmp_path / "out.lean-cert.json"
    monkeypatch.setattr(bridge, "TRANSLATOR_VERSION", "stale-translator-version")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
            "--no-build",
        ]
    )

    assert rc == 0
    payload = json.loads(out_cert.read_text())
    atom = payload["atoms"][0]
    assert atom["z3_check_result"] == "unknown"
    assert atom["lean_metadata"]["status"] == "stale_translator"
    assert atom["lean_metadata"]["translator_version"] == "stale-translator-version"


def test_main_scan_unknown_returns_zero_when_dir_empty(tmp_path: Path):
    rc = main(
        [
            "--scan-unknown", str(tmp_path),
            "--out-dir", str(tmp_path / "g"),
            "--no-build",
            "--no-export",
        ]
    )
    assert rc == 0


def test_main_scan_unknown_writes_summary_json(tmp_path: Path):
    """``--summary-json`` aggregates discovered unknown atoms by module."""
    certs_dir = tmp_path / "std" / "certs"
    certs_dir.mkdir(parents=True)
    (certs_dir / "list.json").write_text(
        json.dumps(
            _cert(
                "std/list.mm",
                [_atom("a", z3="unknown"), _atom("b", z3="unsat")],
            )
        )
    )
    (certs_dir / "math.json").write_text(
        json.dumps(_cert("std/math.mm", [_atom("c", z3="unknown")]))
    )
    summary = tmp_path / "summary.json"
    rc = main(
        [
            "--scan-unknown", str(tmp_path),
            "--out-dir", str(tmp_path / "g"),
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )
    assert rc == 0
    payload = json.loads(summary.read_text())
    assert payload["total_unknown"] == 2
    by_module = {m["module"]: m for m in payload["modules"]}
    assert set(by_module) == {"std/list", "std/math"}
    assert by_module["std/list"]["unknown_count"] == 1
    assert by_module["std/list"]["atoms"] == ["a"]
    assert by_module["std/math"]["unknown_count"] == 1
    assert by_module["std/math"]["atoms"] == ["c"]
    assert payload["harness_contract"]["policy"] == "mumei-lean-bridge-harness/v1"
    assert payload["harness_contract"]["input_kind"] == "scan_unknown"


def test_dual_check_dry_run_preserves_z3_state_and_reports_separate_counts(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
):
    cert_path = tmp_path / "mixed.json"
    unsat = _atom("unsat", z3="unsat")
    unknown = _atom("unknown")
    class_unknown = {
        **_atom("class_unknown", z3="unsat"),
        "z3_result_class": "unknown",
    }
    spurious = {
        **_atom("spurious", z3="unsat"),
        "escalation_reason": "spurious_candidate",
    }
    trusted = {**_atom("trusted", z3="skipped"), "status": "trusted"}
    cert_path.write_text(
        json.dumps(
            _cert(
                "std/math.mm",
                [unsat, unknown, class_unknown, spurious, trusted],
            )
        )
    )
    out_cert = tmp_path / "out.lean-cert.json"
    summary = tmp_path / "summary.json"

    rc = main(
        [
            "--cert",
            str(cert_path),
            "--out-dir",
            str(tmp_path / "generated"),
            "--repo-dir",
            str(tmp_path / "project"),
            "--lean-cert-out",
            str(out_cert),
            "--summary-json",
            str(summary),
            "--no-build",
            "--dual-check",
        ]
    )

    assert rc == 0
    exported = json.loads(out_cert.read_text())
    by_name = {atom["name"]: atom for atom in exported["atoms"]}
    assert by_name["unsat"]["z3_check_result"] == "unsat"
    assert by_name["unsat"]["status"] == "verified"
    assert by_name["unsat"]["lean_dual_check"]["status"] != "lean_verified"
    assert "lean_result_metadata" not in by_name["unsat"]
    assert by_name["unknown"]["z3_check_result"] == "unknown"
    assert "lean_dual_check" not in by_name["unknown"]
    for name in ("class_unknown", "spurious"):
        assert by_name[name]["z3_check_result"] == "unsat"
        assert "lean_dual_check" not in by_name[name]
    assert by_name["trusted"] == trusted
    payload = json.loads(summary.read_text())
    assert payload["total_unknown"] == 3
    assert payload["dual_checked"] == 1
    assert payload["dual_check_passed"] == 0
    assert payload["modules"][0]["unknown_count"] == 3
    assert payload["modules"][0]["dual_checked"] == 1
    assert payload["modules"][0]["dual_check_passed"] == 0
    assert payload["details"][0]["lean_fallback"]["attempted"] == 3
    assert payload["details"][0]["dual_checked"] == 1
    assert payload["details"][0]["dual_check_passed"] == 0
    assert payload["metrics"]["escalation_attempts"] == 3
    assert set(payload["metrics"]["by_atom"]) == {
        "unknown",
        "class_unknown",
        "spurious",
    }
    assert any(
        "verified Z3-unsat atoms" in contract
        for contract in payload["harness_contract"]["artifact_contracts"]
    )
    assert any(
        "lean_dual_check" in contract
        for contract in payload["harness_contract"]["artifact_contracts"]
    )
    assert "dual checks: 1 checked, 0 passed" in capsys.readouterr().out


@pytest.mark.parametrize("include_z3_unsat", [False, True])
def test_dual_check_candidates_do_not_pollute_escalation_metrics(include_z3_unsat):
    payload = _cert(
        "std/math.mm",
        [
            _atom("unknown"),
            {
                **_atom("class_unknown", z3="unsat"),
                "z3_result_class": "unknown",
            },
            {
                **_atom("spurious", z3="unsat"),
                "escalation_reason": "spurious_candidate",
            },
            _atom("unsat", z3="unsat"),
            {**_atom("trusted", z3="skipped"), "status": "trusted"},
        ],
    )
    atoms = collect_unknown_atoms(payload, include_z3_unsat=include_z3_unsat)
    metadata = {atom.name: {"status": "lean_verified"} for atom in atoms}

    metrics = bridge._aggregate_metrics([metadata], [atoms])

    assert metrics["escalation_attempts"] == 3
    assert metrics["lean_successes"] == 3
    assert set(metrics["by_atom"]) == {"unknown", "class_unknown", "spurious"}
    for grouping in (
        "by_failure_reason",
        "by_logic_fragment",
        "by_z3_result_class",
    ):
        assert sum(bucket["attempts"] for bucket in metrics[grouping].values()) == 3

    assert bridge._dual_check_summary_counts([atoms], [metadata]) == (
        int(include_z3_unsat),
        0,
    )
    detail = bridge._summary_details(
        [(Path("std/math.mm"), payload)],
        [metadata],
        [atoms],
        dual_check=include_z3_unsat,
    )[0]
    if include_z3_unsat:
        assert detail["dual_checked"] == 1
        assert detail["dual_check_passed"] == 0
    else:
        assert "dual_checked" not in detail


def test_dual_check_passes_are_reported_per_module():
    payload = _cert("std/math.mm", [_atom("dual", z3="unsat")])
    atoms = collect_unknown_atoms(payload, include_z3_unsat=True)
    metadata = {
        "dual": {
            "status": "lean_verified",
            "translator_version": bridge.TRANSLATOR_VERSION,
            "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
            "axiom_audit": "passed",
            "kernel_axioms": [],
        }
    }
    summary = {
        "modules": [
            {"module": "std/math", "dual_checked": 1, "dual_check_passed": 0}
        ]
    }

    bridge._update_dual_check_summary(summary, [atoms], [metadata])

    assert summary["dual_checked"] == 1
    assert summary["dual_check_passed"] == 1
    assert summary["modules"][0]["dual_checked"] == 1
    assert summary["modules"][0]["dual_check_passed"] == 1


def test_stale_known_witness_is_not_counted_as_a_passed_dual_check(
    tmp_path: Path,
):
    stale_atom = {
        **_atom("abs_saturating", z3="unsat"),
        "translator_version": "old-translator",
    }
    payload = _cert("std/math.mm", [stale_atom])
    atoms = collect_unknown_atoms(payload, include_z3_unsat=True)
    metadata = {
        "abs_saturating": {
            "status": "lean_verified",
            "translator_version": bridge.TRANSLATOR_VERSION,
            "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
            "theorem_name": "abs_saturating_correct",
            "known_witness_used": True,
            "axiom_audit": "passed",
            "kernel_axioms": ["propext"],
        }
    }

    summary = {"modules": [{"module": "std/math", "dual_checked": 1}]}
    bridge._update_dual_check_summary(summary, [atoms], [metadata])
    details = bridge._summary_details(
        [(tmp_path / "math.json", payload)],
        [metadata],
        [atoms],
        dual_check=True,
    )
    exported = bridge.upgrade_certificate(
        {
            "file": "std/math.mm",
            "candidates": [stale_atom],
            "summary": {},
        },
        ["abs_saturating"],
        [],
        "lean",
        atom_metadata=metadata,
        known_witness_override=["abs_saturating"],
        dual_check=True,
    )
    upgraded = bridge.upgrade_certificate(
        payload,
        ["abs_saturating"],
        [],
        "lean",
        atom_metadata=metadata,
        known_witness_override=["abs_saturating"],
        dual_check=True,
    )

    assert summary["dual_check_passed"] == 0
    assert summary["modules"][0]["dual_check_passed"] == 0
    assert details[0]["dual_check_passed"] == 0
    assert exported["summary"]["dual_check_passed"] == 0
    assert (
        upgraded["atoms"][0]["lean_dual_check"]["status"]
        == "stale_translator"
    )
    assert (
        exported["candidates"][0]["lean_dual_check"]["status"]
        == "stale_translator"
    )


def test_main_scan_unknown_writes_empty_summary_when_dir_empty(tmp_path: Path):
    """Empty scans still produce a summary so CI artefacts are stable."""
    summary = tmp_path / "summary.json"
    rc = main(
        [
            "--scan-unknown", str(tmp_path),
            "--out-dir", str(tmp_path / "g"),
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )
    assert rc == 0
    payload = json.loads(summary.read_text())
    assert payload["total_unknown"] == 0
    assert payload["modules"] == []
    assert payload["ci_mode_fallback"] is False
    assert payload["harness_contract"]["policy"] == "mumei-lean-bridge-harness/v1"
    assert payload["harness_contract"]["producer_capabilities"] == {
        "execution_object_schema_versions": [1]
    }
    assert_execution_schema(payload["execution"])
    assert payload["execution"] == {
        "schema_version": 1,
        "input_state": "no_candidates",
        "operational_state": "completed",
        "build_state": "not_applicable",
        "certificate_output_state": "not_requested",
        "promotion_state": "no_candidates",
    }


def _patch_lake(monkeypatch, rc: int, log: str) -> None:
    """Replace :func:`bridge._run_lake_build` with a deterministic stub."""

    def fake_run(repo_dir: Path, log_path: Path) -> tuple[int, float]:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(log)
        return rc, 0.5

    monkeypatch.setattr(bridge, "_run_lake_build", fake_run)

    def fake_module_rebuild(
        _repo_dir: Path, _module: str, log_path: Path
    ) -> bool:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text("")
        return True

    monkeypatch.setattr(
        bridge, "_rebuild_module_for_audit", fake_module_rebuild
    )

    def fake_audit(
        _repo_dir: Path,
        _modules: list[str],
        theorems: list[str],
        _log_path: Path,
        _timeout_s: float,
    ) -> dict[str, dict]:
        return {
            theorem: {"status": "passed", "axioms": [], "disallowed": []}
            for theorem in theorems
        }

    monkeypatch.setattr(bridge, "run_axiom_audit", fake_audit)


def test_run_lake_build_uses_pinned_toolchain_when_elan_available(
    tmp_path: Path, monkeypatch
):
    (tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.15.0\n")
    log_path = tmp_path / "lake_build.log"
    calls: list[list[str]] = []

    def fake_which(name: str) -> str | None:
        return f"/mock/bin/{name}" if name in {"elan", "lake"} else None

    def fake_run(cmd, cwd, capture_output, text):  # noqa: ANN001
        calls.append(cmd)
        assert cwd == tmp_path
        assert capture_output is True
        assert text is True
        return subprocess.CompletedProcess(cmd, 0, stdout="ok\n", stderr="")

    monkeypatch.setattr(bridge.shutil, "which", fake_which)
    monkeypatch.setattr(bridge.subprocess, "run", fake_run)

    rc, elapsed = bridge._run_lake_build(tmp_path, log_path)
    assert rc == 0
    assert elapsed is not None and elapsed >= 0
    assert calls == [["/mock/bin/elan", "run", "leanprover/lean4:v4.15.0", "lake", "build"]]
    assert log_path.read_text() == "ok\n"


def test_run_lake_build_falls_back_to_lake_without_toolchain(
    tmp_path: Path, monkeypatch
):
    log_path = tmp_path / "lake_build.log"
    calls: list[list[str]] = []

    def fake_which(name: str) -> str | None:
        return "/mock/bin/lake" if name == "lake" else None

    def fake_run(cmd, cwd, capture_output, text):  # noqa: ANN001
        calls.append(cmd)
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="done\n")

    monkeypatch.setattr(bridge.shutil, "which", fake_which)
    monkeypatch.setattr(bridge.subprocess, "run", fake_run)

    rc, elapsed = bridge._run_lake_build(tmp_path, log_path)
    assert rc == 0
    assert elapsed is not None and elapsed >= 0
    assert calls == [["lake", "build"]]
    assert log_path.read_text() == "done\n"


def test_run_lake_build_reports_no_timing_when_lake_missing(
    tmp_path: Path, monkeypatch
):
    log_path = tmp_path / "lake_build.log"
    monkeypatch.setattr(bridge.shutil, "which", lambda name: None)

    rc, elapsed = bridge._run_lake_build(tmp_path, log_path)

    assert rc == 127
    assert elapsed is None


def test_escalation_timing_propagates_to_metadata_and_summary(
    tmp_path: Path, monkeypatch
):
    """The measured `lake build` time reaches mumei's benchmark surface."""
    bundle_path = tmp_path / "vstd_settlement.escalation-bundle.json"
    bundle_path.write_text(
        json.dumps(
            {
                "version": "1.0",
                "file": "std/settlement.mm",
                "summary": {},
                "candidates": [
                    {
                        **_atom("balance_conservation", z3="unknown"),
                        "requires": "amount > 0 && from_balance >= amount",
                        "ensures": "from_balance - amount >= 0",
                        "z3_result_class": "unknown",
                        "escalation_reason": "z3_unknown",
                        "logic_fragment_tags": ["linear_arithmetic"],
                    }
                ],
            }
        )
    )
    out_cert = tmp_path / "out.lean-cert.json"
    summary = tmp_path / "summary.json"
    _patch_lake(monkeypatch, rc=0, log="")

    rc = main(
        [
            "--escalation-bundle", str(bundle_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
            "--summary-json", str(summary),
        ]
    )

    assert rc == 0
    candidate = json.loads(out_cert.read_text())["candidates"][0]
    assert candidate["lean_result_metadata"]["lean_solver_time_s"] == 0.5
    assert json.loads(summary.read_text())["lean_fallback"][
        "lean_solver_time_s"
    ] == 0.5


def test_escalation_timing_is_none_on_dry_run(tmp_path: Path):
    bundle_path = tmp_path / "vstd_settlement.escalation-bundle.json"
    bundle_path.write_text(
        json.dumps(
            {
                "version": "1.0",
                "file": "std/settlement.mm",
                "summary": {},
                "candidates": [
                    {
                        **_atom("balance_conservation", z3="unknown"),
                        "requires": "amount > 0",
                        "ensures": "amount >= 0",
                        "z3_result_class": "unknown",
                        "escalation_reason": "z3_unknown",
                    }
                ],
            }
        )
    )
    summary = tmp_path / "summary.json"

    rc = main(
        [
            "--escalation-bundle", str(bundle_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )

    assert rc == 0
    payload = json.loads(summary.read_text())
    assert payload["lean_fallback"]["lean_solver_time_s"] is None


def test_verify_known_witnesses_requires_canonical_module(
    tmp_path: Path, monkeypatch
):
    source = tmp_path / "MumeiLean" / "StdMathAbs.lean"
    source.parent.mkdir(parents=True)
    source.write_text(
        "theorem abs_saturating_correct : True := by trivial\n"
        "theorem list_length_correct : True := by trivial\n"
    )
    calls: list[list[str]] = []

    def fake_which(name: str) -> str | None:
        return "/mock/bin/lake" if name == "lake" else None

    def fake_run(cmd, cwd, capture_output, text):  # noqa: ANN001
        calls.append(cmd)
        assert cwd == tmp_path
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(bridge.shutil, "which", fake_which)
    monkeypatch.setattr(bridge.subprocess, "run", fake_run)

    proved = bridge._verify_known_witnesses(
        [
            SimpleNamespace(name="abs_saturating", module_key="custom/math"),
            SimpleNamespace(name="list_length", module_key="std/list"),
        ],
        tmp_path,
        tmp_path / "logs",
        "Generated",
    )

    assert proved == [("std/list", "list_length")]
    assert calls == [
        ["lake", "build", "MumeiLean.StdMathAbs"],
        ["lake", "build", "Generated.Std.List"],
    ]


def test_verify_known_witnesses_builds_domain_witness_modules(
    tmp_path: Path, monkeypatch
):
    witnesses = [
        ("balance_conservation", "std/finance/settlement", "MumeiLean.Settlement"),
        (
            "trace_balance_conservation",
            "std/finance/settlement",
            "MumeiLean.Settlement",
        ),
        (
            "no_settlement_without_validate",
            "std/finance/settlement",
            "MumeiLean.Settlement",
        ),
        (
            "no_reentrancy_after_withdraw",
            "std/contract/vault",
            "MumeiLean.SmartContract",
        ),
        (
            "withdraw_preserves_other_balance",
            "std/contract/vault",
            "MumeiLean.SmartContract",
        ),
        (
            "withdraw_amount_nonnegative_bound",
            "std/contract/vault",
            "MumeiLean.SmartContract",
        ),
        (
            "nlae_vault_withdraw_amount_nonnegative_bound",
            "examples/nlae_integration_demo",
            "MumeiLean.SmartContract",
        ),
        (
            "nlae_vault_no_negative_withdraw",
            "examples/nlae_integration_demo",
            "MumeiLean.SmartContract",
        ),
        ("add_bounded", "std/math/patterns", "MumeiLean.Patterns"),
        ("transfer_preserves_sum", "std/math/patterns", "MumeiLean.Patterns"),
    ]
    for module in {module for _, _, module in witnesses}:
        source = tmp_path / Path(*module.split(".")).with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        theorem_lines = [
            f"theorem {name} : True := by trivial\n"
            for name, _, witness_module in witnesses
            if witness_module == module
        ]
        source.write_text("".join(theorem_lines))
    calls: list[list[str]] = []

    def fake_which(name: str) -> str | None:
        return "/mock/bin/lake" if name == "lake" else None

    def fake_run(cmd, cwd, capture_output, text):  # noqa: ANN001
        calls.append(cmd)
        assert cwd == tmp_path
        assert capture_output is True
        assert text is True
        return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

    monkeypatch.setattr(bridge.shutil, "which", fake_which)
    monkeypatch.setattr(bridge.subprocess, "run", fake_run)

    proved = bridge._verify_known_witnesses(
        [
            SimpleNamespace(name=name, module_key=module_key)
            for name, module_key, _ in witnesses
        ],
        tmp_path,
        tmp_path / "logs",
        "Generated",
    )

    assert set(proved) == {(module_key, name) for name, module_key, _ in witnesses}
    assert calls == [
        ["lake", "build", "MumeiLean.Patterns"],
        ["lake", "build", "MumeiLean.Settlement"],
        ["lake", "build", "MumeiLean.SmartContract"],
        ["lake", "build", "Generated.Examples.Nlae_integration_demo"],
        ["lake", "build", "Generated.Std.Contract.Vault"],
        ["lake", "build", "Generated.Std.Finance.Settlement"],
        ["lake", "build", "Generated.Std.Math.Patterns"],
    ]


def test_known_witness_adds_partial_atom_to_proved_payload(
    tmp_path: Path, monkeypatch
):
    cert_path = tmp_path / "cert.json"
    atom = {
        **_atom("list_length", z3="unknown"),
        "requires": "foo(x)",
        "ensures": "result >= 0",
    }
    cert_path.write_text(json.dumps(_cert("std/list.mm", [atom])))
    out_cert = tmp_path / "out.lean-cert.json"
    _patch_lake(monkeypatch, rc=1, log="error: cannot resolve dependency 'mathlib'\n")
    monkeypatch.setattr(
        bridge,
        "_verify_known_witnesses",
        lambda atoms, repo_dir, log_dir, module_prefix: [
            ("std/list", "list_length")
        ],
    )

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
        ]
    )

    assert rc == 1
    upgraded = json.loads(out_cert.read_text())
    list_length = next(a for a in upgraded["atoms"] if a["name"] == "list_length")
    assert list_length["z3_check_result"] == "lean_verified"
    assert list_length["lean_metadata"]["status"] == "lean_verified"


def test_main_escalation_bundle_exports_metrics_and_metadata(
    tmp_path: Path, monkeypatch
):
    bundle_path = tmp_path / "math.escalation-bundle.json"
    bundle_path.write_text(
        json.dumps(
            {
                "version": "1.0",
                "file": "std/math.mm",
                "summary": {},
                "candidates": [
                    {
                        **_atom("inc", z3="unknown"),
                        "z3_result_class": "unknown",
                        "escalation_reason": "z3_unknown",
                        "logic_fragment_tag": "quantified_formula",
                        "logic_fragment_tags": ["quantifier_alternation"],
                    }
                ],
            }
        )
    )
    out_cert = tmp_path / "out.lean-cert.json"
    summary = tmp_path / "summary.json"
    _patch_lake(monkeypatch, rc=0, log="")

    rc = main(
        [
            "--ingest-bundle", str(bundle_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
            "--summary-json", str(summary),
        ]
    )

    assert rc == 0
    upgraded = json.loads(out_cert.read_text())
    candidate = upgraded["candidates"][0]
    assert candidate["z3_check_result"] == "lean_verified"
    assert candidate["lean_metadata"]["status"] == "lean_verified"
    assert candidate["lean_metadata"]["z3_result_class"] == "unknown"
    assert candidate["lean_metadata"]["escalation_reason"] == "z3_unknown"
    assert candidate["lean_metadata"]["logic_fragment_tag"] == "quantified_formula"
    assert candidate["lean_metadata"]["logic_fragment_tags"] == ["quantifier_alternation"]
    assert candidate["lean_result_metadata"]["status"] == "lean_verified"
    assert "escalation_reason=z3_unknown" in candidate["lean_metadata"]["diagnostics"]
    assert json.loads(upgraded["harness_contract"])["policy"] == "mumei-lean-bridge-harness/v1"
    assert candidate["lean_metadata"]["harness"]["failure_taxonomy"] == "proved"
    metrics = json.loads(summary.read_text())["metrics"]
    assert metrics["escalation_attempts"] == 1
    assert metrics["lean_successes"] == 1
    assert metrics["by_logic_fragment"]["quantifier_alternation"]["success_rate"] == 1.0
    assert metrics["by_z3_result_class"]["unknown"]["success_rate"] == 1.0


def test_main_escalation_bundle_defaults_lean_cert_out(
    tmp_path: Path, monkeypatch
):
    bundle_path = tmp_path / "vstd_settlement.escalation-bundle.json"
    bundle_path.write_text(
        json.dumps(
            {
                "version": "1.0",
                "file": "std/settlement.mm",
                "summary": {},
                "candidates": [
                    {
                        **_atom("balance_conservation", z3="unknown"),
                        "requires": "amount > 0 && from_balance >= amount",
                        "ensures": "(from_balance - amount) + (to_balance + amount) == from_balance + to_balance",
                        "z3_result_class": "unknown",
                        "escalation_reason": "z3_unknown_global_balance_conservation",
                        "logic_fragment_tags": ["linear_arithmetic", "settlement"],
                    }
                ],
            }
        )
    )
    _patch_lake(monkeypatch, rc=0, log="")
    monkeypatch.chdir(tmp_path)

    rc = main(["--escalation-bundle", str(bundle_path)])

    assert rc == 0
    out_cert = tmp_path / "out" / "vstd_settlement.lean-cert.json"
    candidate = json.loads(out_cert.read_text())["candidates"][0]
    assert candidate["z3_check_result"] == "lean_verified"


def test_main_escalation_bundle_includes_solver_heatmap_metadata(
    tmp_path: Path, monkeypatch
):
    bundle_path = tmp_path / "math.escalation-bundle.json"
    bundle_path.write_text(
        json.dumps(
            {
                "version": "1.0",
                "file": "std/math.mm",
                "summary": {},
                "candidates": [
                    {
                        **_atom("mul_loop", z3="unknown"),
                        "escalation_reason": "z3_unknown",
                    }
                ],
            }
        )
    )
    out_dir = tmp_path / "generated"
    (tmp_path / "mul_loop_heatmap.json").write_text(
        json.dumps(
            {
                "atom_name": "mul_loop",
                "total_time_ms": 50,
                "total_rlimit": 100,
                "timeout_reason": "z3_unknown",
                "constraints": [
                    {"constraint_id": "cheap", "rlimit_consumed": 5, "time_ms": 1},
                    {"constraint_id": "expensive", "rlimit_consumed": 95, "time_ms": 49},
                ],
            }
        )
    )
    out_cert = tmp_path / "out.lean-cert.json"
    _patch_lake(monkeypatch, rc=0, log="")

    rc = main(
        [
            "--escalation-bundle", str(bundle_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
        ]
    )

    assert rc == 0
    metadata = json.loads(out_cert.read_text())["candidates"][0]["lean_metadata"]
    assert metadata["solver_heatmap"]["total_rlimit"] == 100
    assert "solver_heatmap_available=true" in metadata["diagnostics"]
    assert "top_constraints=expensive(95),cheap(5)" in metadata["diagnostics"]


def test_main_marks_all_failed_when_lake_returns_nonzero_with_unrecognised_log(
    tmp_path: Path, monkeypatch
):
    """rc != 0 + no recognised diagnostic must NOT yield ``lean_verified``.

    Regression for the bug at scripts/bridge.py:228 where a non-zero
    ``lake build`` exit accompanied by an infrastructure-level error
    that does not match ``_ERROR_RE`` (e.g. ``error: cannot resolve
    dependency 'mathlib'`` — no leading ``file:line:col:``) silently
    fell through and marked every atom as ``lean_verified``.
    """
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_cert = tmp_path / "out.lean-cert.json"
    _patch_lake(monkeypatch, rc=1, log="error: cannot resolve dependency 'mathlib'\n")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
        ]
    )
    assert rc != 0
    upgraded = json.loads(out_cert.read_text())
    inc = next(a for a in upgraded["atoms"] if a["name"] == "inc")
    assert inc["z3_check_result"] == "unknown"
    assert inc["status"] != "verified"


def test_main_does_not_falsely_mark_when_lake_missing(
    tmp_path: Path, monkeypatch
):
    """rc==127 must mark all lifted atoms as failed, not ``lean_verified``."""
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_cert = tmp_path / "out.lean-cert.json"
    _patch_lake(monkeypatch, rc=127, log="")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
        ]
    )
    assert rc == 127
    upgraded = json.loads(out_cert.read_text())
    inc = next(a for a in upgraded["atoms"] if a["name"] == "inc")
    assert inc["z3_check_result"] == "unknown"


def test_main_lake_missing_no_export_is_build_failure(
    tmp_path: Path, monkeypatch
):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_dir = tmp_path / "generated"
    summary = tmp_path / "summary.json"
    _patch_lake(monkeypatch, rc=127, log="")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--no-export",
        ]
    )

    assert rc == 127
    assert (out_dir / "Generated" / "Std" / "Math.lean").exists()
    execution = json.loads(summary.read_text())["execution"]
    assert execution["build_state"] == "toolchain_missing"
    assert execution["certificate_output_state"] == "not_requested"
    assert execution["promotion_state"] == "not_run"
    failure_report = json.loads((out_dir / "lake_build_failures.json").read_text())
    assert failure_report["failure_classes"] == ["lake_toolchain_missing"]


@pytest.mark.parametrize("no_export", [False, True])
def test_main_ci_mode_falls_back_on_lake_failure(
    tmp_path: Path, monkeypatch, capsys, no_export: bool
):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    summary = tmp_path / "summary.json"
    out_dir = tmp_path / "generated"
    _patch_lake(monkeypatch, rc=1, log="error: cannot resolve dependency 'mathlib'\n")

    argv = [
        "--cert", str(cert_path),
        "--out-dir", str(out_dir),
        "--module-prefix", "Generated",
        "--summary-json", str(summary),
        "--ci-mode",
    ]
    if no_export:
        argv.append("--no-export")
    else:
        argv.extend(["--lean-cert-out", str(tmp_path / "out.lean-cert.json")])

    rc = main(argv)

    assert rc == 0
    assert (out_dir / "Generated" / "Std" / "Math.lean").exists()
    assert not (tmp_path / "out.lean-cert.json").exists()
    payload = json.loads(summary.read_text())
    assert payload["ci_mode_fallback"] is True
    assert payload["total_unknown"] == 1
    assert payload["execution"]["operational_state"] == "degraded"
    assert payload["execution"]["build_state"] == "failed"
    assert payload["execution"]["certificate_output_state"] == (
        "not_requested" if no_export else "skipped_build_failure"
    )
    assert payload["execution"]["promotion_state"] == "not_run"
    assert "--ci-mode is deprecated" in capsys.readouterr().err


def test_execution_object_successful_strict_run(tmp_path: Path, monkeypatch):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    summary = tmp_path / "summary.json"
    out_cert = tmp_path / "out.lean-cert.json"
    _patch_lake(monkeypatch, rc=0, log="")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_cert),
            "--summary-json", str(summary),
        ]
    )

    assert rc == 0
    assert out_cert.exists()
    execution = json.loads(summary.read_text())["execution"]
    assert_execution_schema(execution)
    assert execution == {
        "schema_version": 1,
        "input_state": "candidates_found",
        "operational_state": "completed",
        "build_state": "success",
        "certificate_output_state": "written",
        "promotion_state": "complete",
    }


def test_invalid_input_writes_early_exit_execution_object(tmp_path: Path):
    cert_path = tmp_path / "broken.json"
    cert_path.write_text("{not json")
    summary = tmp_path / "summary.json"

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )

    assert rc == 2
    payload = json.loads(summary.read_text())
    assert payload["input_error"]["kind"] == "invalid_input"
    assert_execution_schema(payload["execution"])
    assert payload["execution"] == {
        "schema_version": 1,
        "input_state": "invalid_input",
        "operational_state": "input_rejected",
        "build_state": "not_applicable",
        "certificate_output_state": "not_applicable",
        "promotion_state": "not_applicable",
    }


def test_missing_scan_root_is_invalid_input(tmp_path: Path):
    summary = tmp_path / "summary.json"
    missing = tmp_path / "missing-mumei"

    rc = main(
        [
            "--scan-unknown", str(missing),
            "--out-dir", str(tmp_path / "generated"),
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )

    assert rc == 2
    payload = json.loads(summary.read_text())
    assert payload["execution"]["input_state"] == "invalid_input"
    assert payload["execution"]["operational_state"] == "input_rejected"


def test_file_scan_root_is_invalid_input(tmp_path: Path):
    scan_root = tmp_path / "not-a-directory"
    scan_root.write_text("{}")
    summary = tmp_path / "summary.json"

    rc = main(
        [
            "--scan-unknown", str(scan_root),
            "--out-dir", str(tmp_path / "generated"),
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )

    assert rc == 2
    payload = json.loads(summary.read_text())
    assert payload["execution"]["input_state"] == "invalid_input"
    assert payload["execution"]["operational_state"] == "input_rejected"


def test_malformed_external_proofs_are_invalid_input(tmp_path: Path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    external_proofs = tmp_path / "external-proofs.json"
    external_proofs.write_text("{not json")
    summary = tmp_path / "summary.json"

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--summary-json", str(summary),
            "--external-proofs", str(external_proofs),
            "--no-build",
            "--no-export",
        ]
    )

    assert rc == 2
    payload = json.loads(summary.read_text())
    assert payload["execution"]["input_state"] == "invalid_input"
    assert payload["execution"]["operational_state"] == "input_rejected"
    assert "external proofs" in payload["input_error"]["message"]


def test_no_build_no_export_is_explicit_diagnostic_success(tmp_path: Path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    summary = tmp_path / "summary.json"

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--no-build",
            "--no-export",
        ]
    )

    assert rc == 0
    execution = json.loads(summary.read_text())["execution"]
    assert execution["operational_state"] == "completed"
    assert execution["build_state"] == "not_requested"
    assert execution["certificate_output_state"] == "not_requested"
    assert execution["promotion_state"] == "not_run"


def test_no_build_certificate_output_is_diagnostic_not_promotion(tmp_path: Path):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    summary = tmp_path / "summary.json"
    out_cert = tmp_path / "out.lean-cert.json"

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--lean-cert-out", str(out_cert),
            "--no-build",
        ]
    )

    assert rc == 0
    execution = json.loads(summary.read_text())["execution"]
    assert execution["certificate_output_state"] == "written"
    assert execution["promotion_state"] == "not_run"
    inc = json.loads(out_cert.read_text())["atoms"][0]
    assert inc["z3_check_result"] == "unknown"


def test_partial_only_candidate_lake_failure_is_strict_failure(
    tmp_path: Path, monkeypatch
):
    atom = {
        **_atom("partial_inc", z3="unknown"),
        "requires": "foo(x)",
        "ensures": "result >= 0",
    }
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(json.dumps(_cert("std/math.mm", [atom])))
    summary = tmp_path / "summary.json"
    out_cert = tmp_path / "out.lean-cert.json"
    out_dir = tmp_path / "generated"
    _patch_lake(monkeypatch, rc=1, log="error: cannot resolve dependency 'mathlib'\n")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--lean-cert-out", str(out_cert),
        ]
    )

    assert rc == 1
    execution = json.loads(summary.read_text())["execution"]
    assert execution["build_state"] == "failed"
    assert execution["certificate_output_state"] == "written"
    assert execution["promotion_state"] == "none"
    failure_report = json.loads((out_dir / "lake_build_failures.json").read_text())
    assert failure_report["failure_classes"] == ["lake_or_infrastructure_failure"]
    assert out_cert.exists()


def test_partial_only_candidate_lake_success_reports_incomplete_evidence(
    tmp_path: Path, monkeypatch
):
    atom = {
        **_atom("partial_inc", z3="unknown"),
        "requires": "foo(x)",
        "ensures": "result >= 0",
    }
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(json.dumps(_cert("std/math.mm", [atom])))
    summary = tmp_path / "summary.json"
    _patch_lake(monkeypatch, rc=0, log="")

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--lean-cert-out", str(tmp_path / "out.lean-cert.json"),
        ]
    )

    assert rc == 0
    execution = json.loads(summary.read_text())["execution"]
    assert execution["build_state"] == "success"
    assert execution["certificate_output_state"] == "written"
    assert execution["promotion_state"] == "none"


def test_generated_proof_failure_is_classified_separately(
    tmp_path: Path, monkeypatch
):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_dir = tmp_path / "generated"
    summary = tmp_path / "summary.json"
    log = (
        "Generated/Std/Math.lean:1:0: theorem inc_correct\n"
        "Generated/Std/Math.lean:1:0: warning: declaration uses 'sorry'\n"
    )
    _patch_lake(monkeypatch, rc=0, log=log)

    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--summary-json", str(summary),
            "--lean-cert-out", str(tmp_path / "out.lean-cert.json"),
        ]
    )

    assert rc == 0
    failure_report = json.loads((out_dir / "lake_build_failures.json").read_text())
    assert failure_report["failure_classes"] == ["generated_proof_failure"]
    execution = json.loads(summary.read_text())["execution"]
    assert execution["build_state"] == "success"
    assert execution["promotion_state"] == "none"


def test_main_attributes_failures_per_payload_in_multi_cert_mode(
    tmp_path: Path, monkeypatch
):
    """Same-named atoms across payloads must not cross-contaminate.

    Two scanned certificates each define an atom called ``inc``. Only
    payload A's ``inc_correct`` (in ``Generated/Std/Math.lean``) emits a
    ``sorry`` warning; payload B's ``inc_correct`` (in
    ``Generated/Std/List.lean``) compiles cleanly. The output cert for
    A must keep ``inc`` as ``unknown`` and B must upgrade ``inc`` to
    ``lean_verified``.
    """
    certs_dir = tmp_path / "std" / "certs"
    certs_dir.mkdir(parents=True)
    (certs_dir / "math.json").write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    (certs_dir / "list.json").write_text(
        json.dumps(_cert("std/list.mm", [_atom("inc", z3="unknown")]))
    )
    log = (
        "Generated/Std/Math.lean:1:0: theorem inc_correct\n"
        "Generated/Std/Math.lean:1:0: warning: declaration uses 'sorry'\n"
    )
    _patch_lake(monkeypatch, rc=0, log=log)

    out_dir = tmp_path / "out"
    rc = main(
        [
            "--scan-unknown", str(tmp_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_dir),
        ]
    )
    assert rc == 0

    math_out = json.loads((out_dir / "math.json").read_text())
    list_out = json.loads((out_dir / "list.json").read_text())
    assert {a["name"]: a["z3_check_result"] for a in math_out["atoms"]} == {
        "inc": "unknown"
    }
    assert {a["name"]: a["z3_check_result"] for a in list_out["atoms"]} == {
        "inc": "lean_verified"
    }


def test_main_unattributed_failure_applies_to_every_payload(
    tmp_path: Path, monkeypatch
):
    """A failure with no recoverable file path must fail across all payloads.

    Defensive complement to per-file attribution: when the build log
    surfaces a failure we cannot pin to a specific generated file, we
    must apply it to every payload that owns an atom by that name
    rather than silently dropping it (which would falsely upgrade the
    atom to ``lean_verified``).
    """
    certs_dir = tmp_path / "std" / "certs"
    certs_dir.mkdir(parents=True)
    (certs_dir / "math.json").write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    (certs_dir / "list.json").write_text(
        json.dumps(_cert("std/list.mm", [_atom("inc", z3="unknown")]))
    )
    # No ``file:line:col:`` prefix → file path is ``None`` and the
    # failure has to be applied conservatively.
    log = "theorem inc_correct\nwarning: declaration uses 'sorry'\n"
    _patch_lake(monkeypatch, rc=0, log=log)

    out_dir = tmp_path / "out"
    rc = main(
        [
            "--scan-unknown", str(tmp_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out_dir),
        ]
    )
    assert rc == 0
    for name in ("math.json", "list.json"):
        cert_out = json.loads((out_dir / name).read_text())
        assert all(
            a["z3_check_result"] == "unknown" for a in cert_out["atoms"]
        ), name


def test_sort_ascending_ingest_generates_bridge_theorem(tmp_path: Path):
    """Sort ascending atom (spurious_candidate) is ingested and rendered
    via MumeiLean.Sort.insertion_sort_ascending_bridge."""
    fixture = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "std_list_sort_ascending.proof-cert.json"
    )
    out_dir = tmp_path / "generated"
    rc = main(
        [
            "--cert", str(fixture),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--no-build",
        ]
    )
    assert rc == 0
    lean_file = out_dir / "Generated" / "Std" / "List.lean"
    assert lean_file.exists()
    text = lean_file.read_text()
    assert "theorem verified_insertion_sort_ascending_correct" in text
    assert "MumeiLean.Sort.insertion_sort_ascending_bridge" in text
    assert "List.insertionSort" in text
    assert "known_witness_used=true" not in text
    assert "sorry" not in text


def test_main_dependency_failure_never_promotes_generated_atoms(
    tmp_path: Path, monkeypatch
):
    """A non-zero build whose only diagnostics belong to files outside the
    generated payloads (a dependency / library theorem) must fail every
    lifted atom instead of exporting them as ``lean_verified``."""
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    log = (
        "./MumeiLean/Broken.lean:1:0: theorem unrelated_correct\n"
        "error: ./MumeiLean/Broken.lean:2:2: type mismatch\n"
        "error: Lean exited with code 1\n"
        "error: build failed\n"
    )
    _patch_lake(monkeypatch, rc=1, log=log)
    out = tmp_path / "out.lean-cert.json"
    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(tmp_path / "generated"),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(out),
        ]
    )
    assert rc == 1
    payload = json.loads(out.read_text())
    assert {a["name"]: a["z3_check_result"] for a in payload["atoms"]} == {
        "inc": "unknown"
    }


def test_collect_atoms_shares_array_names_across_clauses():
    """``len(arr)`` must lower to ``.length`` in every clause once any
    clause types ``arr`` as a list — otherwise a ``List Int`` binder meets
    ``mumei_len arr`` and the generated theorem fails to elaborate."""
    atom = _atom("loop_len", z3="unknown")
    atom["requires"] = "n >= 0 && forall(i, 0, n, arr[i] >= 0)"
    atom["ensures"] = "result <= len(arr)"
    atom["body_expr"] = (
        "{ let i = 0; while i < len(arr) invariant: i <= len(arr) "
        "{ i = i + 1 }; i }"
    )
    [ingested] = collect_unknown_atoms(_cert("std/loop.mm", [atom]))
    text = ingest_cert.render_theorem(ingested)
    assert "mumei_len arr" not in text
    assert "((arr.length : Int))" in text
    assert "(arr : List Int)" in text


def test_render_theorem_def_params_use_atom_level_types():
    """The ``def`` signature must type params from the atom-level merges:
    ``arr`` indexed only in ``requires`` still needs ``(arr : List Int)``
    in the def, or ``h_body``'s call is ill-typed."""
    atom = _atom("xclause", z3="unknown")
    atom["requires"] = "n >= 0 && forall(i, 0, n, arr[i] >= 0)"
    atom["ensures"] = "result <= len(arr)"
    atom["body_expr"] = "0"
    [ingested] = collect_unknown_atoms(_cert("std/xclause.mm", [atom]))
    text = ingest_cert.render_theorem(ingested)
    assert "def xclauseResult (n : Int) (arr : List Int) : Int" in text
    assert "h_body : result = xclauseResult n arr" in text


def test_render_theorem_loop_vc_uses_declared_array_types():
    """A parameter declared ``[i64]`` in the certificate's
    ``translator_ir`` keeps ``List Int`` even when nothing indexes it —
    the usage scan alone would mistype it ``Int`` and emit ``mumei_len``
    on the wrong side of the binder contract (real benchmark shape:
    ``all_transactions_within_limit`` only calls ``len(amounts)``)."""
    payload = json.loads(
        (
            Path(__file__).resolve().parent
            / "fixtures"
            / "domain_compliance_regtech_loop.proof-cert.json"
        ).read_text()
    )
    [ingested] = collect_unknown_atoms(payload)
    text = ingest_cert.render_theorem(ingested)
    assert "theorem all_transactions_within_limit_correct " in text
    assert "(amounts : List Int)" in text
    assert "mumei_len" not in text
    assert "((amounts.length : Int))" in text
    # ``result`` is quantified inside the post conjunct, not a parameter.
    signature_line = next(
        line
        for line in text.splitlines()
        if "theorem all_transactions_within_limit_correct" in line
    )
    assert "(result : Int)" not in signature_line
    assert "∀ (result : Int)" in text


def test_declared_array_names_skips_quantifier_binders():
    """A `role: quantifier` binder is ∀-introduced inside the goal, not a
    parameter — its declared array type must not widen the shared
    array-name scan or `len(q)` would lower to `.length` on a bound
    `Int` name."""
    atom = _atom("qskip", z3="unknown")
    atom["requires"] = "n >= 0 && len(q) >= n"
    atom["ensures"] = "result >= 0"
    atom["body_expr"] = "0"
    atom["translator_ir"] = {
        "binders": [
            {"mumei_name": "q", "lean_name": "q", "mumei_type": "[i64]",
             "lean_type": "List Int", "role": "quantifier"},
            {"mumei_name": "n", "lean_name": "n", "mumei_type": "i64",
             "lean_type": "Int", "role": "param"},
            {"mumei_name": "result", "lean_name": "result",
             "mumei_type": "i64", "lean_type": "Int", "role": "result"},
        ]
    }
    [ingested] = collect_unknown_atoms(_cert("std/qskip.mm", [atom]))
    text = ingest_cert.render_theorem(ingested)
    assert "((q.length : Int))" not in text
    assert "(q : List Int)" not in text.split(":=")[0]


def test_forall_constraints_restored_into_requires():
    """``forall_constraints`` carries the quantified conjuncts that
    ``requires`` renders as ``true``; they must be restored into the
    requires text before translation or a loop step VC lacks its
    elementwise hypothesis (real cert shape: ``sum_array``)."""
    payload = json.loads(
        (
            Path(__file__).resolve().parent
            / "fixtures"
            / "svcomp_style_loop_invariant_forall.proof-cert.json"
        ).read_text()
    )
    [ingested] = collect_unknown_atoms(payload)
    text = ingest_cert.render_theorem(ingested)
    assert "∀ i : Int, 0 ≤ i → i < n → arr.get! i.toNat ≥ 0" in text
    assert "(arr : List Int)" in text


def test_attribute_failures_keeps_per_atom_attribution_for_generated_files():
    """Same log shape, but the diagnostic belongs to a generated file: only
    that atom fails and the rest of the payload stays attributable."""
    atoms = collect_unknown_atoms(
        _cert("std/math.mm", [_atom("inc", z3="unknown"), _atom("dec", z3="unknown")])
    )
    log = (
        "Generated/Std/Math.lean:1:0: theorem inc_correct\n"
        "error: ./././generated/Generated/Std/Math.lean:2:2: unsolved goals\n"
        "error: build failed\n"
    )
    failed = bridge._attribute_failures(
        build_log=log,
        rc=1,
        lake_missing=False,
        atoms_per_payload=[atoms],
        proved_per_payload=[["inc", "dec"]],
        known_witness_proved=set(),
        out_dir=Path("generated"),
        module_prefix="Generated",
        repo_dir=Path("."),
        verbose=False,
    )
    assert failed == [["inc"]]


def test_main_ci_mode_failure_still_writes_failure_report(
    tmp_path: Path, monkeypatch
):
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(
        json.dumps(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    )
    out_dir = tmp_path / "generated"
    report = tmp_path / "failures.json"
    log = (
        "Generated/Std/Math.lean:1:0: theorem inc_correct\n"
        "error: ./././generated/Generated/Std/Math.lean:2:2: unsolved goals\n"
        "error: build failed\n"
    )
    _patch_lake(monkeypatch, rc=1, log=log)
    summary = tmp_path / "summary.json"
    rc = main(
        [
            "--cert", str(cert_path),
            "--out-dir", str(out_dir),
            "--module-prefix", "Generated",
            "--lean-cert-out", str(tmp_path / "out.lean-cert.json"),
            "--summary-json", str(summary),
            "--failure-report", str(report),
            "--ci-mode",
        ]
    )
    assert rc == 0
    assert not (tmp_path / "out.lean-cert.json").exists()
    payload = json.loads(report.read_text())
    assert payload["schema"] == "mumei-lean-build-failures-v1"
    assert [(e["atom"], e["kind"]) for e in payload["failures"]] == [
        ("inc", "unsolved_goals")
    ]
    assert json.loads(summary.read_text())["failure_report"] == str(report)


def test_failures_for_atom_joins_on_module_path_not_only_name():
    math = collect_unknown_atoms(_cert("std/math.mm", [_atom("inc", z3="unknown")]))
    lst = collect_unknown_atoms(_cert("std/list.mm", [_atom("inc", z3="unknown")]))
    failures = [
        {"atom": "inc", "file": "./././generated/Generated/Std/Math.lean",
         "line": 2, "column": 2, "kind": "unsolved_goals", "message": "unsolved goals"},
        {"atom": "inc", "file": "./././generated/Generated/Std/List.lean",
         "line": 7, "column": 4, "kind": "type_mismatch", "message": "type mismatch"},
        {"atom": "inc", "file": None, "line": None, "column": None,
         "kind": "other_error", "message": "no location"},
    ]
    out_dir = Path("generated")
    math_meta = bridge._metadata_for_atoms(
        math, out_dir, "Generated", ["inc"], ["inc"], build_failures=failures
    )["inc"]
    list_meta = bridge._metadata_for_atoms(
        lst, out_dir, "Generated", ["inc"], ["inc"], build_failures=failures
    )["inc"]
    assert [e["kind"] for e in math_meta["build_failures"]] == ["unsolved_goals", "other_error"]
    assert [e["kind"] for e in list_meta["build_failures"]] == ["type_mismatch", "other_error"]


def test_foreign_file_diagnostic_naming_a_generated_atom_fails_everything():
    """A dependency theorem that happens to share a generated atom's name
    must not count as a generated-payload attribution: the sibling atom
    `dec` would otherwise be promoted after a failed build."""
    atoms = collect_unknown_atoms(
        _cert("std/math.mm", [_atom("inc", z3="unknown"), _atom("dec", z3="unknown")])
    )
    log = (
        "./MumeiLean/Broken.lean:1:0: theorem inc_correct\n"
        "error: ./MumeiLean/Broken.lean:2:2: type mismatch\n"
        "error: build failed\n"
    )
    failed = bridge._attribute_failures(
        build_log=log,
        rc=1,
        lake_missing=False,
        atoms_per_payload=[atoms],
        proved_per_payload=[["inc", "dec"]],
        known_witness_proved=set(),
        out_dir=Path("generated"),
        module_prefix="Generated",
        repo_dir=Path("."),
        verbose=False,
    )
    assert failed == [["dec", "inc"]]
