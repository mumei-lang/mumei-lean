from __future__ import annotations

import copy
import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

import axiom_audit
import bridge
import verify_axiom_audit as consumer
from axiom_audit import run_axiom_audit
from tests.evidence_fixtures import evidence_generation
from verify_axiom_audit import verify_axiom_audit

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests" / "fixtures" / "consumer_axiom_audit"
CERT = FIXTURES / "synthetic-scoped.lean-cert.json"
RAW = FIXTURES / "synthetic-scoped.axiom_audit.json"
REFLECTION = "Lean.ofReduceBool"
THEOREM = "ConsumerAuditFixture.bv_identity"


def _write(path: Path, document: dict) -> Path:
    path.write_text(json.dumps(document), encoding="utf-8")
    return path


def _golden() -> dict:
    return json.loads(CERT.read_bytes())


def test_golden_scoped_and_not_applicable():
    report = verify_axiom_audit(CERT, raw_audit=RAW, toolchain_file=ROOT / "lean-toolchain")
    assert report["overall_status"] == "pass"
    assert report["policy_version"] == "mumei-lean.axiom-audit/v1"
    assert report["lean_toolchain"] == "leanprover/lean4:v4.15.0"
    assert report["cert_sha256"] == hashlib.sha256(CERT.read_bytes()).hexdigest()
    assert report["raw_audit_sha256"] == hashlib.sha256(RAW.read_bytes()).hexdigest()
    scoped, z3_only = report["atoms"]
    assert scoped["raw_audit_status"] == "rejected"
    assert scoped["effective_audit_status"] == "passed"
    assert scoped["kernel_axioms"] == [REFLECTION, "propext"]
    assert scoped["extra_axioms"] == [REFLECTION]
    assert scoped["disallowed_axioms"] == []
    assert scoped["scoped_allowance_applied"] is True
    assert scoped["scoped_allowance_reason"] == "bv64_bv_decide_kernel_reflection"
    assert scoped["reasons"] == []
    assert z3_only["effective_audit_status"] == "not_applicable"
    assert z3_only["reasons"] == ["no_kernel_audit"]


@pytest.mark.parametrize("encoding", [None, "int", "bv32", "BV64", "bv64"])
@pytest.mark.parametrize("lane", ["lean", "dual_check"])
def test_legacy_metadata_standard_axioms_for_all_encodings(tmp_path, encoding, lane):
    meta = {
        "kernel_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "status": "lean_verified",
        "axiom_audit": "passed",
    }
    atom = {"name": "standard", "status": "verified"}
    if encoding is not None:
        atom["encoding"] = encoding
    if lane == "lean":
        atom.update(z3_check_result="lean_verified", lean_metadata=meta)
    else:
        atom.update(z3_check_result="unsat", lean_dual_check=meta)
    report = verify_axiom_audit(_write(tmp_path / "cert.json", {"atoms": [atom]}))
    assert report["overall_status"] == "pass"
    assert report["atoms"][0]["encoding"] == encoding
    assert report["atoms"][0]["lane"] == lane
    assert report["atoms"][0]["scoped_allowance_applied"] is False


@pytest.mark.parametrize(
    ("encoding", "axioms"),
    [
        (None, [REFLECTION]), ("int", [REFLECTION]), ("future", [REFLECTION]),
        ("bv64", ["sorryAx"]), ("int", ["Lean.trustCompiler"]),
        ("bv64", [REFLECTION, "Lean.trustCompiler"]),
        ("bv64", [REFLECTION, "User.extra"]), ("bv64", ["User.extra"]),
    ],
)
def test_reject_disallowed_axioms(tmp_path, encoding, axioms):
    payload = _golden()
    atom = payload["atoms"][0]
    # These rows exercise legacy/defensive encoding validation. Keeping the
    # exact-v1 metadata while changing the legacy selector would make the
    # certificate inconsistent before per-atom audit rows are produced.
    atom.pop("evidence_generation", None)
    if encoding is None:
        atom.pop("encoding")
    else:
        atom["encoding"] = encoding
    atom["lean_result_metadata"]["kernel_axioms"] = axioms
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload))
    row = report["atoms"][0]
    assert report["overall_status"] == "fail"
    assert row["effective_audit_status"] == "rejected"
    assert row["disallowed_axioms"] == sorted(axioms)
    assert "producer_consumer_status_mismatch" in row["reasons"]
    assert row["scoped_allowance_applied"] is False


@pytest.mark.parametrize("axioms", [None, REFLECTION, {"axiom": REFLECTION}, [None], [True], [""], [" "], ["propext "]])
def test_reject_missing_or_malformed_axiom_list(tmp_path, axioms):
    payload = _golden()
    metadata = payload["atoms"][0]["lean_result_metadata"]
    if axioms is None:
        metadata.pop("kernel_axioms")
    else:
        metadata["kernel_axioms"] = axioms
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload))
    assert report["overall_status"] == "fail"
    assert "missing_or_invalid_kernel_axioms" in report["atoms"][0]["reasons"]


@pytest.mark.parametrize(
    ("field", "value", "reason"),
    [
        ("axiom_audit", "rejected", "producer_consumer_status_mismatch"),
        ("raw_axiom_audit_status", "error", "kernel_audit_error"),
        ("status", "failed", "contradictory_lean_verdict"),
        ("scoped_allowance_applied", 1, "certificate_policy_metadata_mismatch"),
        ("scoped_allowance_reason", None, "certificate_policy_metadata_mismatch"),
        ("axiom_audit_policy", "future", "certificate_policy_metadata_mismatch"),
        ("encoding", "int", "certificate_policy_metadata_mismatch"),
    ],
)
def test_producer_contradictions(tmp_path, field, value, reason):
    payload = _golden()
    payload["atoms"][0]["lean_result_metadata"][field] = value
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload))
    assert report["overall_status"] == "fail"
    assert reason in report["atoms"][0]["reasons"]


def test_audited_but_not_promoted_is_not_skipped(tmp_path):
    payload = _golden()
    atom = payload["atoms"][0]
    atom.update(z3_check_result="unknown", status="unknown")
    atom["lean_result_metadata"].update(status="manual_lemma_required", kernel_axioms=["sorryAx"])
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload))
    assert report["overall_status"] == "fail"
    assert report["atoms"][0]["effective_audit_status"] == "rejected"


def test_metadata_copies_cannot_hide_an_audit(tmp_path):
    payload = _golden()
    atom = payload["atoms"][0]
    atom["lean_metadata"] = copy.deepcopy(atom["lean_result_metadata"])
    atom["lean_metadata"]["kernel_axioms"].reverse()
    path = _write(tmp_path / "cert.json", payload)
    assert verify_axiom_audit(path)["overall_status"] == "pass"
    atom["lean_result_metadata"]["kernel_axioms"].append("sorryAx")
    report = verify_axiom_audit(_write(path, payload))
    assert report["overall_status"] == "fail"
    assert "inconsistent_lean_metadata_copies" in report["atoms"][0]["reasons"]


@pytest.mark.parametrize(
    ("edit", "reason"),
    [
        ({"status": "unknown"}, "invalid_dual_check_source"),
        ({"z3_result_class": "unknown"}, "invalid_dual_check_source"),
        ({"escalation_reason": "spurious_candidate"}, "invalid_dual_check_source"),
        ({"z3_check_result": "sat"}, "dual_check_requires_unsat"),
        ({"z3_check_result": "lean_verified"}, "conflicting_lean_lanes"),
        ({"lean_metadata": []}, "invalid_lean_metadata"),
        ({"encoding": False}, "invalid_atom_encoding"),
        ({"encoding": ["bv64"]}, "invalid_atom_encoding"),
        ({"encoding": " bv64"}, "invalid_atom_encoding"),
        ({"name": None}, "invalid_atom_name"),
    ],
)
def test_reject_inconsistent_dual_source(tmp_path, edit, reason):
    payload = _golden()
    atom = payload["atoms"][0]
    atom.update(z3_check_result="unsat", lean_dual_check=atom.pop("lean_result_metadata"))
    if "encoding" in edit:
        atom.pop("evidence_generation", None)
    atom.update(edit)
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload))
    assert report["overall_status"] == "fail"
    assert reason in report["atoms"][0]["reasons"]


@pytest.mark.parametrize("field", ["axiom_audit_theorem", "axiom_audit_module"])
def test_versioned_audit_requires_canonical_reference(tmp_path, field):
    payload = _golden()
    metadata = payload["atoms"][0]["lean_result_metadata"]
    metadata.pop(field)
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload), raw_audit=RAW)
    assert report["overall_status"] == "fail"
    assert "invalid_versioned_audit_reference" in report["atoms"][0]["reasons"]


def test_two_atoms_cannot_share_one_raw_theorem(tmp_path):
    payload = _golden()
    reused = copy.deepcopy(payload["atoms"][0])
    reused["name"] = "different_obligation"
    payload["atoms"].append(reused)
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload), raw_audit=RAW)
    assert report["overall_status"] == "fail"
    assert [row["reasons"] for row in report["atoms"]] == [
        ["ambiguous_audit_theorem"], ["no_kernel_audit"], ["ambiguous_audit_theorem"],
    ]


def test_legacy_raw_audit_may_cover_other_certificates(tmp_path):
    raw = json.loads(RAW.read_bytes())
    original = raw[THEOREM]
    raw[THEOREM] = {key: original[key] for key in ("status", "axioms", "disallowed")}
    raw["Generated.Other.theorem_correct"] = {"status": "passed", "axioms": [], "disallowed": []}
    report = verify_axiom_audit(CERT, raw_audit=_write(tmp_path / "raw.json", raw))
    assert report["overall_status"] == "pass"


@pytest.mark.parametrize("dual", [False, True])
def test_verified_or_dual_without_audit_cannot_pass(tmp_path, dual):
    payload = _golden()
    atom = payload["atoms"][0]
    atom.pop("lean_result_metadata")
    if dual:
        atom.update(z3_check_result="unsat", lean_dual_check={"status": "failed"})
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload))
    assert report["overall_status"] == "fail"
    assert report["atoms"][0]["effective_audit_status"] == "error"


@pytest.mark.parametrize("mutation", ["theorem", "axioms", "status", "effective", "scope", "disallowed"])
def test_raw_audit_mismatch(tmp_path, mutation):
    raw = json.loads(RAW.read_bytes())
    if mutation == "theorem":
        raw["ConsumerAuditFixture.ordinary"] = raw.pop(THEOREM)
    else:
        key, value = {
            "axioms": ("axioms", []), "status": ("status", "passed"),
            "effective": ("effective_audit_status", "rejected"),
            "scope": ("scoped_allowance_applied", False), "disallowed": ("disallowed", []),
        }[mutation]
        raw[THEOREM][key] = value
    report = verify_axiom_audit(CERT, raw_audit=_write(tmp_path / "raw.json", raw))
    assert report["overall_status"] == "fail"
    reason = "raw_audit_theorem_missing" if mutation == "theorem" else "raw_audit_mismatch"
    assert reason in report["atoms"][0]["reasons"]


@pytest.mark.parametrize("envelope", ["bundle", "escalation"])
def test_supported_envelopes(tmp_path, envelope):
    payload = _golden()
    toolchain = payload.pop("lean_toolchain")
    if envelope == "bundle":
        payload = {"modules": {"std/example": payload}}
    else:
        payload["candidates"] = payload.pop("atoms")
    payload["lean_version"] = toolchain
    report = verify_axiom_audit(_write(tmp_path / "cert.json", payload), raw_audit=RAW)
    assert report["overall_status"] == "pass"
    assert report["lean_toolchain"] == toolchain
    assert len(report["atoms"]) == 2


@pytest.mark.parametrize("content", [
    b"broken", b'{"atoms":[],"atoms":[]}', b'{"atoms":{}}', b"[]",
    b'{"atoms":[],"modules":{}}', b'{"atoms":[],"file":NaN}',
    b'{"atoms":[],"file":1e999}', b'{"modules":[]}', b'{"modules":{"bad":null}}',
    b'{"modules":{"nested":{"modules":{}}}}',
])
def test_invalid_json_or_envelope(tmp_path, content):
    cert = tmp_path / "invalid.json"
    cert.write_bytes(content)
    report = verify_axiom_audit(cert)
    assert report["overall_status"] == "fail"
    assert report["cert_sha256"] == hashlib.sha256(content).hexdigest()


def test_invalid_atom_is_not_ignored(tmp_path):
    cert = _write(tmp_path / "cert.json", {"atoms": [False]})
    report = verify_axiom_audit(cert)
    assert report["overall_status"] == "fail"
    assert report["atoms"][0]["reasons"] == ["invalid_atom"]


@pytest.mark.parametrize("which", ["cert", "raw_audit", "toolchain_file"])
def test_missing_evidence_files(tmp_path, which):
    args = {"cert": CERT, "raw_audit": RAW, "toolchain_file": ROOT / "lean-toolchain"}
    args[which] = tmp_path / "absent"
    report = verify_axiom_audit(**args)
    assert report["overall_status"] == "fail"
    assert report["reasons"] == ["invalid_or_unreadable_input: FileNotFoundError"]


def test_timeout_cannot_pass_live_audit(tmp_path, monkeypatch):
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    monkeypatch.setattr(consumer.shutil, "which", lambda name: "/checked/elan")

    def timeout(command, **kwargs):
        assert command[:6] == ["/checked/elan", "run", "leanprover/lean4:v4.15.0", "lake", "env", "lean"]
        raise subprocess.TimeoutExpired(command, kwargs["timeout"], output=b"partial")

    monkeypatch.setattr(axiom_audit.subprocess, "run", timeout)
    report = verify_axiom_audit(CERT, run_lean=True, repo_dir=tmp_path)
    assert report["overall_status"] == "fail"
    assert report["atoms"][0]["reasons"] == ["live_audit_error"]
    assert list(tmp_path.glob("AxiomAudit_*.lean")) == []


def test_live_requires_elan_without_fallback(tmp_path, monkeypatch):
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    monkeypatch.setattr(consumer.shutil, "which", lambda _name: None)
    report = verify_axiom_audit(CERT, run_lean=True, repo_dir=tmp_path)
    assert report["overall_status"] == "fail"
    assert report["reasons"] == ["live_elan_unavailable"]


@pytest.mark.parametrize("theorem_suffix", ["α'", "℘", "αₓ"])
def test_unicode_names_reach_live_audit(tmp_path, monkeypatch, theorem_suffix):
    module = bridge._module_to_lean_namespace("δοκιμη", "Generated")
    theorem = f"{module}.{theorem_suffix}"
    assert module == "Generated.Δοκιμη"
    payload = _golden()
    metadata = payload["atoms"][0]["lean_result_metadata"]
    metadata.update(axiom_audit_module=module, axiom_audit_theorem=theorem)
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    monkeypatch.setattr(consumer.shutil, "which", lambda _name: "/checked/elan")

    def audit(_repo, modules, theorems, *_args, **_kwargs):
        assert modules == [module]
        assert theorems == [theorem]
        return {theorem: {"status": "rejected", "axioms": metadata["kernel_axioms"]}}

    monkeypatch.setattr(consumer, "run_axiom_audit", audit)
    path = _write(tmp_path / "unicode.lean-cert.json", payload)
    assert verify_axiom_audit(path, run_lean=True, repo_dir=tmp_path)["overall_status"] == "pass"


@pytest.mark.parametrize("field", ["axiom_audit_theorem", "axiom_audit_module"])
@pytest.mark.parametrize("fragment", [";", "\n", "--", "/-", " ", '"', "\x00", "«bad»", "."])
def test_unsafe_names_never_reach_live_audit(tmp_path, monkeypatch, field, fragment):
    payload = _golden()
    metadata = payload["atoms"][0]["lean_result_metadata"]
    metadata[field] += fragment
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    monkeypatch.setattr(consumer.shutil, "which", lambda _name: "/checked/elan")

    def unexpected_audit(*_args, **_kwargs):
        pytest.fail("invalid identifier reached live Lean")

    monkeypatch.setattr(consumer, "run_axiom_audit", unexpected_audit)
    path = _write(tmp_path / "unsafe.lean-cert.json", payload)
    report = verify_axiom_audit(path, run_lean=True, repo_dir=tmp_path)
    assert report["overall_status"] == "fail"
    assert "missing_or_invalid_live_theorem_reference" in report["atoms"][0]["reasons"]


def test_cli_exit_codes_and_toolchain_mismatch(tmp_path):
    command = [
        sys.executable, str(ROOT / "scripts" / "verify_axiom_audit.py"),
        "--cert", str(CERT), "--raw-audit", str(RAW), "--toolchain-file",
    ]
    okay = subprocess.run([*command, str(ROOT / "lean-toolchain")], capture_output=True, text=True, check=False)
    assert okay.returncode == 0
    assert json.loads(okay.stdout)["overall_status"] == "pass"
    different = tmp_path / "lean-toolchain"
    different.write_text("leanprover/lean4:v4.14.0\n", encoding="utf-8")
    bad = subprocess.run([*command, str(different)], capture_output=True, text=True, check=False)
    assert bad.returncode == 1
    assert json.loads(bad.stdout)["reasons"] == ["toolchain_file_mismatch"]


@pytest.mark.parametrize("pinned", [True, False])
def test_bridge_producer_consumer_roundtrip(tmp_path, monkeypatch, pinned):
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    current_contract = {
        "translator_version": bridge.TRANSLATOR_VERSION,
        "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
    }
    common = {
        "requires": "true", "ensures": "(x * y) & 1 == (x & 1) * (y & 1)",
        "encoding": "bv64", "evidence_generation": evidence_generation(integer_encoding="bv64"),
        **current_contract,
    }
    source = _write(tmp_path / "source.json", {
        "file": "consumer.mm", "lean_toolchain": "inherited-input-pin", "atoms": [
        {**common, "name": "unknown_bv", "status": "unknown", "z3_check_result": "unknown"},
        {
            **common, "name": "dual_bv", "status": "verified", "z3_check_result": "unsat",
        },
    ]})

    def fake_audit(_repo, _modules, theorems, _log, _timeout):
        return {name: {
            "status": "rejected", "axioms": [REFLECTION, "propext"], "disallowed": [REFLECTION],
        } for name in theorems}

    def fake_build(_repo, log):
        log.write_text("", encoding="utf-8")
        return 0, 0.01

    pin = (ROOT / "lean-toolchain").read_text().strip()
    monkeypatch.setattr(bridge.shutil, "which", lambda name: "/path/to/" + name if pinned or name == "lake" else None)
    monkeypatch.setattr(bridge, "_run_lake_build", fake_build)
    monkeypatch.setattr(bridge, "run_axiom_audit", fake_audit)
    output = tmp_path / "generated"
    cert = tmp_path / "producer.lean-cert.json"
    summary = tmp_path / "summary.json"
    assert bridge.main([
        "--cert", str(source), "--out-dir", str(output), "--repo-dir", str(tmp_path),
        "--lean-cert-out", str(cert), "--summary-json", str(summary),
        "--no-tactic-search", "--dual-check", "--lean-version", pin,
    ]) == 0
    payload = json.loads(cert.read_bytes())
    assert payload["lean_toolchain"] == (pin if pinned else None)
    assert payload["lean_version"] == pin
    exported = payload["atoms"]
    assert exported[0]["z3_check_result"] == "lean_verified"
    assert exported[1]["z3_check_result"] == "unsat"
    assert exported[1]["lean_dual_check"]["status"] == "lean_verified"
    report = verify_axiom_audit(
        cert, raw_audit=output / "axiom_audit.json", toolchain_file=ROOT / "lean-toolchain",
    )
    assert report["overall_status"] == ("pass" if pinned else "fail"), report
    assert report["reasons"] == ([] if pinned else ["toolchain_file_mismatch"])
    assert all(row["scoped_allowance_applied"] for row in report["atoms"])
    assert json.loads(summary.read_bytes())["axiom_audit"] == {"passed": 2, "rejected": 0, "error": 0}


def test_bridge_cannot_reuse_theorem_across_sanitized_module_collision(tmp_path, monkeypatch):
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    common = {
        "name": "same_atom", "requires": "true", "ensures": "x == x",
        "encoding": "bv64", "status": "unknown", "z3_check_result": "unknown",
        "evidence_generation": evidence_generation(integer_encoding="bv64"),
        "translator_version": bridge.TRANSLATOR_VERSION,
        "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
    }
    source = _write(tmp_path / "source.json", {"modules": {
        "foo-bar": {"atoms": [common]}, "foo_bar": {"atoms": [common]},
    }})

    def fake_build(_repo, log):
        log.write_text("", encoding="utf-8")
        return 0, 0.01

    def no_audit(*args):
        pytest.fail("the ambiguous declaration must not be audited")

    monkeypatch.setattr(bridge, "_lake_command_prefix", lambda _repo: ["lake"])
    monkeypatch.setattr(bridge, "_run_lake_build", fake_build)
    monkeypatch.setattr(bridge, "run_axiom_audit", no_audit)
    output = tmp_path / "generated"
    cert = tmp_path / "ambiguous.lean-cert.json"
    assert bridge.main([
        "--bundle", str(source), "--out-dir", str(output), "--repo-dir", str(tmp_path),
        "--lean-cert-out", str(cert), "--no-tactic-search",
    ]) == 0
    exported = json.loads(cert.read_bytes())
    assert exported["lean_toolchain"] is None
    assert all(m["atoms"][0]["z3_check_result"] == "unknown" for m in exported["modules"].values())
    entries = json.loads((output / "axiom_audit.json").read_bytes())
    assert len(entries) == 2
    assert all(row["effective_audit_status"] == "error" for row in entries.values())


@pytest.mark.lake_available
def test_live_lean_reaudit(lake_available, tmp_path):
    shutil.copy(ROOT / "lean-toolchain", tmp_path / "lean-toolchain")
    shutil.copy(FIXTURES / "ConsumerAuditFixture.lean", tmp_path)
    (tmp_path / "Δοκιμη.lean").write_text(
        "namespace Δοκιμη\ntheorem ℘ : True := True.intro\nend Δοκιμη\n",
        encoding="utf-8",
    )
    (tmp_path / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage consumerAudit where\n"
        "lean_lib ConsumerAuditFixture\nlean_lib Δοκιμη\n",
        encoding="utf-8",
    )
    build = subprocess.run(
        ["lake", "build", "ConsumerAuditFixture", "Δοκιμη"], cwd=tmp_path,
        capture_output=True, text=True, check=False, timeout=120,
    )
    assert build.returncode == 0, build.stdout + build.stderr
    baseline = run_axiom_audit(
        tmp_path, ["ConsumerAuditFixture"], [THEOREM], tmp_path / "audit.log", 60,
    )[THEOREM]
    assert baseline["disallowed"] == [REFLECTION]
    payload = _golden()
    metadata = payload["atoms"][0]["lean_result_metadata"]
    metadata["kernel_axioms"] = baseline["axioms"]
    path = _write(tmp_path / "live.lean-cert.json", payload)
    report = verify_axiom_audit(path, run_lean=True, repo_dir=tmp_path)
    assert report["overall_status"] == "pass", report
    ordinary = "ConsumerAuditFixture.ordinary"
    just_standard = {
        "name": "ordinary", "status": "verified", "z3_check_result": "unsat",
        "lean_dual_check": {
            "status": "lean_verified", "kernel_axioms": [], "axiom_audit": "passed",
            "lean_theorem_name": ordinary, "lean_module": "ConsumerAuditFixture",
        },
    }
    payload["atoms"].append(just_standard)
    payload["atoms"].append({
        **just_standard, "name": "unicode",
        "lean_dual_check": {
            **just_standard["lean_dual_check"],
            "lean_theorem_name": "Δοκιμη.℘", "lean_module": "Δοκιμη",
        },
    })
    report = verify_axiom_audit(_write(path, payload), run_lean=True, repo_dir=tmp_path)
    assert report["overall_status"] == "pass", report
    assert report["atoms"][2]["kernel_axioms"] == []
    assert report["atoms"][2]["effective_audit_status"] == "passed"
    assert report["atoms"][3]["effective_audit_status"] == "passed"
    for theorem, reason in [
        ("ConsumerAuditFixture.ordinary", "live_audit_mismatch"),
        ("ConsumerAuditFixture.missing", "live_audit_error"),
        ("ConsumerAuditFixture.ordinary\n#check True", "missing_or_invalid_live_theorem_reference"),
    ]:
        metadata["axiom_audit_theorem"] = theorem
        report = verify_axiom_audit(_write(path, payload), run_lean=True, repo_dir=tmp_path)
        assert report["overall_status"] == "fail"
        assert reason in report["atoms"][0]["reasons"]
    (tmp_path / "lean-toolchain").write_text("leanprover/lean4:v4.14.0\n", encoding="utf-8")
    report = verify_axiom_audit(path, run_lean=True, repo_dir=tmp_path)
    assert report["overall_status"] == "fail"
    assert report["reasons"] == ["live_toolchain_mismatch"]
