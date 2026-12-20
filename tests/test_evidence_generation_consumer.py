"""Negative regressions for evidence-generation consumer version gates."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

import assess_structural_lemma_trigger_applicability as trigger_assessment
import bridge
import lean_to_executable
from axiom_audit import scope_axiom_audit
from bridge_scan import _scan_unknown_certs
from evidence_generation import (
    EVIDENCE_GENERATION_SCHEMA,
    EvidenceGenerationError,
    evidence_generation_issues,
)
from export_cert import (
    BRIDGE_LEMMA_HASH,
    LEAN_VERIFIED,
    TRANSLATOR_VERSION,
    upgrade_certificate,
)
from ingest_cert import collect_unknown_atoms
from lean_to_executable import LeanExecutableError, build_executable
from tests.evidence_fixtures import evidence_generation, synthetic_v1_certificate
from verify_axiom_audit import verify_axiom_audit


def _atom(name: str = "inc", *, evidence: dict | None = None) -> dict:
    atom = {
        "name": name,
        "requires": "x >= 0",
        "ensures": "result >= x",
        "z3_check_result": "unknown",
        "status": "unknown",
        "encoding": "int",
        "content_hash": "h",
        "proof_hash": "p",
        "dependencies": [],
        "effects": [],
        "translator_version": TRANSLATOR_VERSION,
        "bridge_lemma_hash": BRIDGE_LEMMA_HASH,
    }
    if evidence is not None:
        atom["evidence_generation"] = evidence
    return atom


def _cert(atoms: list[dict]) -> dict:
    return {
        "version": "1.1",
        "timestamp": "2026-12-20T00:00:00Z",
        "z3_version": "test-z3",
        "file": "math.mm",
        "atoms": atoms,
        "all_verified": False,
    }


def test_current_v1_metadata_is_the_supported_schema() -> None:
    cert = _cert([_atom(evidence=evidence_generation())])
    assert evidence_generation_issues(cert, require_metadata=True) == []
    upgraded = upgrade_certificate(
        cert,
        proved_atoms=["inc"],
        failed_atoms=[],
        lean_version="test-lean",
    )
    assert upgraded["atoms"][0]["z3_check_result"] == LEAN_VERIFIED
    assert upgraded["atoms"][0]["evidence_generation"] == (
        cert["atoms"][0]["evidence_generation"]
    )


def test_synthetic_positive_copy_does_not_rewrite_legacy_source() -> None:
    source = Path(__file__).resolve().parent / "fixtures" / "abs_saturating.proof-cert.json"
    legacy = json.loads(source.read_text())
    assert "evidence_generation" not in legacy["atoms"][0]

    synthetic = synthetic_v1_certificate(legacy)
    assert synthetic["mumei_version"] == "synthetic-v1-consumer-fixture"
    assert synthetic["certificate_hash"] == ""
    assert synthetic["atoms"][0]["evidence_generation"]["schema"] == (
        EVIDENCE_GENERATION_SCHEMA
    )
    assert "evidence_generation" not in legacy["atoms"][0]


def test_legacy_missing_metadata_is_allowed_for_nonsemantic_ingest_only() -> None:
    cert = _cert([_atom()])
    atoms = collect_unknown_atoms(cert)
    assert [atom.name for atom in atoms] == ["inc"]
    assert atoms[0].evidence_integer_encoding is None

    with pytest.raises(EvidenceGenerationError, match="unknown_generation_evidence"):
        upgrade_certificate(cert, proved_atoms=[], failed_atoms=[], lean_version="test")
    assert "evidence_generation" not in cert["atoms"][0]


def test_unknown_schema_is_fail_closed_even_for_nonsemantic_ingest() -> None:
    evidence = evidence_generation()
    evidence["schema"] = "mumei.evidence-generation/v2"
    cert = _cert([_atom(evidence=evidence)])

    with pytest.raises(
        EvidenceGenerationError,
        match="unsupported_evidence_generation_schema",
    ):
        collect_unknown_atoms(cert)
    with pytest.raises(
        EvidenceGenerationError,
        match="unsupported_evidence_generation_schema",
    ):
        upgrade_certificate(cert, proved_atoms=[], failed_atoms=[], lean_version="test")


@pytest.mark.parametrize(
    "mutate",
    [
        lambda evidence: evidence.update({"future_extension": True}),
        lambda evidence: evidence["semantic_model"].update({"future_mode": "unknown"}),
        lambda evidence: evidence["execution_envelope"].update({"status": "measured"}),
        lambda evidence: evidence["semantic_model"].update({"integer_encoding": ["int"]}),
        lambda evidence: evidence.update({"semantic_model": {"integer_encoding": "int"}}),
    ],
)
def test_malformed_or_unrepresentable_v1_shape_is_fail_closed(mutate) -> None:
    evidence = evidence_generation()
    mutate(evidence)
    cert = _cert([_atom(evidence=evidence)])
    with pytest.raises(EvidenceGenerationError, match="malformed_evidence_generation"):
        collect_unknown_atoms(cert)


def test_explicit_null_is_malformed_not_legacy_absence() -> None:
    cert = _cert([_atom(evidence=None)])
    # The helper treats None as absence when constructing atoms, so write the
    # malformed payload explicitly just as a certificate producer would.
    cert["atoms"][0]["evidence_generation"] = None
    assert evidence_generation_issues(cert) == ["atoms[0]: malformed_evidence_generation"]


def test_integer_encoding_must_agree_with_legacy_encoding_while_both_exist() -> None:
    evidence = evidence_generation(integer_encoding="bv64")
    cert = _cert([_atom(evidence=evidence)])
    assert evidence_generation_issues(cert) == [
        "atoms[0]: inconsistent_evidence_generation"
    ]


def test_bundles_and_escalation_candidates_apply_the_same_strict_gate() -> None:
    nested = {"modules": {"std/math": _cert([_atom()])}}
    escalation = {"candidates": [_atom()]}
    assert evidence_generation_issues(nested, require_metadata=True) == [
        "modules[0].atoms[0]: unknown_generation_evidence"
    ]
    assert evidence_generation_issues(escalation, require_metadata=True) == [
        "candidates[0]: unknown_generation_evidence"
    ]


def test_bridge_export_fails_closed_for_legacy_but_no_export_scanning_still_works(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    legacy_source = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "abs_saturating.proof-cert.json"
    )
    legacy_payload = json.loads(legacy_source.read_text())
    assert "evidence_generation" not in legacy_payload["atoms"][0]
    cert_path = tmp_path / "cert.json"
    cert_path.write_text(json.dumps(legacy_payload))
    out_cert = tmp_path / "out.lean-cert.json"
    common = [
        "--cert", str(cert_path),
        "--out-dir", str(tmp_path / "generated"),
        "--module-prefix", "Generated",
        "--no-build",
    ]

    rc = bridge.main([*common, "--lean-cert-out", str(out_cert)])
    assert rc == 2
    assert "unknown_generation_evidence" in capsys.readouterr().err
    assert not out_cert.exists()

    rc = bridge.main([*common, "--no-export"])
    assert rc == 0

    unsupported = evidence_generation()
    unsupported["schema"] = "mumei.evidence-generation/v2"
    cert_path.write_text(json.dumps(_cert([_atom(evidence=unsupported)])))
    rc = bridge.main([*common, "--no-export"])
    assert rc == 2
    err = capsys.readouterr().err
    assert "unsupported_evidence_generation_schema" in err
    assert "mumei.evidence-generation/v2" not in err


def test_escalation_bundle_export_fails_closed_for_legacy_input(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    source = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "abs_saturating.escalation-bundle.json"
    )
    legacy_payload = json.loads(source.read_text())
    assert "evidence_generation" not in legacy_payload["candidates"][0]
    bundle_path = tmp_path / "abs.escalation-bundle.json"
    bundle_path.write_text(json.dumps(legacy_payload))
    out_cert = tmp_path / "out.lean-cert.json"
    common = [
        "--escalation-bundle", str(bundle_path),
        "--out-dir", str(tmp_path / "generated"),
        "--no-build",
    ]

    rc = bridge.main([*common, "--lean-cert-out", str(out_cert)])
    assert rc == 2
    assert "unknown_generation_evidence" in capsys.readouterr().err
    assert not out_cert.exists()

    assert bridge.main([*common, "--no-export"]) == 0


def test_proof_bundle_export_fails_closed_for_legacy_input(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
) -> None:
    source = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "abs_saturating.proof-cert.json"
    )
    legacy_payload = json.loads(source.read_text())
    bundle_path = tmp_path / "proof-bundle.json"
    bundle_path.write_text(json.dumps({"modules": {"std/math": legacy_payload}}))
    out_cert = tmp_path / "out.lean-cert.json"

    rc = bridge.main([
        "--bundle", str(bundle_path),
        "--out-dir", str(tmp_path / "generated"),
        "--no-build",
        "--lean-cert-out", str(out_cert),
    ])
    assert rc == 2
    assert "unknown_generation_evidence" in capsys.readouterr().err
    assert not out_cert.exists()


def test_scan_unknown_accepts_legacy_but_propagates_unknown_schema_failure(
    tmp_path: Path,
) -> None:
    scan_dir = tmp_path / "std" / "certs"
    scan_dir.mkdir(parents=True)
    legacy_path = scan_dir / "legacy.json"
    legacy_source = (
        Path(__file__).resolve().parent
        / "fixtures"
        / "abs_saturating.proof-cert.json"
    )
    legacy_path.write_bytes(legacy_source.read_bytes())
    assert [path for path, _ in _scan_unknown_certs(scan_dir)] == [legacy_path]

    evidence = evidence_generation()
    evidence["schema"] = "mumei.evidence-generation/v2"
    legacy_path.write_text(json.dumps(_cert([_atom(evidence=evidence)])))
    with pytest.raises(EvidenceGenerationError):
        _scan_unknown_certs(scan_dir)


def test_audit_only_measurement_still_rejects_unknown_schema() -> None:
    unsupported = evidence_generation()
    unsupported["schema"] = "mumei.evidence-generation/v2"
    payload = _cert([_atom(evidence=unsupported)])
    with pytest.raises(EvidenceGenerationError, match="unsupported_evidence_generation_schema"):
        trigger_assessment.atom_rows(payload)

    legacy_payload = _cert([_atom()])
    assert trigger_assessment.atom_rows(legacy_payload) == legacy_payload["atoms"]


def test_axiom_audit_is_semantic_independent_but_not_extension_blind(tmp_path: Path) -> None:
    cert_path = tmp_path / "legacy.lean-cert.json"
    cert_path.write_text(json.dumps(_cert([_atom()])))
    report = verify_axiom_audit(cert_path)
    assert report["overall_status"] == "pass"
    assert report["atoms"][0]["reasons"] == ["no_kernel_audit"]

    evidence = evidence_generation()
    evidence["schema"] = "mumei.evidence-generation/v2"
    cert_path.write_text(json.dumps(_cert([_atom(evidence=evidence)])))
    report = verify_axiom_audit(cert_path)
    assert report["overall_status"] == "fail"
    assert report["reasons"] == ["invalid_or_unreadable_input: EvidenceGenerationError"]


def test_producer_scoped_allowance_requires_structured_bv64_evidence() -> None:
    raw = {
        "status": "rejected",
        "axioms": ["propext", "Lean.ofReduceBool"],
        "disallowed": ["Lean.ofReduceBool"],
    }
    legacy = scope_axiom_audit(raw, "bv64")
    current = scope_axiom_audit(raw, "bv64", evidence_integer_encoding="bv64")
    assert legacy["effective_audit_status"] == "rejected"
    assert legacy["scoped_allowance_applied"] is False
    assert current["effective_audit_status"] == "passed"
    assert current["scoped_allowance_applied"] is True


def test_bv64_axiom_allowance_does_not_use_legacy_encoding_as_generation_evidence(
    tmp_path: Path,
) -> None:
    atom = _atom()
    atom.update(
        {
            "encoding": "bv64",
            "z3_check_result": "lean_verified",
            "status": "verified",
            "lean_result_metadata": {
                "status": "lean_verified",
                "lean_theorem_name": "Example.inc_correct",
                "lean_module": "Example",
                "axiom_audit": "passed",
                "kernel_axioms": ["Lean.ofReduceBool", "propext"],
            },
        }
    )
    cert_path = tmp_path / "legacy-scoped.lean-cert.json"
    cert_path.write_text(json.dumps(_cert([atom])))

    report = verify_axiom_audit(cert_path)
    row = report["atoms"][0]
    assert report["overall_status"] == "fail"
    assert row["effective_audit_status"] == "rejected"
    assert row["scoped_allowance_applied"] is False
    assert row["disallowed_axioms"] == ["Lean.ofReduceBool"]


def test_executable_pairing_may_transport_legacy_certificate(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    project = tmp_path / "project"
    project.mkdir()
    (project / "lakefile.lean").write_text("-- test fixture\n")
    cert = tmp_path / "legacy.lean-cert.json"
    legacy_payload = _cert([_atom()])
    cert.write_text(json.dumps(legacy_payload))
    binary = project / ".lake" / "build" / "bin" / "example"
    binary.parent.mkdir(parents=True)
    binary.write_bytes(b"binary")
    monkeypatch.setattr(lean_to_executable, "_ensure_lake_manifest", lambda *_args: None)
    monkeypatch.setattr(
        lean_to_executable,
        "_run_lake_build",
        lambda *_args: type("Build", (), {"returncode": 0})(),
    )
    monkeypatch.setattr(lean_to_executable, "_built_binary_path", lambda *_args: binary)

    _copied_binary, copied_cert = build_executable(
        project_dir=project,
        module="Example",
        out_dir=tmp_path / "out",
        cert=cert,
    )
    assert json.loads(copied_cert.read_text()) == legacy_payload


def test_executable_pairing_does_not_propagate_unsupported_schema(tmp_path: Path) -> None:
    project = tmp_path / "project"
    project.mkdir()
    (project / "lakefile.lean").write_text("-- test fixture\n")
    evidence = evidence_generation()
    evidence["schema"] = "mumei.evidence-generation/v2"
    cert = tmp_path / "bad.lean-cert.json"
    cert.write_text(json.dumps(_cert([_atom(evidence=evidence)])))

    with pytest.raises(LeanExecutableError, match="unsupported_evidence_generation_schema"):
        build_executable(
            project_dir=project,
            module="Example",
            out_dir=tmp_path / "out",
            cert=cert,
        )


def test_vendored_schema_accepts_exact_v1_and_rejects_unknown_schema() -> None:
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads(
        (Path(__file__).resolve().parents[1] / "schema" / "proof-cert.schema.json").read_text()
    )
    validator = jsonschema.Draft202012Validator(schema)
    validator.validate(_cert([_atom(evidence=evidence_generation())]))

    unsupported = evidence_generation()
    unsupported["schema"] = "mumei.evidence-generation/v2"
    with pytest.raises(jsonschema.ValidationError):
        validator.validate(_cert([_atom(evidence=unsupported)]))

    extended = evidence_generation()
    extended["future_extension"] = True
    with pytest.raises(jsonschema.ValidationError):
        validator.validate(_cert([_atom(evidence=extended)]))


def test_present_fixture_metadata_matches_vendored_closed_schema() -> None:
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads(
        (Path(__file__).resolve().parents[1] / "schema" / "proof-cert.schema.json").read_text()
    )
    evidence_schema = {
        "$schema": "https://json-schema.org/draft/2020-12/schema",
        "$ref": "#/$defs/evidenceGeneration",
        "$defs": schema["$defs"],
    }
    validator = jsonschema.Draft202012Validator(evidence_schema)
    seen = 0

    def walk(value) -> None:
        nonlocal seen
        if isinstance(value, dict):
            if "evidence_generation" in value:
                seen += 1
                validator.validate(value["evidence_generation"])
            for child in value.values():
                walk(child)
        elif isinstance(value, list):
            for child in value:
                walk(child)

    for path in (Path(__file__).resolve().parent / "fixtures").rglob("*.json"):
        walk(json.loads(path.read_text()))
    assert seen >= 1


def test_supported_schema_constant_is_exactly_core_v1() -> None:
    assert EVIDENCE_GENERATION_SCHEMA == "mumei.evidence-generation/v1"
