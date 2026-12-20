"""Bridge integration smoke tests for reusable proof-pattern certificates."""
from __future__ import annotations

import json
from pathlib import Path

import bridge
from bridge import main
from tests.evidence_fixtures import evidence_generation


def _pattern_cert() -> dict:
    return {
        "version": "1.0",
        "timestamp": "1970-01-01T00:00:00Z",
        "mumei_version": "synthetic-v1-consumer-fixture",
        "z3_version": "synthetic-v1-consumer-fixture",
        "file": "std/math/patterns.mm",
        "atoms": [
            {
                "name": "clamp_preserves_order",
                "requires": "min_val <= max_val",
                "ensures": "result >= min_val && result <= max_val",
                # `while` loops stay `partial_translation` (B-4 territory);
                # this atom is the not-yet-translatable control.
                "body_expr": "{ let i = x; while i > max_val { i = i - 1 }; i }",
                "z3_check_result": "unknown",
                "status": "unknown",
                "content_hash": "h-clamp",
                "proof_hash": "p-clamp",
                "dependencies": [],
                "effects": [],
                "evidence_generation": evidence_generation(),
                "translator_version": bridge.TRANSLATOR_VERSION,
                "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
            },
            {
                "name": "bounded_mul_with_overflow_check",
                "requires": "a >= 0 && b >= 0 && a * b <= limit",
                "ensures": "result == a * b && result <= limit",
                "body_expr": "a * b",
                "z3_check_result": "unknown",
                "status": "unknown",
                "content_hash": "h-mul",
                "proof_hash": "p-mul",
                "dependencies": [],
                "effects": [],
                "evidence_generation": evidence_generation(),
                "translator_version": bridge.TRANSLATOR_VERSION,
                "bridge_lemma_hash": bridge.BRIDGE_LEMMA_HASH,
            },
        ],
        "package_name": "std-math-patterns",
        "package_version": "0",
        "certificate_hash": "",
        "all_verified": False,
    }


def test_patterns_bridge_generates_lean_sources_and_export_path(tmp_path: Path) -> None:
    cert_path = tmp_path / "patterns.proof.json"
    cert_path.write_text(json.dumps(_pattern_cert()))
    out_dir = tmp_path / "generated"
    lean_cert = tmp_path / "patterns.lean-cert.json"

    rc = main(
        [
            "--cert",
            str(cert_path),
            "--out-dir",
            str(out_dir),
            "--module-prefix",
            "Generated",
            "--lean-cert-out",
            str(lean_cert),
            "--no-build",
        ]
    )

    assert rc == 0
    generated = out_dir / "Generated" / "Std" / "Math" / "Patterns.lean"
    text = generated.read_text()
    assert "clamp_preserves_order_correct" not in text
    assert "bounded_mul_with_overflow_check_correct" in text
    assert "TODO: unproven" not in text
    payload = json.loads(lean_cert.read_text())
    statuses = {atom["name"]: atom["z3_check_result"] for atom in payload["atoms"]}
    assert statuses["clamp_preserves_order"] == "unknown"
    assert statuses["bounded_mul_with_overflow_check"] == "unknown"


def test_patterns_bridge_exports_lean_verified_certificate(
    tmp_path: Path,
    monkeypatch,
) -> None:
    def fake_lake_build(repo_dir: Path, log_path: Path) -> tuple[int, float]:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text("")
        return 0, 0.25

    def fake_axiom_audit(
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

    monkeypatch.setattr(bridge, "_run_lake_build", fake_lake_build)
    monkeypatch.setattr(bridge, "run_axiom_audit", fake_axiom_audit)
    cert_path = tmp_path / "patterns.proof.json"
    cert_path.write_text(json.dumps(_pattern_cert()))
    lean_cert = tmp_path / "patterns.lean-cert.json"

    rc = main(
        [
            "--cert",
            str(cert_path),
            "--out-dir",
            str(tmp_path / "generated"),
            "--module-prefix",
            "Generated",
            "--lean-cert-out",
            str(lean_cert),
        ]
    )

    assert rc == 0
    payload = json.loads(lean_cert.read_text())
    statuses = {atom["name"]: atom["z3_check_result"] for atom in payload["atoms"]}
    assert statuses["clamp_preserves_order"] == "unknown"
    assert statuses["bounded_mul_with_overflow_check"] == "lean_verified"
    clamp = next(a for a in payload["atoms"] if a["name"] == "clamp_preserves_order")
    assert clamp["lean_metadata"]["status"] == "partial_translation"
