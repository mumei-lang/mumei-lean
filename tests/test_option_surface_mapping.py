"""Static bridge option contracts and their boundary with runtime evidence."""

from __future__ import annotations

import ast
import copy
import json
import shutil
import subprocess
from pathlib import Path

import pytest

from scripts import option_surface_capture as capture
from scripts.bridge import main as bridge_main
from scripts.generate_option_surface_mapping import HUMAN_OUTPUT, build_mapping, main, render_human
from scripts.validate_option_mapping import (
    CAPABILITY,
    CONTRACT_DIR,
    OUTPUT,
    PINS,
    ROOT,
    canonical_row,
    load_contracts,
    parse_json,
    validate_mapping,
)
from tests.evidence_fixtures import evidence_generation, synthetic_v1_certificate


@pytest.fixture(scope="module")
def contracts():
    return load_contracts()


@pytest.fixture
def mapping():
    return parse_json((ROOT / OUTPUT).read_bytes())


@pytest.fixture
def checkout(tmp_path):
    for directory in ("scripts", "schema", ".github/workflows"):
        shutil.copytree(ROOT / directory, tmp_path / directory,
                        ignore=shutil.ignore_patterns("__pycache__"))
    for filename in (OUTPUT, HUMAN_OUTPUT, Path("data/tactic_search_history.json"),
                     Path("lean-toolchain"), Path("lakefile.lean"),
                     Path("lake-manifest.json"), Path("bridge_lemma_catalog.json")):
        dest = tmp_path / filename
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / filename, dest)
    return tmp_path


def test_mapping_and_documentation_match_source(mapping, contracts):
    validate_mapping(mapping, contracts, expected=build_mapping(contracts=contracts))
    assert main(["--check"]) == 0


def test_ast_digest_ignores_empty_fields_added_by_new_python_versions():
    node = ast.parse("def build_parser(): pass").body[0]
    older_python = copy.deepcopy(node)
    older_python._fields = tuple(field for field in node._fields if field != "type_params")
    node._fields = (*older_python._fields, "type_params")
    node.type_params = []
    assert capture._ast_digest(node) == capture._ast_digest(older_python)


@pytest.mark.parametrize("mutation", ["cli", "env", "script", "shell", "workflow_env"])
def test_new_surface_without_annotation_fails_closed(mutation, checkout, monkeypatch, capsys):
    if mutation == "cli":
        parsers = dict(capture.capture_parsers())
        parsers["scripts/bridge.py"].add_argument("--unmapped-evidence-mode")
        monkeypatch.setattr(capture, "capture_parsers", lambda: list(parsers.items()))
    elif mutation == "env":
        (checkout / "scripts/unknown_env.py").write_text(
            "from os import getenv as config\nconfig('MUMEI_UNMAPPED_EVIDENCE_MODE')\n"
        )
    elif mutation == "script":
        (checkout / "scripts/new.sh").write_text("#!/bin/bash\nlake build\n")
    elif mutation == "shell":
        script = checkout / "scripts/build.sh"
        script.write_text(script.read_text() + '\nif [[ "$MUMEI_TEST_ENV" == yes ]]; then lake build; fi\n')
    else:
        workflow = checkout / capture.BRIDGE_WORKFLOW
        workflow.write_text("env:\n  MUMEI_FUTURE_WORKFLOW_ENV: value\n" + workflow.read_text())
    assert main(["--check"], root=checkout) == 1
    assert "unmapped surface" in capsys.readouterr().err


@pytest.mark.parametrize("mutation", ["argparse", "imported_default", "environment", "env_registry"])
def test_source_drift_detected_even_when_rendered_docs_still_match(mutation, checkout, capsys):
    if mutation == "argparse":
        source, old, new = "lean_to_executable.py", "default=30", "default=31"
    elif mutation == "imported_default":
        source, old, new = "tactic_search.py", "_TIMEOUT_S = 300.0", "_TIMEOUT_S = 301.0"
    elif mutation == "environment":
        source, old, new = "sync_contract_constants.py", '/ "mumei")', '/ "mumei-local")'
    else:
        source, old, new = "cli_reference.py", '"../mumei"', '"../mumei-local"'
    path = checkout / "scripts" / source
    text = path.read_text()
    assert old in text
    path.write_text(text.replace(old, new))
    fresh_mapping = build_mapping(checkout)
    assert render_human(fresh_mapping) == (checkout / HUMAN_OUTPUT).read_text()
    assert main(["--check"], root=checkout) == 1
    assert f"{OUTPUT} is out of date" in capsys.readouterr().err


def test_unresolved_env_reads_are_not_ignored(checkout, capsys):
    (checkout / "scripts/dynamic_env.py").write_text(
        "import os as sdk\ndef read(key):\n    return sdk.environ.get(key)\n"
    )
    assert main(["--check"], root=checkout) == 1
    assert "unresolved environment access" in capsys.readouterr().err


def test_doc_only_drift_is_rejected_without_rewriting(checkout, capsys):
    path = checkout / HUMAN_OUTPUT
    path.write_text(path.read_text() + "\nHand-written inventory.\n")
    assert main(["--check"], root=checkout) == 1
    assert f"{HUMAN_OUTPUT} is out of date" in capsys.readouterr().err
    assert path.read_text().endswith("Hand-written inventory.\n")


@pytest.mark.parametrize(("field", "value", "error"), [
    ("effect_facets", ["semantic_model.does_not_exist"], "unknown_effect_facet"),
    ("capabilities", ["future_bridge_mode"], "unknown_capability_id"),
    ("evidence_identity_roles", ["none"], "unmapped_evidence_affecting_surface"),
    ("surface_kind", "unsupported_surface_kind", "unknown_surface_kind"),
    ("aliases", ["invented"], "malformed_mapping:surface_spellings"),
    ("secret_value_policy", "raw", "unknown_secret_value_policy"),
])
def test_bad_mapping_row_rejected(field, value, error, mapping, contracts):
    row = canonical_row(mapping, "mumei_lean.cli.bridge")
    row[field] = value
    with pytest.raises(ValueError, match=error):
        validate_mapping(mapping, contracts)


@pytest.mark.parametrize(("kind", "error"), [
    ("version", "unsupported_schema_version"),
    ("taxonomy_version", "unsupported_schema_version"),
    ("capability_version", "unsupported_schema_version"),
    ("revision", "unsupported_mapping_revision"),
    ("unknown_field", "malformed_mapping"),
    ("missing_row_field", "malformed_mapping"),
    ("duplicate_id", "duplicate_canonical_id"),
    ("unknown_id", "unknown_canonical_id"),
    ("withdrawn_id", "withdrawn_canonical_id"),
    ("unknown_applicability", "unknown_applicability_state"),
    ("unknown_scope_id", "unknown_canonical_id"),
    ("missing_exclusion_reason", "excluded_surface_without_reason"),
])
def test_invalid_mapping_documents(kind, error, mapping, contracts):
    trusted = copy.deepcopy(mapping)
    bridge = canonical_row(mapping, "mumei_lean.cli.bridge")
    if kind == "version":
        mapping["schema_version"] = "mumei.option-surface-mapping/v2"
    elif kind == "taxonomy_version":
        mapping["taxonomy_ref"]["schema_version"] = "mumei.option-taxonomy/v2"
    elif kind == "capability_version":
        mapping["capability_contract_ref"]["schema_version"] = "mumei.capability-contract/v2"
    elif kind == "revision":
        mapping["mapping_revision"] = "never-reviewed"
    elif kind == "unknown_field":
        mapping["consumer_approved"] = True
    elif kind == "missing_row_field":
        del bridge["effect_facets"]
    elif kind == "duplicate_id":
        mapping["surfaces"].append(copy.deepcopy(bridge))
    elif kind == "unknown_id":
        bridge["canonical_id"] = "mumei_lean.cli.made_up"
    elif kind == "withdrawn_id":
        mapping["canonical_id_compatibility"]["withdrawn_ids"] = [
            {"canonical_id": bridge["canonical_id"], "reason": "fixture-only tombstone"}
        ]
    elif kind == "unknown_applicability":
        bridge["applicability"]["state"] = "unknown"
    elif kind == "unknown_scope_id":
        bridge["applicability"]["applicable_surface_refs"] = ["mumei_lean.cli.fabricated"]
    else:
        del canonical_row(mapping, "mumei_lean.cli.bridge.ci_mode")["exclusion_reason"]
    with pytest.raises(ValueError, match=error):
        validate_mapping(mapping, contracts, expected=trusted)


def test_canonical_alias_deprecation_and_withdrawal_are_not_renames(mapping, contracts):
    deprecated = "mumei_lean.cli.bridge.ci_mode"
    retired = "mumei_lean.cli.bridge.retired_test_mode"
    mapping["canonical_id_compatibility"]["withdrawn_ids"].append({
        "canonical_id": retired, "replacement_canonical_id": deprecated, "reason": "synthetic removal",
    })
    validate_mapping(mapping, contracts)
    assert canonical_row(mapping, deprecated)["lifecycle_state"] == "deprecated"
    row = canonical_row(mapping, "mumei_lean.cli.bridge.escalation_bundle")
    assert row["aliases"] == ["--ingest-bundle"]
    with pytest.raises(ValueError, match="unknown_canonical_id"):
        canonical_row(mapping, "--ingest-bundle")
    with pytest.raises(ValueError, match="withdrawn_canonical_id"):
        canonical_row(mapping, retired)
    row["applicability"]["applicable_surface_refs"] = [retired]
    with pytest.raises(ValueError, match="withdrawn_canonical_id"):
        validate_mapping(mapping, contracts)


@pytest.mark.parametrize("raw", ['{"surfaces": [], "surfaces": {}}', '{"surfaces": NaN}'])
def test_nonconforming_json_is_rejected(raw):
    with pytest.raises(ValueError, match="malformed_mapping"):
        parse_json(raw)


def test_rejects_unpinned_upstream_vocabulary(checkout):
    path = checkout / CAPABILITY
    altered = json.loads(path.read_text())
    altered["schema_version"] = "mumei.capability-contract/v2"
    path.write_text(json.dumps(altered))
    with pytest.raises(ValueError, match="unsupported_upstream_contract_pin"):
        load_contracts(checkout)


def test_upstream_contract_pins_survive_autocrlf_checkout(tmp_path):
    if shutil.which("git") is None:
        pytest.skip("Git is required to exercise checkout attributes")

    def git(*args):
        subprocess.run(
            ["git", "-c", "core.autocrlf=true", *args],
            cwd=tmp_path, check=True, capture_output=True,
        )

    shutil.copyfile(ROOT / ".gitattributes", tmp_path / ".gitattributes")
    (tmp_path / CONTRACT_DIR).mkdir(parents=True)
    paths = [CONTRACT_DIR / name for name in PINS]
    for path in paths:
        shutil.copyfile(ROOT / path, tmp_path / path)
    git("init", "--quiet")
    git("add", "--", ".gitattributes", *map(str, paths))
    for path in paths:
        (tmp_path / path).unlink()
    git("checkout-index", "--", *map(str, paths))
    load_contracts(tmp_path)


def test_workflow_binding_uses_job_and_canonical_ids_not_command_spelling(
    checkout, mapping, contracts, capsys,
):
    path = checkout / capture.BRIDGE_WORKFLOW
    text = path.read_text()
    assert "python scripts/bridge.py" in text
    path.write_text(text.replace("python scripts/bridge.py", "python -m scripts.bridge"))
    assert main(["--check"], root=checkout) == 0
    lane = canonical_row(mapping, "mumei_lean.workflow.bridge_e2e")
    assert lane["value_shape"]["execution_lane_instance_id"] == "lean-bridge"
    assert lane["capabilities"] == ["lean_escalation"]
    lane["value_shape"]["execution_lane_instance_id"] = "python -m scripts.bridge"
    with pytest.raises(ValueError, match="unknown_execution_lane_id"):
        validate_mapping(mapping, contracts)
    lane["value_shape"]["execution_lane_instance_id"] = "verify-main"
    with pytest.raises(ValueError, match="invalid_execution_lane_capability"):
        validate_mapping(mapping, contracts)
    path.write_text(text.replace("  bridge-e2e:", "  renamed-bridge-e2e:"))
    assert main(["--check"], root=checkout) == 1
    assert "missing workflow job" in capsys.readouterr().err


@pytest.mark.parametrize("current", [False, True], ids=["legacy", "current"])
def test_bridge_consumer_keeps_static_mapping_policy_and_producer_facts_separate(
    current, tmp_path, mapping, contracts, capsys,
):
    validate_mapping(mapping, contracts, expected=build_mapping(contracts=contracts))
    lane = canonical_row(mapping, "mumei_lean.workflow.bridge_e2e")
    assert lane["capabilities"] == ["lean_escalation"]
    assert "trust_admission.external_proof_bridge" in lane["effect_facets"]
    budget = canonical_row(mapping, "mumei_lean.cli.bridge.tactic_search_timeout")
    assert budget["effect_facets"] == ["solver_resource.external_tool_timeout"]
    # These visibility facts do not imply the configured lane or budget was executed.
    policy = canonical_row(mapping, "mumei_lean.cli.bridge.lean_cert_out")
    assert "consumer_policy.evidence_pin" in policy["effect_facets"]

    donor = ROOT / "tests/fixtures/abs_saturating.proof-cert.json"
    cert = parse_json(donor.read_bytes())
    assert "evidence_generation" not in cert["atoms"][0]
    if current:
        cert = synthetic_v1_certificate(cert)
        cert["atoms"][0]["evidence_generation"] = evidence_generation(
            f64_model="ieee754", fixed_width_overflow_check=True, vacuity_check=True,
        )
    source = tmp_path / "input.proof-cert.json"
    source.write_text(json.dumps(cert))
    output = tmp_path / "result.lean-cert.json"
    summary = tmp_path / "summary.json"
    status = bridge_main([
        "--cert", str(source), "--out-dir", str(tmp_path / "generated"), "--no-build",
        "--lean-cert-out", str(output), "--summary-json", str(summary),
    ])
    if not current:
        assert status == 2
        assert "unknown_generation_evidence" in capsys.readouterr().err
        assert not output.exists()
        return
    assert status == 0
    atom = parse_json(output.read_bytes())["atoms"][0]
    declared = atom["evidence_generation"]
    assert declared["semantic_model"] == {"integer_encoding": "int", "f64_model": "ieee754"}
    assert declared["additional_checks"] == {"fixed_width_overflow_check": True}
    assert declared["assurance_checks"] == {"vacuity_check": True}
    assert declared["execution_envelope"]["status"] == "deferred"
    assert atom["z3_check_result"] != "lean_verified"
    assert parse_json(summary.read_bytes())["execution"]["build_state"] == "not_requested"


def test_secret_sentinel_never_reaches_projections_fixtures_or_logs(
    checkout, monkeypatch, capsys,
):
    sentinel = "fake-token-for-option-mapping-regression-not-a-real-credential"
    monkeypatch.setenv("MUMEI_REPO", sentinel)
    monkeypatch.setenv("MUMEI_AGENT_REPO", sentinel)
    monkeypatch.setenv("OPENAI_API_KEY", sentinel)
    # Even an environment-dependent argparse string default need not be inspected.
    parsers = dict(capture.capture_parsers())
    parsers["scripts/bridge.py"].set_defaults(lean_version=sentinel)
    monkeypatch.setattr(capture, "capture_parsers", lambda: list(parsers.items()))
    assert main([], root=checkout) == 0
    for path in (OUTPUT, HUMAN_OUTPUT):
        assert (checkout / path).read_bytes() == (ROOT / path).read_bytes()
    logs = capsys.readouterr()
    assert sentinel not in logs.out and sentinel not in logs.err
    for directory in ("tests/fixtures", "scripts/fixtures"):
        for path in (ROOT / directory).rglob("*.json"):
            assert sentinel.encode() not in path.read_bytes()
