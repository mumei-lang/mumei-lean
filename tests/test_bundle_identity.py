"""Whole-bundle identity checks, independent of the live Lean bridge.

The two JSON fixtures were emitted by separate runs of mumei (4439b44d,
the head of mumei#2104) with Z3 4.14.1. To regenerate, copy the adjacent
`.mm` source to each of two clean directories and, from each directory, run:

    MUMEI_QUERY_CACHE=off mumei verify --solver-timeout 50 --emit escalation-bundle escalation_bundle_identity.mm

Run them in different seconds; expect exit 3 and two candidates on both runs.
Save the emitted bundles as `escalation_bundle_identity_{loaded,regenerated}.json`
with a trailing newline (`awk 1`).
"""

import json
from pathlib import Path

import pytest

from bundle_identity import compare_escalation_bundles

FIXTURES = Path(__file__).parent / "fixtures"
LOADED = FIXTURES / "escalation_bundle_identity_loaded.json"
REGENERATED = FIXTURES / "escalation_bundle_identity_regenerated.json"


@pytest.fixture
def bundle():
    return json.loads(LOADED.read_text(encoding="utf-8"))


def _write_bundle(path, bundle):
    path.write_text(json.dumps(bundle), encoding="utf-8")
    return path


def test_independently_regenerated_bundle_matches(bundle):
    reference = json.loads(REGENERATED.read_text(encoding="utf-8"))
    assert bundle["timestamp"] != reference["timestamp"]
    assert [row["name"] for row in reference["candidates"]] == [
        "fermat_positive",
        "fermat_negative",
    ]
    assert reference["candidates"][0]["dependencies"] == ["identity"]
    assert compare_escalation_bundles(LOADED, REGENERATED) is None


def test_json_formatting_and_object_order_are_not_identity(tmp_path, bundle):
    path = tmp_path / "reformatted.json"
    path.write_text(json.dumps(bundle, sort_keys=True), encoding="utf-8")
    compare_escalation_bundles(path, REGENERATED)


def test_only_envelope_timestamp_is_excluded(tmp_path, bundle):
    evidence = {"example_backend": {"timestamp": "before"}}
    bundle["candidates"][1]["escalation_evidence"] = evidence
    reference = _write_bundle(tmp_path / "reference.json", bundle)
    evidence["example_backend"]["timestamp"] = "after"
    loaded = _write_bundle(tmp_path / "loaded.json", bundle)
    with pytest.raises(ValueError, match="evidence identity mismatch"):
        compare_escalation_bundles(loaded, reference)


@pytest.mark.parametrize(
    ("path", "replacement"),
    [
        (("version",), "2.0"),
        (("bundle_schema_version",), 1),
        (("file",), "different.mm"),
        (("mumei_version",), "0.0.0"),
        (("package_name",), "different"),
        (("candidates", 1, "obligation_kind"), "invariant"),
        (("candidates", 1, "requires"), "false"),
        (("candidates", 1, "ensures"), "false"),
        (("candidates", 1, "body_expr"), "{ z }"),
        (("candidates", 1, "body_summary"), "different"),
        (("candidates", 1, "dependencies"), ["other"]),
        (("candidates", 1, "effects"), ["other"]),
        (("candidates", 1, "proof_hash"), "different"),
        (("candidates", 1, "content_hash"), "different"),
        (("candidates", 1, "encoding"), "bv64"),
        (("candidates", 1, "translator_version"), "different"),
        (("candidates", 1, "bridge_lemma_hash"), "different"),
        (("candidates", 1, "binder_mapping", "z"), "other"),
        (("candidates", 1, "translator_ir", "lowering_rules", 0), "different"),
        (("summary", "candidate_count"), 1),
        (("summary", "by_encoding", "int"), 2.0),
        (("summary", "by_z3_result_class", "unknown"), True),
        (("summary", "by_reason", "nonlinear_arithmetic"), 0),
        (("unexpected",), []),
        (("candidates", 1, "unsupported_assumptions"), ["extra"]),
        (("candidates", 1, "translator_ir", "unexpected"), False),
    ],
)
def test_rejects_different_field_even_with_first_candidate_unchanged(
    tmp_path, bundle, path, replacement
):
    parent = bundle
    for key in path[:-1]:
        parent = parent[key]
    parent[path[-1]] = replacement
    loaded = _write_bundle(tmp_path / "drift.json", bundle)
    with pytest.raises(ValueError, match="evidence identity mismatch"):
        compare_escalation_bundles(loaded, REGENERATED)


@pytest.mark.parametrize("change", ["reorder", "omit", "add"])
def test_rejects_changed_candidate_sequence(tmp_path, bundle, change):
    candidates = bundle["candidates"]
    if change == "reorder":
        candidates.reverse()
    elif change == "omit":
        candidates.pop()
    else:
        candidates.append(candidates[-1])
    loaded = _write_bundle(tmp_path / "drift.json", bundle)
    with pytest.raises(ValueError, match="evidence identity mismatch"):
        compare_escalation_bundles(loaded, REGENERATED)


def test_rejects_omitted_defaulted_field(tmp_path, bundle):
    del bundle["candidates"][1]["encoding"]
    loaded = _write_bundle(tmp_path / "incomplete.json", bundle)
    with pytest.raises(ValueError, match="evidence identity mismatch"):
        compare_escalation_bundles(loaded, REGENERATED)


@pytest.mark.parametrize("kind", ["loaded", "regenerated"])
@pytest.mark.parametrize(
    ("old", "new"),
    [
        ('"timestamp":', '"timestamp": "earlier", "timestamp":'),
        ('"candidate_count": 2', '"candidate_count": 2, "candidate_count": 2'),
        ('"z": "z"', '"z": "z", "z": "z"'),
        ('"candidate_count": 2', '"candidate_count": NaN'),
        ('"candidate_count": 2', '"candidate_count":'),
        ('"timestamp": "', r'"timestamp": "\ud800'),
    ],
)
def test_rejects_malformed_json_on_either_side(tmp_path, kind, old, new):
    original = LOADED.read_text(encoding="utf-8")
    changed = original.replace(old, new, 1)
    assert changed != original
    malformed = tmp_path / "malformed.json"
    malformed.write_text(changed, encoding="utf-8")
    loaded, reference = (
        (malformed, REGENERATED) if kind == "loaded" else (LOADED, malformed)
    )
    with pytest.raises(ValueError, match=f"invalid {kind} escalation bundle"):
        compare_escalation_bundles(loaded, reference)


@pytest.mark.parametrize("timestamp", [None, 123, True])
def test_excluded_timestamp_must_still_be_a_present_string(tmp_path, bundle, timestamp):
    if timestamp is None:
        del bundle["timestamp"]
    else:
        bundle["timestamp"] = timestamp
    loaded = _write_bundle(tmp_path / "timestamp.json", bundle)
    with pytest.raises(ValueError, match="invalid loaded escalation bundle"):
        compare_escalation_bundles(loaded, REGENERATED)


@pytest.mark.parametrize(
    "not_a_bundle",
    [
        {"timestamp": "before", "atoms": []},
        {"timestamp": "before", "candidates": {}, "summary": {}},
        {"timestamp": "before", "candidates": [], "summary": []},
    ],
)
def test_matching_non_bundles_do_not_pass(tmp_path, not_a_bundle):
    loaded = _write_bundle(tmp_path / "loaded.json", not_a_bundle)
    reference = _write_bundle(tmp_path / "reference.json", {**not_a_bundle, "timestamp": "after"})
    with pytest.raises(ValueError, match="invalid loaded escalation bundle"):
        compare_escalation_bundles(loaded, reference)
