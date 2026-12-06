import json
from pathlib import Path

import pytest

import check_structural_lemmas as structural_check

ROOT = Path(__file__).resolve().parents[1]
CATALOG = ROOT / "structural/structural_lemma_catalog.json"
MODULE = ROOT / "MumeiLean/StructuralLemmas.lean"


def load():
    return json.loads(CATALOG.read_text())


def test_catalog_exact_shape():
    c = load()
    assert set(c) == {"schema", "catalog_version", "lane", "lemmas", "boundary"}
    assert c["schema"] == "mumei-lean.structural-lemma-catalog/v0"
    assert c["lane"] == "audit_only"
    assert "never production translator correctness" in c["boundary"]


def test_lemmas_exactly_phase_one_subset():
    assert [(x["name"], x["module"]) for x in load()["lemmas"]] == [
        ("subst_eval_invariant", "MumeiLean.StructuralLemmas"),
        ("subst_congr", "MumeiLean.StructuralLemmas"),
        ("render_injective", "MumeiLean.StructuralLemmas"),
        ("rendered_digest_stable", "MumeiLean.StructuralLemmas"),
    ]


def test_module_contains_no_sorry_or_axiom():
    text = MODULE.read_text()
    assert "theorem subst_eval_invariant" in text
    assert "theorem subst_congr" in text
    assert "theorem render_injective" in text
    assert "theorem rendered_digest_stable" in text
    assert "sorry" not in text
    assert "axiom" not in text


def test_umbrella_imports_structural_module():
    assert "import MumeiLean.StructuralLemmas" in (ROOT / "MumeiLean.lean").read_text()


V1_CATALOG = ROOT / "structural/structural_lemma_catalog_v1.json"
BOOL_MODULE = ROOT / "MumeiLean/StructuralLemmas/Boolean.lean"

V1_LEMMA_KEYS = {"name", "module", "family", "fragment", "property", "kernel_theorem", "axiom_audit", "evidence_state"}


def load_v1():
    return json.loads(V1_CATALOG.read_text())


def test_v1_catalog_exact_shape():
    c = load_v1()
    assert set(c) == {"schema", "catalog_version", "lane", "lemmas", "boundary"}
    assert c["schema"] == "mumei-lean.structural-lemma-catalog/v1"
    assert c["lane"] == "audit_only"
    assert "never production translator correctness" in c["boundary"]


def test_v1_lemma_structure_and_uniqueness():
    c = load_v1()
    names, theorems = [], []
    for lemma in c["lemmas"]:
        assert set(lemma) == V1_LEMMA_KEYS
        assert lemma["evidence_state"] in {"kernel_checked", "not_established", "outside_scope", "stale"}
        if lemma["evidence_state"] == "kernel_checked":
            assert lemma["axiom_audit"]["state"] == "required"
        assert lemma["kernel_theorem"] == f"{lemma['module']}.{lemma['name']}"
        names.append(lemma["name"])
        theorems.append(lemma["kernel_theorem"])
    assert len(names) == len(set(names)), "duplicate lemma names"
    assert len(theorems) == len(set(theorems)), "duplicate theorem references"


def test_v1_covers_phase2_families():
    families = {x["family"] for x in load_v1()["lemmas"]}
    assert {"boolean_substitution", "conditional_substitution", "render_compositionality"} <= families


def test_boolean_module_kernel_content():
    text = BOOL_MODULE.read_text()
    for name in ("subst_eval_bool_invariant", "subst_bool_congr", "subst_eval_if_invariant",
                 "renderA_injective", "renderB_injective", "render_if_injective",
                 "render_add_compositional", "render_mul_compositional"):
        assert f"theorem {name}" in text, name
    assert "sorry" not in text
    assert "\naxiom" not in text


def test_umbrella_imports_boolean_module():
    assert "import MumeiLean.StructuralLemmas.Boolean" in (ROOT / "MumeiLean.lean").read_text()


def test_v0_catalog_not_rewritten():
    """Additive versioning: phase-1 v0 evidence keeps its exact original shape."""
    assert len(load()["lemmas"]) == 4


@pytest.fixture
def check_axioms(tmp_path, monkeypatch):
    catalog = load_v1()
    lemma = catalog["lemmas"][0]
    catalog["lemmas"] = [lemma]
    theorem = lemma["kernel_theorem"]
    out_dir = tmp_path / "audit"
    (tmp_path / "structural").mkdir()
    monkeypatch.setattr(structural_check, "_rebuild_module_for_audit", lambda *_: True)

    def run(expected_fields, audit_result):
        lemma["axiom_audit"] = {"state": "required", **expected_fields}
        (tmp_path / "structural" / V1_CATALOG.name).write_text(json.dumps(catalog))

        def audit(_repo, modules, theorems, _log, _timeout):
            assert modules == [lemma["module"]]
            assert theorems == [theorem]
            return {theorem: audit_result}

        monkeypatch.setattr(structural_check, "run_axiom_audit", audit)
        passed = structural_check.check(tmp_path, out_dir)
        report = json.loads((out_dir / "structural_axiom_audit.json").read_text())
        assert report["results"] == {theorem: audit_result}
        return passed, report["problems"], theorem

    return run


@pytest.mark.parametrize(
    ("expected", "observed", "problems"),
    [
        (["propext"], ["propext"], []),
        ([], [], []),
        (["propext", "Quot.sound"], ["Quot.sound", "propext", "propext"], []),
        (["propext"], ["propext", "Classical.choice"], ["unexpected axioms ['Classical.choice']"]),
        (["propext"], [], ["missing expected axioms ['propext']"]),
        (
            ["propext", "Quot.sound"], ["propext", "Classical.choice"],
            ["unexpected axioms ['Classical.choice']", "missing expected axioms ['Quot.sound']"],
        ),
    ],
)
def test_structural_axiom_sets_must_match(check_axioms, expected, observed, problems):
    passed, actual, theorem = check_axioms(
        {"allowed_axioms": expected}, {"status": "passed", "axioms": observed, "disallowed": []},
    )
    assert passed is (not problems)
    assert actual == [f"{theorem}: {problem}" for problem in problems]


@pytest.mark.parametrize("fields", [{}, {"axioms": "propext"}, {"axioms": None}, {"axioms": [True]}, {"axioms": [{}]}])
def test_structural_rejects_malformed_observed_axioms(check_axioms, fields):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, {"status": "passed", **fields})
    assert not passed
    assert problems == [f"{theorem}: invalid observed axioms: expected a list of strings"]


@pytest.mark.parametrize("fields", [{}, {"allowed_axioms": "propext"}, {"allowed_axioms": [None]}])
def test_structural_rejects_malformed_catalog_axioms(check_axioms, fields):
    passed, problems, theorem = check_axioms(fields, {"status": "passed", "axioms": []})
    assert not passed
    assert problems == [f"{theorem.rsplit('.', 1)[1]}: invalid catalog allowed_axioms: expected a list of strings"]


@pytest.mark.parametrize("status", ["rejected", "error"])
def test_structural_exact_match_does_not_override_failed_audit(check_axioms, status):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, {"status": status, "axioms": []})
    assert not passed
    assert problems == [f"{theorem}: axiom audit status {status}"]


def test_structural_rejects_malformed_audit_result(check_axioms):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, None)
    assert not passed
    assert problems == [f"{theorem}: invalid axiom audit result: expected an object"]
