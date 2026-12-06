import json
from pathlib import Path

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
