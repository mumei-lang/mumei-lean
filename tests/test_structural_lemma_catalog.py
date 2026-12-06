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
