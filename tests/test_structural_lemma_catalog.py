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

    def run(expected_fields, audit_result, *, mutate=None, built=True, returned=True):
        lemma["axiom_audit"] = (
            {"state": "required", **expected_fields} if isinstance(expected_fields, dict) else expected_fields
        )
        if mutate is not None:
            mutate(catalog)
        (tmp_path / "structural" / V1_CATALOG.name).write_text(json.dumps(catalog))
        rebuilt = []

        def rebuild(_repo, module, _log):
            rebuilt.append(module)
            return built

        def audit(_repo, modules, theorems, _log, _timeout):
            assert built
            assert modules == [lemma["module"]]
            assert theorems == [theorem]
            return {theorem: audit_result} if returned else {}

        monkeypatch.setattr(structural_check, "_rebuild_module_for_audit", rebuild)
        monkeypatch.setattr(structural_check, "run_axiom_audit", audit)
        passed = structural_check.check(tmp_path, out_dir)
        report = json.loads((out_dir / "structural_axiom_audit.json").read_text())
        assert set(report) == {"schema", "lane", "catalog_version", "problems", "results"}
        assert report["schema"] == "mumei-lean.structural-axiom-audit/v0"
        assert report["lane"] == "audit_only"
        assert report["catalog_version"] == catalog["catalog_version"]
        assert report["results"] == ({theorem: audit_result} if rebuilt and built and returned else {})
        assert rebuilt == ([] if structural_check.validate_catalog(catalog) or
                           lemma.get("evidence_state") != "kernel_checked" else [lemma["module"]])
        return passed, report["problems"], theorem

    return run


@pytest.mark.parametrize(
    ("expected", "observed", "problems"),
    [
        (["propext"], ["propext"], []),
        ([], [], []),
        (["propext", "Quot.sound"], ["Quot.sound", "propext"], []),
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


@pytest.mark.parametrize("values", ["propext", None, [True], [1], [None], [{}], [""], [" \t"], [" propext"], ["propext", "propext"]])
@pytest.mark.parametrize("side", ["observed", "catalog"])
def test_structural_rejects_malformed_axioms(check_axioms, side, values):
    expected = {"allowed_axioms": values if side == "catalog" else []}
    observed = {"status": "passed", "axioms": values if side == "observed" else []}
    passed, problems, theorem = check_axioms(expected, observed)
    assert not passed
    prefix = f"{theorem}: invalid observed axioms" if side == "observed" else (
        f"{theorem.rsplit('.', 1)[1]}: invalid catalog allowed_axioms"
    )
    assert problems == [f"{prefix}: expected a list of unique, nonblank strings without surrounding whitespace"]


def test_structural_rejects_missing_observed_axioms(check_axioms):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, {"status": "passed"})
    assert not passed
    assert problems == [
        f"{theorem}: invalid observed axioms: expected a list of unique, nonblank strings without surrounding whitespace"
    ]


def test_structural_rejects_missing_catalog_axioms(check_axioms):
    passed, problems, theorem = check_axioms({}, {"status": "passed", "axioms": []})
    assert not passed
    assert problems == [
        f"{theorem.rsplit('.', 1)[1]}: invalid catalog allowed_axioms: "
        "expected a list of unique, nonblank strings without surrounding whitespace"
    ]


@pytest.mark.parametrize("status", ["rejected", "error"])
def test_structural_exact_match_does_not_override_failed_audit(check_axioms, status):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, {"status": status, "axioms": []})
    assert not passed
    assert problems == [f"{theorem}: axiom audit status {status}"]


def test_structural_rejects_malformed_audit_result(check_axioms):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, None)
    assert not passed
    assert problems == [f"{theorem}: invalid axiom audit result: expected an object"]


@pytest.mark.parametrize("fields", [{}, {"status": None}, {"status": True}, {"status": 1}, {"status": []}, {"status": "unknown"}])
def test_structural_rejects_invalid_audit_status(check_axioms, fields):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, {"axioms": [], **fields})
    assert not passed
    assert problems == [f"{theorem}: invalid axiom audit status: expected passed, rejected or error"]


@pytest.mark.parametrize(
    ("fields", "message"),
    [
        (None, "require axiom_audit.state required"),
        ({"allowed_axioms": [], "state": "optional"}, "require axiom_audit.state required"),
    ],
)
def test_structural_rejects_invalid_catalog_audit_entry(check_axioms, fields, message):
    passed, problems, _ = check_axioms(fields, {"status": "passed", "axioms": []})
    assert not passed
    assert message in problems[0]


@pytest.mark.parametrize(
    ("mutate", "message"),
    [
        (lambda c: c.update(schema="other"), "schema must be"),
        (lambda c: c.update(lane="other"), "lane must be"),
        (lambda c: c.update(boundary="other"), "boundary must disclaim"),
        (lambda c: c["lemmas"][0].pop("evidence_state"), "keys must be exactly"),
        (lambda c: c["lemmas"].append(c["lemmas"][0]), "duplicate theorem reference"),
        (lambda c: c["lemmas"][0].update(evidence_state="other"), "outside the closed vocabulary"),
        (lambda c: c["lemmas"][0].update(kernel_theorem="other"), "kernel_theorem must be exactly"),
    ],
)
def test_invalid_structural_catalog_is_not_built(check_axioms, mutate, message):
    passed, problems, _ = check_axioms({"allowed_axioms": []}, None, mutate=mutate)
    assert not passed
    assert any(message in problem for problem in problems)


def test_structural_skips_non_kernel_checked_lemmas(check_axioms):
    passed, problems, _ = check_axioms(
        {}, None, mutate=lambda c: c["lemmas"][0].update(evidence_state="outside_scope"),
    )
    assert passed
    assert problems == []


def test_structural_rejects_failed_build_without_auditing(check_axioms):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, None, built=False)
    assert not passed
    assert problems == [f"{theorem.rsplit('.', 1)[0]}: build failed — never auditing against a stale .olean"]


def test_structural_rejects_missing_theorem_audit(check_axioms):
    passed, problems, theorem = check_axioms({"allowed_axioms": []}, None, returned=False)
    assert not passed
    assert problems == [f"{theorem}: audit did not return — treated as failure, never skipped"]


@pytest.mark.parametrize(("passed", "code", "label"), [(True, 0, "PASS"), (False, 1, "FAIL")])
def test_structural_cli_exit_and_output(tmp_path, monkeypatch, capsys, passed, code, label):
    out_dir = tmp_path / "audit"

    def check(repo, out):
        assert repo == ROOT
        assert out == out_dir
        return passed

    monkeypatch.setattr(structural_check, "check", check)
    assert structural_check.main(["--out-dir", str(out_dir)]) == code
    assert capsys.readouterr().out == f"Structural lemma build and axiom audit: {label}\n"
