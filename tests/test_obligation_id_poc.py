import json
from pathlib import Path

import pytest

import expr_translator
from expr_translator import read_obligation_id_poc


@pytest.fixture
def projection():
    fixture = Path(__file__).parent / "fixtures" / "obligation_id_poc.json"
    return json.loads(fixture.read_text(encoding="utf-8"))


def test_reads_producer_ids_without_treating_query_equality_as_path_equality(projection):
    by_path = read_obligation_id_poc(projection)
    assert len(by_path) == 7
    paths = {entry.path: path_id for path_id, entry in by_path.items()}
    original_path = paths["original", "requires", "contract_root", 0]
    renamed_path = paths["renamed", "requires", "contract_root", 0]
    stricter_path = paths["stricter", "requires", "contract_root", 0]
    later_slot = paths["later_slot", "requires", "contract_root", 0]
    assert original_path != renamed_path
    assert by_path[original_path].query == ("int", "i64", 0, "ge", "0")
    assert by_path[original_path].query_id == by_path[renamed_path].query_id
    assert by_path[original_path].query_id != by_path[stricter_path].query_id
    assert by_path[original_path].query_id != by_path[later_slot].query_id


def test_rejects_collision_status_reported_by_producer(projection):
    projection["status"] = "collision"
    projection["field"] = "path_id"
    del projection["obligations"]
    with pytest.raises(ValueError, match="producer rejected"):
        read_obligation_id_poc(projection)


def test_rejects_success_with_collision_field(projection):
    projection["field"] = "path_id"
    with pytest.raises(ValueError, match="invalid obligation ID projection"):
        read_obligation_id_poc(projection)


def test_rejects_empty_success_instead_of_an_omitted_projection(projection):
    projection["obligations"] = []
    with pytest.raises(ValueError, match="invalid obligation ID projection"):
        read_obligation_id_poc(projection)


def test_rejects_duplicate_path_even_for_identical_tuple(projection):
    projection["obligations"].append(projection["obligations"][0])
    with pytest.raises(ValueError, match="ID collision"):
        read_obligation_id_poc(projection)


def test_rejects_distinct_queries_with_same_digest(projection, monkeypatch):
    digest = expr_translator._obligation_id_poc_digest
    monkeypatch.setattr(
        expr_translator,
        "_obligation_id_poc_digest",
        lambda domain, value: "0" * 64 if domain == "query" else digest(domain, value),
    )
    for row in projection["obligations"]:
        row["query_id"] = "0" * 64
    with pytest.raises(ValueError, match="ID collision"):
        read_obligation_id_poc(projection)


@pytest.mark.parametrize("field", ["path_id", "query_id"])
def test_rejects_digest_not_matching_tuple(projection, field):
    projection["obligations"][0][field] = "0" * 64
    with pytest.raises(ValueError, match="does not match"):
        read_obligation_id_poc(projection)


@pytest.mark.parametrize(
    ("field", "index", "value"),
    [
        ("path", 2, "branch"),
        ("path", 3, True),
        ("path", 3, 2**64),
        ("query", 2, -1),
        ("query", 3, "add"),
        ("query", 4, 0),
        ("query", 4, "-0"),
        ("query", 4, "-9223372036854775809"),
        ("query", 4, "9223372036854775808"),
    ],
)
def test_rejects_invalid_tuple(projection, field, index, value):
    projection["obligations"][0][field][index] = value
    with pytest.raises(ValueError, match=f"invalid obligation {field} tuple"):
        read_obligation_id_poc(projection)


@pytest.mark.parametrize("literal", ["-9223372036854775808", "9223372036854775807"])
def test_reads_i64_minimum_and_maximum_as_decimal_strings(projection, literal):
    row = projection["obligations"][0]
    row["query"][4] = literal
    row["query_id"] = expr_translator._obligation_id_poc_digest("query", row["query"])
    result = read_obligation_id_poc(projection)
    assert result[row["path_id"]].query[4] == literal


def test_rejects_unknown_projection_version(projection):
    projection["schema"] = "mumei.obligation-id-poc/v2"
    with pytest.raises(ValueError, match="unsupported"):
        read_obligation_id_poc(projection)
