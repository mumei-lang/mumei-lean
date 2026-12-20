import hashlib
import json
from pathlib import Path

import pytest

from expr_translator import read_higher_order_transfer


@pytest.fixture
def transfer():
    return json.loads(
        (Path(__file__).parent / "fixtures" / "higher_order_transfer.json").read_text(
            encoding="utf-8"
        )
    )


def test_consumer_matches_the_producers_position_bound_ids(transfer):
    ids = read_higher_order_transfer(transfer)
    assert (
        transfer["actual"]["requires"]["source"]
        != transfer["expected"]["requires"]["source"]
    )
    for kind, (expected, actual) in ids.items():
        assert expected == actual == transfer["actual"][kind]["query_id"]
        assert expected is not None
    assert ids["ensures"] != ids["requires"]


@pytest.mark.parametrize(
    "key", ["effects", "ownership", "termination_status", "cancellation", "requires"]
)
def test_missing_component_is_not_treated_as_default(transfer, key):
    del transfer["expected"][key]
    with pytest.raises(ValueError, match="missing higher-order contract component"):
        read_higher_order_transfer(transfer)


def test_rejects_changed_query_at_the_same_slot(transfer):
    transfer["actual"]["requires"]["query"][1] = "gt"
    with pytest.raises(ValueError, match="ID does not match"):
        read_higher_order_transfer(transfer)


def test_rejects_wrong_parameter_binding(transfer):
    transfer["actual"]["requires"]["query"][2][1] = 1
    with pytest.raises(ValueError, match="invalid higher-order query tuple"):
        read_higher_order_transfer(transfer)


@pytest.mark.parametrize("side", ["expected", "actual"])
def test_rejects_result_operand_in_requires_even_with_matching_id(transfer, side):
    clause = transfer[side]["requires"]
    clause["source"] = "result >= 0"
    clause["query"][2] = ["result"]
    encoded = json.dumps(
        [transfer["schema"], "query", clause["query"]], separators=(",", ":")
    ).encode()
    clause["query_id"] = hashlib.sha256(encoded).hexdigest()
    with pytest.raises(ValueError, match="invalid higher-order query tuple"):
        read_higher_order_transfer(transfer)


def test_rejects_transfer_without_a_callback_annotation(transfer):
    for kind in ("requires", "ensures"):
        transfer["expected"][kind] = {
            "origin": "default", "source": None, "query": None, "query_id": None,
        }
    with pytest.raises(ValueError, match="no callback annotation"):
        read_higher_order_transfer(transfer)


def test_accepts_a_default_clause_without_a_projected_id(transfer):
    transfer["expected"]["requires"] = {
        "origin": "default", "source": None, "query": None, "query_id": None,
    }
    assert read_higher_order_transfer(transfer)["requires"] == (
        None, transfer["actual"]["requires"]["query_id"],
    )


def test_rejects_a_different_effect_budget(transfer):
    transfer["expected"]["effects"] = ["Other"]
    with pytest.raises(ValueError, match="incompatible higher-order contract"):
        read_higher_order_transfer(transfer)


@pytest.mark.parametrize(
    "components",
    [
        {"ownership": ["consume"]},
        {"termination": "n", "termination_status": "declared_measure"},
        {"cancellation": "unsupported"},
    ],
)
def test_incompatible_components_cannot_be_marked_coherent(transfer, components):
    transfer["actual"].update(components)
    with pytest.raises(ValueError, match="invalid higher-order contract component"):
        read_higher_order_transfer(transfer)


@pytest.mark.parametrize("status", ["incompatible", "unresolved", "ambiguous"])
def test_does_not_consume_unresolved_or_incompatible_rows(transfer, status):
    transfer["status"] = status
    with pytest.raises(ValueError, match="not metadata-coherent"):
        read_higher_order_transfer(transfer)
