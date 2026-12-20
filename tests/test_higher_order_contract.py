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


def test_rejects_a_different_effect_budget(transfer):
    transfer["expected"]["effects"] = ["Other"]
    with pytest.raises(ValueError, match="incompatible higher-order contract"):
        read_higher_order_transfer(transfer)


@pytest.mark.parametrize("status", ["incompatible", "unresolved", "ambiguous"])
def test_does_not_consume_unresolved_or_incompatible_rows(transfer, status):
    transfer["status"] = status
    with pytest.raises(ValueError, match="not metadata-coherent"):
        read_higher_order_transfer(transfer)
