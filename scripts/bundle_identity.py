"""Compare a loaded Lean request with a freshly emitted mumei bundle."""

import json
from decimal import Decimal
from pathlib import Path


def _unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON object key")
        result[key] = value
    return result


def _reject_constant(_: str) -> None:
    raise ValueError("non-JSON number")


def _identity(value: object) -> object:
    if isinstance(value, dict):
        return {key: _identity(item) for key, item in value.items()}
    if isinstance(value, list):
        return [_identity(item) for item in value]
    return type(value), value


def _load_identity(path: Path, kind: str) -> object:
    try:
        bundle = json.loads(
            path.read_text(encoding="utf-8"),
            object_pairs_hook=_unique_object,
            parse_float=Decimal,
            parse_constant=_reject_constant,
        )
        if not isinstance(bundle, dict) or not isinstance(bundle.get("timestamp"), str):
            raise ValueError("missing or invalid envelope timestamp")
        if not isinstance(bundle.get("candidates"), list) or not isinstance(
            bundle.get("summary"), dict
        ):
            raise ValueError("invalid escalation bundle envelope")
        # Reject lone surrogate escapes before omitting the timestamp.
        bundle["timestamp"].encode("utf-8")
        del bundle["timestamp"]
        return _identity(bundle)
    except (OSError, ValueError, ArithmeticError, RecursionError):
        raise ValueError(f"invalid {kind} escalation bundle identity representation") from None


def compare_escalation_bundles(loaded: Path, regenerated: Path) -> None:
    """Reject the whole bundle on drift; never return individual candidates.

    As in mumei's `compare_loaded_escalation_bundle`, only the envelope
    timestamp is excluded. Object order and JSON formatting are immaterial;
    array order and JSON value types are not.

    The reference must come directly from an independent mumei run. Its full
    JSON shape makes unexpected or missing fields fail comparison. This is
    not a standalone schema validator or a live bridge acceptance gate.
    """
    if _load_identity(loaded, "loaded") != _load_identity(regenerated, "regenerated"):
        raise ValueError("escalation bundle evidence identity mismatch")
