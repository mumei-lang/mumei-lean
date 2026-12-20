"""Validate the local mapping against the pinned upstream option contract."""

from __future__ import annotations

import hashlib
import json
import re
import sys
from pathlib import Path

from jsonschema import Draft202012Validator

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = Path("inventory/mumei-lean-option-surface-mapping.v1.json")
CONTRACT_DIR = Path("schema/upstream-option-contract")
TAXONOMY = CONTRACT_DIR / "option-taxonomy.v1.json"
CAPABILITY = CONTRACT_DIR / "capability-contract.v1.json"
REPO = "mumei-lang/mumei-lean"
VERSION = "mumei.option-surface-mapping/v1"
REVISION = "2026-12-20.1"

# Exact upstream files from mumei@0a36806baf91e2cbf6445ea2c50a7f8c0457990e.
PINS = {
    TAXONOMY.name: "9fb1f0034f8a1fe9fbeaef2121e5ff3031d3572850f23ebe29afd90c97947d46",
    CAPABILITY.name: "7aafa3ece1d7692b894820665df7ec91d21f430994dc9ecdad840b3035e6be8f",
    "option-taxonomy.schema.json": "13d76815101f26d4955f00338a19f931a3de4c169aa7b3f15efb007c8b979a29",
    "capability-contract.schema.json": "3e48359594e1aab108c5bc4155ba8a1798d4e8a6cff08580ae0ea9bedd9690a7",
    "option-surface-mapping.schema.json": "1c5a45ec79d7b0df9a639abe0189f36884e3911c4b375a147b971276af868177",
}
VOCABULARIES = {
    "surface_kind": "surface_kinds",
    "lifecycle_state": "lifecycle_states",
    "stability_state": "stability_states",
    "inventory_state": "inventory_states",
    "provenance_kinds": "provenance_kinds",
    "evidence_identity_roles": "evidence_identity_roles",
    "secret_value_policy": "secret_value_policies",
}


def _unique_fields(pairs):
    fields = {}
    for key, value in pairs:
        if key in fields:
            raise ValueError("malformed_mapping:duplicate_json_key")
        fields[key] = value
    return fields


def _invalid_constant(_):
    raise ValueError("malformed_mapping:non_json_constant")


def parse_json(raw):
    return json.loads(raw, object_pairs_hook=_unique_fields, parse_constant=_invalid_constant)


def _require(condition, error):
    if not condition:
        raise ValueError(error)


def _schema_check(schema, value, label):
    # Validation errors may contain the rejected input; only emit a fixed diagnostic.
    _require(Draft202012Validator(schema).is_valid(value), f"malformed_mapping:{label}")


def load_contracts(root=ROOT):
    docs = {}
    for name, expected in PINS.items():
        data = (root / CONTRACT_DIR / name).read_bytes()
        _require(hashlib.sha256(data).hexdigest() == expected, "unsupported_upstream_contract_pin")
        docs[name] = parse_json(data)
    taxonomy = docs[TAXONOMY.name]
    capability = docs[CAPABILITY.name]
    _require(taxonomy["schema_version"] == "mumei.option-taxonomy/v1", "unsupported_schema_version:taxonomy")
    _require(capability["schema_version"] == "mumei.capability-contract/v1", "unsupported_schema_version:capability")
    _schema_check(docs["option-taxonomy.schema.json"], taxonomy, "taxonomy")
    _schema_check(docs["capability-contract.schema.json"], capability, "capability_contract")
    schema = docs["option-surface-mapping.schema.json"]
    _require(schema["properties"]["producer_repo"]["const"] == "mumei-lang/mumei",
             "unsupported_mapping_schema_producer_constraint")
    schema["properties"]["producer_repo"]["const"] = REPO
    return taxonomy, capability, schema


def contract_refs(taxonomy, contract):
    return {
        "taxonomy_ref": {
            "schema_version": taxonomy["schema_version"],
            "taxonomy_revision": taxonomy["taxonomy_revision"],
            "path": TAXONOMY.as_posix(),
        },
        "capability_contract_ref": {
            "schema_version": contract["schema_version"],
            "contract_revision": contract["contract_revision"],
            "path": CAPABILITY.as_posix(),
        },
    }


def validate_mapping(mapping, contracts, *, expected=None):
    taxonomy, contract, schema = contracts
    _require(isinstance(mapping, dict), "malformed_mapping:surface_mapping")
    _require(mapping.get("schema_version") == VERSION, "unsupported_schema_version:surface_mapping")
    refs = contract_refs(taxonomy, contract)
    for name, ref in refs.items():
        candidate = mapping.get(name)
        if isinstance(candidate, dict) and "schema_version" in candidate:
            _require(candidate["schema_version"] == ref["schema_version"], "unsupported_schema_version:reference")
    _schema_check(schema, mapping, "surface_mapping")
    _require(mapping["mapping_revision"] == REVISION, "unsupported_mapping_revision")
    for name, ref in refs.items():
        _require(mapping[name] == ref, "unknown_contract_reference")

    vocab = {field: {item["id"] for item in taxonomy[group]}
             for field, group in VOCABULARIES.items()}
    applicability = {item["id"] for item in taxonomy["applicability_states"]} - {"unknown"}
    facets = {item["facet_id"]: item["evidence_identity_role"] for item in taxonomy["effect_facets"]}
    capabilities = {item["capability_id"] for item in contract["capabilities"]}
    lanes = {row["execution_lane_instance_id"]: row["capability_id"] for row in contract["lane_bindings"]}

    rows = mapping["surfaces"]
    by_id = {row["canonical_id"]: row for row in rows}
    _require(len(by_id) == len(rows), "malformed_mapping:duplicate_canonical_id")
    _require(len({row["surface_id"] for row in rows}) == len(rows), "malformed_mapping:duplicate_surface_id")
    compatibility = mapping["canonical_id_compatibility"]
    withdrawn_entries = compatibility["withdrawn_ids"]
    withdrawn = {row["canonical_id"] for row in withdrawn_entries}
    _require(len(withdrawn) == len(withdrawn_entries), "malformed_mapping:duplicate_withdrawn_id")
    _require(not (withdrawn & by_id.keys()), "withdrawn_canonical_id")

    def resolve(canonical_id):
        _require(canonical_id not in withdrawn, "withdrawn_canonical_id")
        _require(canonical_id in by_id, "unknown_canonical_id")
        return by_id[canonical_id]

    for entry in [*compatibility["deprecated_ids"], *withdrawn_entries]:
        if replacement := entry.get("replacement_canonical_id"):
            resolve(replacement)

    actual_aliases = {}
    actual_deprecated = {}
    for row in rows:
        cid = row["canonical_id"]
        _require(re.fullmatch(r"mumei_lean(?:\.[a-zA-Z0-9_]+)+", cid), "unknown_canonical_id")
        for field, allowed in vocab.items():
            value = row[field]
            _require(set(value if isinstance(value, list) else [value]) <= allowed,
                     f"unknown_{field}")
        cap_ids = set(row["capabilities"])
        app = row["applicability"]
        applied = set(app["applicable_capabilities"])
        not_applied = set(app["not_applicable_capabilities"])
        _require((cap_ids | applied | not_applied) <= capabilities, "unknown_capability_id")
        _require(applied <= cap_ids and not (applied & not_applied), "malformed_mapping:capability_scope")
        _require(app["state"] in applicability, "unknown_applicability_state")
        applied_refs = set(app.get("applicable_surface_refs", []))
        excluded_refs = set(app.get("not_applicable_surface_refs", []))
        _require(not (applied_refs & excluded_refs), "malformed_mapping:surface_scope")
        for ref in sorted(applied_refs | excluded_refs):
            resolve(ref)
        for refs in row.get("profile_expansions", {}).values():
            for ref in refs:
                resolve(ref)
        _require(set(row["effect_facets"]) <= facets.keys(), "unknown_effect_facet")
        _require(set(row["evidence_identity_roles"]) == {facets[facet] for facet in row["effect_facets"]},
                 "unmapped_evidence_affecting_surface")
        if row["inventory_state"] == "inventoried":
            _require(cap_ids, "unmapped_inventoried_surface")
            _require(row["lifecycle_state"] == "active", "malformed_mapping:lifecycle_state")
        else:
            _require(row["exclusion_reason"].strip() if "exclusion_reason" in row else False,
                     "malformed_mapping:excluded_surface_without_reason")
            _require(row["lifecycle_state"] == row["inventory_state"], "malformed_mapping:lifecycle_state")
        _require(row["lifecycle_state"] != "withdrawn", "withdrawn_canonical_id")
        _require(row["surface_spellings"] == [row["spelling"], *row["aliases"]],
                 "malformed_mapping:surface_spellings")
        if row["aliases"]:
            _require(row["surface_kind"] == "cli_option", "malformed_mapping:alias_target_not_option")
            actual_aliases[cid] = (row["spelling"], row["aliases"])
        if row["lifecycle_state"] == "deprecated":
            actual_deprecated[cid] = row["exclusion_reason"]
        if row["surface_kind"] == "workflow_lane":
            lane_id = row.get("value_shape", {}).get("execution_lane_instance_id")
            _require(isinstance(lane_id, str) and lane_id in lanes, "unknown_execution_lane_id")
            _require(cap_ids == {lanes[lane_id]}, "invalid_execution_lane_capability")
        _require("env_registry" not in row, "malformed_mapping:environment_values_not_exported")

    for entry in compatibility["aliases"] + compatibility["deprecated_ids"]:
        resolve(entry["canonical_id"])
    aliases = {entry["canonical_id"]: (entry["canonical_spelling"], entry["alias_spellings"])
               for entry in compatibility["aliases"]}
    deprecated = {entry["canonical_id"]: entry["reason"] for entry in compatibility["deprecated_ids"]}
    _require(len(aliases) == len(compatibility["aliases"]) and aliases == actual_aliases,
             "malformed_mapping:alias_projection")
    _require(len(deprecated) == len(compatibility["deprecated_ids"]) and deprecated == actual_deprecated,
             "malformed_mapping:deprecation_projection")
    if expected is not None:
        _require(by_id.keys() <= {row["canonical_id"] for row in expected["surfaces"]}, "unknown_canonical_id")
        _require(mapping == expected, "option_surface_mapping_drift")


def canonical_row(mapping, canonical_id):
    """Resolve an ID from a validated mapping, preserving withdrawn semantics."""
    if any(item["canonical_id"] == canonical_id for item in mapping["canonical_id_compatibility"]["withdrawn_ids"]):
        raise ValueError("withdrawn_canonical_id")
    for row in mapping["surfaces"]:
        if row["canonical_id"] == canonical_id:
            _require(row["lifecycle_state"] != "withdrawn", "withdrawn_canonical_id")
            return row
    raise ValueError("unknown_canonical_id")


def main() -> int:
    try:
        from .generate_option_surface_mapping import build_mapping
    except ImportError:  # Direct script invocation.
        from generate_option_surface_mapping import build_mapping
    try:
        contracts = load_contracts()
        mapping = parse_json((ROOT / OUTPUT).read_bytes())
        validate_mapping(mapping, contracts, expected=build_mapping(contracts=contracts))
    except (OSError, ValueError) as exc:
        print(f"option surface mapping validation failed: {type(exc).__name__}"
              + (f": {exc}" if type(exc) is ValueError else ""), file=sys.stderr)
        return 1
    print(f"option surface mapping validated ({len(mapping['surfaces'])} surfaces)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
