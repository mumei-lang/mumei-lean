"""Generate or check the Lean repository's static option surface projections."""

from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

try:
    from .option_surface_annotations import CONFIG, ENV, SCRIPTS, WORKFLOW
    from .option_surface_capture import ROOT, capture
    from .validate_option_mapping import (
        OUTPUT, REPO, REVISION, VERSION, contract_refs, load_contracts, validate_mapping,
    )
except ImportError:  # Direct script invocation.
    from option_surface_annotations import CONFIG, ENV, SCRIPTS, WORKFLOW
    from option_surface_capture import ROOT, capture
    from validate_option_mapping import (
        OUTPUT, REPO, REVISION, VERSION, contract_refs, load_contracts, validate_mapping,
    )

HUMAN_OUTPUT = Path("docs/OPTION_SURFACE_MAPPING.md")
GENERATOR = "scripts/generate_option_surface_mapping.py"
# Removed canonical IDs belong here, not in the surface table. Do not reuse them.
WITHDRAWN_IDS = []


def _annotations():
    result = {}
    for filename, (capability, entry, options) in SCRIPTS.items():
        path = f"scripts/{filename}"
        cid = f"mumei_lean.cli.{Path(filename).stem.replace('-', '_')}"
        result[path] = (cid, capability, entry)
        for key, option in options.items():
            suffix = re.sub(r"[^a-zA-Z0-9_]", "_", key.lstrip("$-"))
            result[f"{path}:{key}"] = (f"{cid}.{suffix}", capability, option)
    for namespace, annotations in (("env", ENV), ("config", CONFIG)):
        for name, (capability, entry) in annotations.items():
            suffix = re.sub(r"[^a-zA-Z0-9_]", "_", name)
            result[f"{namespace}:{name}"] = (f"mumei_lean.{namespace}.{suffix}", capability, entry)
    for job, (capability, lane, entry) in WORKFLOW.items():
        cid = f"mumei_lean.workflow.{job.replace('-', '_')}"
        result[f"workflow:{job}"] = (cid, capability, entry | {"lane": lane})
    return result


def _row(surface, annotation, roles):
    cid, capability, entry = annotation
    inventory_state = entry["inventory_state"]
    lifecycle = "active" if inventory_state == "inventoried" else inventory_state
    caps = [capability] if isinstance(capability, str) else list(capability or ())
    kind = surface["surface_kind"]
    condition = entry.get("when")
    provenance = {
        "environment_variable": ["environment"],
        "config_key": ["config_file"],
        "workflow_lane": ["integration_injection"],
    }.get(kind, ["explicit_cli"])
    owner = surface.get("command_path")
    # Namespace facets are controlled centrally; do not fall back to "no effect".
    if not set(entry["facets"]) <= roles.keys():
        raise ValueError("unknown_effect_facet:annotation")
    return surface | {
        "canonical_id": cid,
        "inventory_state": inventory_state,
        "lifecycle_state": lifecycle,
        "stability_state": "experimental" if lifecycle == "experimental" else
                           "unstable" if lifecycle == "internal" else "stable",
        "capabilities": caps,
        "effect_facets": list(entry["facets"]),
        "evidence_identity_roles": sorted({roles[facet] for facet in entry["facets"]}),
        "applicability": {
            "state": "conditionally_applicable",
            "condition": condition or (
                f"Only when processed by {owner}." if owner else
                "Only when this surface is used in the relevant execution; static presence does not establish use."
            ),
            "applicable_capabilities": caps,
            "not_applicable_capabilities": [],
        },
        "provenance_kinds": provenance,
        "secret_value_policy": entry["secret_value_policy"],
    } | ({"exclusion_reason": entry["reason"]} if "reason" in entry else {}) | (
        {"value_shape": {"execution_lane_instance_id": entry["lane"]}} if "lane" in entry else {}
    )


def build_mapping(root=ROOT, *, contracts=None, parsers=None):
    if contracts is None:
        contracts = load_contracts(root)
    taxonomy, contract, _ = contracts
    roles = {facet["facet_id"]: facet["evidence_identity_role"] for facet in taxonomy["effect_facets"]}
    annotations = _annotations()
    captured = capture(root=root, parsers=parsers)
    surfaces = {row["surface_id"]: row for row in captured}
    if len(surfaces) != len(captured):
        raise ValueError("malformed_mapping:duplicate_surface_id")
    if missing := surfaces.keys() - annotations.keys():
        raise ValueError(f"unmapped surface: {', '.join(sorted(missing))}")
    if stale := annotations.keys() - surfaces.keys():
        raise ValueError(f"stale annotation: {', '.join(sorted(stale))}")
    rows = [_row(surfaces[key], annotations[key], roles) for key in sorted(surfaces)]
    return {
        "schema_version": VERSION,
        "mapping_revision": REVISION,
        "producer_repo": REPO,
        **contract_refs(taxonomy, contract),
        "generated_by": GENERATOR,
        "generation_inputs": [
            {"kind": "argparse_builders_and_source", "path": "scripts/"},
            {"kind": "environment_registry", "path": "scripts/cli_reference.py"},
            {"kind": "curated_annotations", "path": "scripts/option_surface_annotations.py"},
            {"kind": "workflow_jobs_and_environment", "path": ".github/workflows/"},
            {"kind": "pinned_contracts", "path": "schema/upstream-option-contract/"},
        ],
        "canonical_id_compatibility": {
            "aliases": [
                {"canonical_id": row["canonical_id"], "canonical_spelling": row["spelling"],
                 "alias_spellings": row["aliases"]}
                for row in rows if row["aliases"]
            ],
            "deprecated_ids": [
                {"canonical_id": row["canonical_id"], "reason": row["exclusion_reason"]}
                for row in rows if row["lifecycle_state"] == "deprecated"
            ],
            "withdrawn_ids": WITHDRAWN_IDS,
        },
        "surfaces": rows,
    }


def _codes(values):
    return ", ".join(f"`{value}`" for value in values) or "—"


def render_human(mapping):
    rows = mapping["surfaces"]
    counts = Counter(row["inventory_state"] for row in rows)
    lines = [
        f"<!-- Generated by `python {GENERATOR}`; do not edit by hand. -->",
        "",
        "# Mumei Lean option surface mapping",
        "",
        f"Machine-readable mapping: [`{OUTPUT}`](../{OUTPUT}).",
        "This is a static inventory, not runtime effective configuration, an evidence verdict,",
        "or adoption guidance. A lane binding does not establish that the lane executed.",
        "",
        ", ".join(f"`{status}`: {count}" for status, count in sorted(counts.items())),
        "",
        "| Canonical ID | Surface | Status | Capabilities / lane | Facets | Applicability / reason |",
        "|---|---|---|---|---|---|",
    ]
    for row in rows:
        caps = row["capabilities"]
        if lane := row.get("value_shape", {}).get("execution_lane_instance_id"):
            caps = [*caps, lane]
        note = row["applicability"]["condition"]
        if reason := row.get("exclusion_reason"):
            note += f" **Reason:** {reason}"
        lines.append(
            f"| `{row['canonical_id']}` | {_codes(row['surface_spellings'])} | "
            f"`{row['inventory_state']}` | {_codes(caps)} | {_codes(row['effect_facets'])} | "
            + note.replace("|", r"\|") + " |"
        )
    return "\n".join([*lines, ""])


def main(argv=None, *, root=ROOT) -> int:
    arguments = sys.argv[1:] if argv is None else argv
    if arguments not in ([], ["--check"]):
        print(f"usage: {GENERATOR} [--check]", file=sys.stderr)
        return 2
    try:
        contracts = load_contracts(root)
        mapping = build_mapping(root, contracts=contracts)
        validate_mapping(mapping, contracts)
        projections = {
            OUTPUT: json.dumps(mapping, indent=2, ensure_ascii=False) + "\n",
            HUMAN_OUTPUT: render_human(mapping),
        }
        for relative_path, expected in projections.items():
            path = root / relative_path
            if arguments == ["--check"]:
                if not path.is_file() or path.read_text(encoding="utf-8") != expected:
                    print(f"{relative_path} is out of date; regenerate with python {GENERATOR}", file=sys.stderr)
                    return 1
            else:
                path.write_text(expected, encoding="utf-8")
    except (OSError, ValueError) as exc:
        print(f"option surface mapping generation failed: {type(exc).__name__}"
              + (f": {exc}" if type(exc) is ValueError else ""), file=sys.stderr)
        return 1
    print(f"option surface mapping {'is current' if arguments else 'generated'} ({len(mapping['surfaces'])} surfaces)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
