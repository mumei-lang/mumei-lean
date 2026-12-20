"""Independently verify the axiom policy disclosed in Lean certificates."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import tempfile
from collections import Counter
from pathlib import Path

try:
    from .evidence_generation import (
        current_evidence_integer_encoding,
        ensure_evidence_generation_consumable,
    )
    from .axiom_audit import (
        AXIOM_AUDIT_POLICY,
        BV64_ALLOWANCE_REASON,
        BV64_REFLECTION_AXIOM,
        DEFAULT_AXIOM_AUDIT_TIMEOUT_S,
        STANDARD_KERNEL_AXIOMS,
        run_axiom_audit,
    )
except ImportError:  # direct CLI invocation
    from evidence_generation import (  # type: ignore
        current_evidence_integer_encoding,
        ensure_evidence_generation_consumable,
    )
    from axiom_audit import (
        AXIOM_AUDIT_POLICY,
        BV64_ALLOWANCE_REASON,
        BV64_REFLECTION_AXIOM,
        DEFAULT_AXIOM_AUDIT_TIMEOUT_S,
        STANDARD_KERNEL_AXIOMS,
        run_axiom_audit,
    )


# Lean 4's bare identifier classes (Init.Meta); exclude escaped identifiers.
_LETTER_LIKE = (
    "\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    "\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
)
_SEGMENT = rf"[A-Za-z_{_LETTER_LIKE}][A-Za-z_0-9'!?{_LETTER_LIKE}\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a]*"
_NAME = re.compile(rf"{_SEGMENT}(?:\.{_SEGMENT})*")
_AUDIT_FIELDS = (
    "axiom_audit", "kernel_axioms", "raw_axiom_audit_status",
    "scoped_allowance_applied", "scoped_allowance_reason", "axiom_audit_policy",
    "axiom_audit_theorem", "axiom_audit_module",
)
_MISSING = object()


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result: dict = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate JSON key")
        result[key] = value
    return result


def _invalid_constant(_value: str) -> None:
    raise ValueError("non-finite JSON constant")


def _read_json(path: Path, report: dict, digest_key: str) -> dict:
    raw = path.read_bytes()
    report[digest_key] = hashlib.sha256(raw).hexdigest()
    value = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_invalid_constant)
    if not isinstance(value, dict):
        raise ValueError("expected a JSON object")
    return value


def _atoms(payload: dict, module: str | None = None):
    keys = [key for key in ("modules", "atoms", "candidates") if key in payload]
    if len(keys) != 1:
        raise ValueError("expected exactly one of modules, atoms, or candidates")
    key = keys[0]
    if key == "modules":
        if module is not None or not isinstance(payload[key], dict):
            raise ValueError("invalid modules envelope")
        for name, cert in payload[key].items():
            if not isinstance(cert, dict):
                raise ValueError("invalid module certificate")
            yield from _atoms(cert, name)
    else:
        if not isinstance(payload[key], list):
            raise ValueError("expected a list of atoms")
        source = module if module is not None else payload.get("file")
        if source is not None and not isinstance(source, str):
            raise ValueError("invalid certificate file")
        yield from ((source, atom) for atom in payload[key])


def _axioms(value: object) -> set[str] | None:
    if not isinstance(value, list) or not all(_nonblank_string(item) for item in value):
        return None
    return set(value)


def _nonblank_string(value: object) -> bool:
    return isinstance(value, str) and bool(value) and value == value.strip()


def _matches_fields(actual: dict, expected: dict, *, require_all: bool = False) -> bool:
    for key, value in expected.items():
        if key not in actual:
            if require_all:
                return False
            continue
        if type(actual[key]) is not type(value) or actual[key] != value:
            return False
    return True


def _check_atom(atom: object, module: str | None, raw: dict | None, live_audit) -> dict:
    row = {
        "name": None, "module": module, "lane": "not_applicable", "theorem": None,
        "encoding": None, "kernel_axioms": None,
        "raw_audit_status": "not_applicable", "effective_audit_status": "not_applicable",
        "scoped_allowance_applied": False, "scoped_allowance_reason": None,
        "extra_axioms": [], "disallowed_axioms": [], "reasons": [],
    }
    reasons = row["reasons"]
    if not isinstance(atom, dict):
        row["effective_audit_status"] = "error"
        reasons.append("invalid_atom")
        return row
    name, encoding = atom.get("name"), atom.get("encoding")
    if isinstance(name, str):
        row["name"] = name
    if isinstance(encoding, str):
        row["encoding"] = encoding
    promoted = atom.get("z3_check_result") == "lean_verified" or atom.get("status") == "lean_verified"
    dual = atom.get("lean_dual_check") is not None
    copies = [
        atom[field] for field in ("lean_result_metadata", "lean_metadata")
        if atom.get(field) is not None
    ]
    malformed = any(not isinstance(copy, dict) for copy in copies)
    metas = [copy for copy in copies if isinstance(copy, dict)]
    audited = any(
        any(field in meta for field in _AUDIT_FIELDS) or meta.get("status") == "lean_verified"
        for meta in metas
    )
    if not (promoted or dual or audited or malformed):
        reasons.append("no_kernel_audit")
        return row

    row.update(lane="dual_check" if dual else "lean", effective_audit_status="error")
    if dual and (promoted or audited):
        reasons.append("conflicting_lean_lanes")
    if malformed:
        reasons.append("invalid_lean_metadata")
    if not _nonblank_string(name):
        reasons.append("invalid_atom_name")
    if "encoding" in atom and not _nonblank_string(encoding):
        reasons.append("invalid_atom_encoding")
    metadata = atom["lean_dual_check"] if dual else (metas[0] if metas else None)
    if not isinstance(metadata, dict):
        reasons.append("missing_or_invalid_lean_metadata")
        return row
    if not dual and len(metas) > 1:
        fields = (*_AUDIT_FIELDS, "status", "encoding", "lean_theorem_name", "lean_module")
        for key in fields:
            left, right = (meta.get(key, _MISSING) for meta in metas)
            if key == "kernel_axioms":
                left, right = (_axioms(value) for value in (left, right))
                if left is None or right is None:
                    reasons.append("invalid_kernel_axioms_in_metadata_copy")
                    break
            if type(left) is not type(right) or left != right:
                reasons.append("inconsistent_lean_metadata_copies")
                break

    if not dual and (
        (metadata.get("status") == "lean_verified") != promoted
        or promoted and atom.get("status") != "verified"
    ):
        reasons.append("contradictory_lean_verdict")
    if dual and atom.get("z3_check_result") != "unsat":
        reasons.append("dual_check_requires_unsat")
    if dual and (
        atom.get("status") not in ("verified", "escalation_candidate")
        or atom.get("z3_result_class") == "unknown"
        or atom.get("escalation_reason") == "spurious_candidate"
    ):
        reasons.append("invalid_dual_check_source")

    theorem = metadata.get("axiom_audit_theorem", metadata.get("lean_theorem_name"))
    lean_module = metadata.get("axiom_audit_module", metadata.get("lean_module"))
    if isinstance(theorem, str):
        row["theorem"] = theorem
    valid_reference = (
        isinstance(theorem, str) and _NAME.fullmatch(theorem)
        and isinstance(lean_module, str) and _NAME.fullmatch(lean_module)
    )
    if "axiom_audit_policy" in metadata and (
        not valid_reference
        or "axiom_audit_theorem" not in metadata or "axiom_audit_module" not in metadata
        or not theorem.startswith(lean_module + ".")
    ):
        reasons.append("invalid_versioned_audit_reference")
    kernel = _axioms(metadata.get("kernel_axioms"))
    if kernel is None:
        reasons.append("missing_or_invalid_kernel_axioms")
        return row

    extra = kernel - STANDARD_KERNEL_AXIOMS
    # bv_decide relies on kernel reflection for bv64 only. The exception
    # never covers int obligations or Lean.trustCompiler. Because this is a
    # semantic-sensitive allowance, the legacy ``encoding`` field alone is not
    # enough: unknown-generation evidence must not be promoted to a presumed
    # default mode. Require explicit exact-v1 evidence-generation metadata.
    evidence_encoding = current_evidence_integer_encoding(atom)
    scoped = evidence_encoding == "bv64" and extra == {BV64_REFLECTION_AXIOM}
    audit_error = metadata.get("axiom_audit") == "error" or metadata.get("raw_axiom_audit_status") == "error"
    raw_status = "error" if audit_error else ("rejected" if extra else "passed")
    scoped = scoped and not audit_error
    disallowed = set() if scoped else extra
    effective = "error" if audit_error else ("rejected" if disallowed else "passed")
    scope_reason = BV64_ALLOWANCE_REASON if scoped else None
    row.update(
        kernel_axioms=sorted(kernel), extra_axioms=sorted(extra), disallowed_axioms=sorted(disallowed),
        raw_audit_status=raw_status, effective_audit_status=effective,
        scoped_allowance_applied=scoped, scoped_allowance_reason=scope_reason,
    )
    if disallowed:
        reasons.append("disallowed_kernel_axioms")
    if audit_error:
        reasons.append("kernel_audit_error")
    if metadata.get("axiom_audit") != effective or (
        (promoted or metadata.get("status") == "lean_verified") and effective != "passed"
    ):
        reasons.append("producer_consumer_status_mismatch")

    policy_fields = {
        "raw_axiom_audit_status": raw_status, "scoped_allowance_applied": scoped,
        "scoped_allowance_reason": scope_reason, "axiom_audit_policy": AXIOM_AUDIT_POLICY,
        "encoding": row["encoding"] or "int",
    }
    if not _matches_fields(metadata, policy_fields, require_all="axiom_audit_policy" in metadata):
        reasons.append("certificate_policy_metadata_mismatch")
    if raw is not None:
        entry = raw.get(theorem) if isinstance(theorem, str) else None
        if not isinstance(entry, dict):
            reasons.append("raw_audit_theorem_missing")
        elif (
            _axioms(entry.get("axioms")) != kernel or _axioms(entry.get("disallowed")) != extra
            or entry.get("status") != raw_status
            or not _matches_fields(
                entry, {**policy_fields, "effective_audit_status": effective},
                require_all="axiom_audit_policy" in entry,
            )
        ):
            reasons.append("raw_audit_mismatch")
    if live_audit is not None:
        if not valid_reference:
            reasons.append("missing_or_invalid_live_theorem_reference")
        else:
            result = live_audit(lean_module, theorem)
            if result["status"] == "error":
                reasons.append("live_audit_error")
            elif result["status"] != raw_status or set(result["axioms"]) != kernel:
                reasons.append("live_audit_mismatch")
    return row


def verify_axiom_audit(
    cert: Path, *, raw_audit: Path | None = None, toolchain_file: Path | None = None,
    run_lean: bool = False, repo_dir: Path | None = None,
) -> dict:
    """Return a JSON-serializable report; never use producer verdicts as acceptance."""
    report = {
        "overall_status": "fail", "policy_version": AXIOM_AUDIT_POLICY,
        "lean_toolchain": None, "cert_sha256": None, "atoms": [], "reasons": [],
    }
    if raw_audit is not None:
        report["raw_audit_sha256"] = None
    try:
        payload = _read_json(cert, report, "cert_sha256")
        # Axiom audit is an assurance check, not semantic evidence promotion.
        # Legacy absence therefore remains auditable, but a present semantic-
        # bearing extension must be exact v1 rather than silently ignored.
        ensure_evidence_generation_consumable(payload, input_name="axiom audit certificate")
        recorded = payload.get("lean_toolchain", payload.get("lean_version"))
        if _nonblank_string(recorded) and recorded != "unknown":
            report["lean_toolchain"] = recorded
        raw = _read_json(raw_audit, report, "raw_audit_sha256") if raw_audit is not None else None
        atoms = list(_atoms(payload))
        if toolchain_file is not None:
            expected = toolchain_file.read_text(encoding="utf-8").strip()
            if not expected or expected != report["lean_toolchain"]:
                report["reasons"].append("toolchain_file_mismatch")
        elan = None
        if run_lean and not report["reasons"]:
            repo = (repo_dir or Path(__file__).resolve().parents[1]).resolve()
            pinned = (repo / "lean-toolchain").read_text(encoding="utf-8").strip()
            if not pinned or pinned != report["lean_toolchain"]:
                report["reasons"].append("live_toolchain_mismatch")
            else:
                elan = shutil.which("elan")
                if elan is None:
                    report["reasons"].append("live_elan_unavailable")
        if elan is not None:
            with tempfile.TemporaryDirectory(prefix="consumer-axiom-audit-") as directory:
                log = Path(directory) / "audit.log"

                def live_audit(lean_module: str, theorem: str) -> dict:
                    return run_axiom_audit(
                        repo, [lean_module], [theorem], log, DEFAULT_AXIOM_AUDIT_TIMEOUT_S,
                        lake_prefix=[elan, "run", pinned, "lake"],
                    )[theorem]

                report["atoms"] = [_check_atom(atom, module, raw, live_audit) for module, atom in atoms]
        else:
            report["atoms"] = [_check_atom(atom, module, raw, None) for module, atom in atoms]
    except (OSError, ValueError, RecursionError) as exc:
        report["reasons"].append(f"invalid_or_unreadable_input: {type(exc).__name__}")
    claims = Counter(row["theorem"] for row in report["atoms"] if row["theorem"] is not None)
    for row in report["atoms"]:
        if claims[row["theorem"]] > 1:
            row["reasons"].append("ambiguous_audit_theorem")
    if not report["reasons"] and all(
        row["effective_audit_status"] in {"passed", "not_applicable"}
        and row["reasons"] in ([], ["no_kernel_audit"])
        for row in report["atoms"]
    ):
        report["overall_status"] = "pass"
    return report


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert", required=True, type=Path, help="Path to the Lean certificate.")
    parser.add_argument("--raw-audit", type=Path, help="Compare the producer's per-theorem audit JSON.")
    parser.add_argument("--toolchain-file", type=Path, help="Compare the expected lean-toolchain pin.")
    parser.add_argument("--run-lean", action="store_true", help="Re-audit in a trusted, pre-built Lake project.")
    parser.add_argument("--repo-dir", type=Path, help="Lake project root for --run-lean.")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    report = verify_axiom_audit(
        args.cert, raw_audit=args.raw_audit, toolchain_file=args.toolchain_file,
        run_lean=args.run_lean, repo_dir=args.repo_dir,
    )
    print(json.dumps(report, indent=2, ensure_ascii=True))
    return 0 if report["overall_status"] == "pass" else 1


if __name__ == "__main__":
    raise SystemExit(main())
