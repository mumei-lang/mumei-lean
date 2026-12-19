"""Versioned execution-state object for bridge scan summaries."""
from __future__ import annotations

EXECUTION_SCHEMA_VERSION = 1

INPUT_STATES = {
    "invalid_input",
    "no_candidates",
    "candidates_found",
}
OPERATIONAL_STATES = {
    "input_rejected",
    "in_progress",
    "degraded",
    "completed",
}
BUILD_STATES = {
    "not_applicable",
    "not_requested",
    "pending",
    "success",
    "failed",
    "toolchain_missing",
}
CERTIFICATE_OUTPUT_STATES = {
    "not_applicable",
    "not_requested",
    "pending",
    "written",
    "skipped_build_failure",
}
PROMOTION_STATES = {
    "not_applicable",
    "not_run",
    "no_candidates",
    "none",
    "partial",
    "complete",
}


def derive_promotion_state(
    *,
    candidate_count: int,
    promoted_count: int,
    evaluation_completed: bool,
) -> str:
    """Derive promotion state from per-atom evidence counts.

    ``candidate_count`` and ``promoted_count`` are aggregate projections of
    per-atom metadata/certificate records. They are not independent proof
    evidence and must never be written without those underlying records.
    """
    if candidate_count == 0:
        return "no_candidates"
    if not evaluation_completed:
        return "not_run"
    if promoted_count <= 0:
        return "none"
    if promoted_count >= candidate_count:
        return "complete"
    return "partial"


def make_execution_state(
    *,
    input_state: str,
    operational_state: str,
    build_state: str,
    certificate_output_state: str,
    candidate_count: int,
    promoted_count: int = 0,
    promotion_evaluation_completed: bool = False,
) -> dict:
    """Return the additive, versioned execution object for summary JSON."""
    if input_state not in INPUT_STATES:
        raise ValueError(f"unknown input_state: {input_state}")
    if operational_state not in OPERATIONAL_STATES:
        raise ValueError(f"unknown operational_state: {operational_state}")
    if build_state not in BUILD_STATES:
        raise ValueError(f"unknown build_state: {build_state}")
    if certificate_output_state not in CERTIFICATE_OUTPUT_STATES:
        raise ValueError(
            f"unknown certificate_output_state: {certificate_output_state}"
        )
    if input_state == "invalid_input":
        promotion_state = "not_applicable"
    else:
        promotion_state = derive_promotion_state(
            candidate_count=candidate_count,
            promoted_count=promoted_count,
            evaluation_completed=promotion_evaluation_completed,
        )
    if promotion_state not in PROMOTION_STATES:  # defensive internal invariant
        raise ValueError(f"unknown promotion_state: {promotion_state}")
    return {
        "schema_version": EXECUTION_SCHEMA_VERSION,
        "input_state": input_state,
        "operational_state": operational_state,
        "build_state": build_state,
        "certificate_output_state": certificate_output_state,
        "promotion_state": promotion_state,
    }
