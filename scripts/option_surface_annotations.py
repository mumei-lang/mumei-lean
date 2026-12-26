"""Reviewed option meanings, keyed by entry point and argparse destination."""

READ = "execution_behavior.filesystem_read"
WRITE = "execution_behavior.filesystem_write"
VERIFY = "execution_behavior.verification_execution"
COMPILE = "execution_behavior.compilation"
GENERATE = "execution_behavior.code_generation"
EXECUTE = "execution_behavior.program_execution"
TOOL = "execution_behavior.external_tool_invocation"
PATH = "artifact_output.path_selection"
EVIDENCE = "artifact_output.evidence_emission"
DIAGNOSTIC = "artifact_output.diagnostic_emission"
TRUST = "trust_admission.external_certificate_acceptance"
BRIDGE = "trust_admission.external_proof_bridge"
FRESH = "trust_admission.evidence_freshness"
PINS = "consumer_policy.evidence_pin"
PIN_TOOL = "consumer_policy.toolchain_pin"
RUNTIME = "consumer_policy.runtime_policy"
CACHE = "cache_reuse.proof_cache"
TIME = "solver_resource.external_tool_timeout"
RESOLUTION = "environment.toolchain_resolution"
GENERAL = "operational.general"

LEAN = "lean_escalation"
BUILD = "build_artifact"
TRACE = "conformance_traceability"


def option(*facets, when=None, state="inventoried", reason=None, secret="not_sensitive"):
    entry = {"facets": facets, "inventory_state": state, "secret_value_policy": secret}
    if when:
        entry["when"] = when
    if reason:
        entry["reason"] = reason
    return entry


def script(capability, command, options=None):
    return capability, command, options or {}


HELP = option(GENERAL, when="Prints usage and exits without executing the command.")
SCRIPTS = {
    "assess_structural_lemma_trigger_applicability.py": script(
        TRACE, option(READ, DIAGNOSTIC), {
            "help": HELP, "repo": option(READ), "output": option(PATH, DIAGNOSTIC),
        },
    ),
    "bridge.py": script(LEAN, option(READ, GENERATE, VERIFY, EVIDENCE, BRIDGE), {
        "help": HELP,
        "cert": option(READ, TRUST),
        "bundle": option(READ, TRUST),
        "escalation_bundle": option(READ, TRUST),
        "scan_unknown": option(READ, TRUST, when="Scans a core checkout for certificates; scanning alone does not promote evidence."),
        "out_dir": option(PATH, WRITE),
        "module_prefix": option(PATH, GENERATE),
        "lean_cert_out": option(PATH, EVIDENCE, PINS, when="When export is enabled, requires current producer semantic metadata; does not imply Lean acceptance."),
        "summary_json": option(PATH, DIAGNOSTIC),
        "lean_version": option(EVIDENCE, when="Labels exported evidence; does not select the Lean compiler."),
        "no_build": option(COMPILE, VERIFY, when="Skips the Lake build; does not establish a fresh kernel check."),
        "dual_check": option(VERIFY, TRUST, when="Also selects eligible solver-verified atoms for a Lean audit, rather than only unknown candidates."),
        "ci_mode": option(
            VERIFY, EVIDENCE, state="deprecated",
            reason="Legacy observability mode can return success after a failed Lake build; it skips export in that case.",
        ),
        "no_export": option(EVIDENCE, when="Disables certificate export without asserting any semantic default for legacy inputs."),
        "no_tactic_search": option(VERIFY, when="Disables automatic tactic search; does not disable every verification step."),
        "tactic_search_history": option(PATH, CACHE, when="Used only if tactic search and history use are enabled."),
        "no_tactic_search_history": option(CACHE),
        "record_tactic_search_history": option(CACHE, WRITE, when="Records successful tactic search results when history is available."),
        "tactic_search_timeout": option(TIME, when="Per obligation, only for automatic tactic search; not a whole-run Lake budget."),
        "failure_report": option(PATH, DIAGNOSTIC),
        "external_proofs": option(READ, BRIDGE, when="Caller-supplied bodies must still pass kernel and export checks."),
        "replay_evidence": option(PATH, EVIDENCE, when="Emits replay evidence, not a production translator-correctness assertion."),
        "canonical_contract_report": option(
            READ, "integration_injection.provenance_metadata",
            when="Scoped to the bounded arithmetic semantic-correspondence pilot.",
            state="experimental", reason="Pilot semantic anchor, not a production translator correctness guarantee.",
        ),
        "repo_dir": option(READ, RESOLUTION),
    }),
    "build_structural_lemma_natural_case_scan.py": script(
        TRACE, option(READ, DIAGNOSTIC), {
            "help": HELP, "repos_root": option(READ), "output": option(PATH, DIAGNOSTIC),
        },
    ),
    "check_authorization_model.py": script(
        TRACE, option(VERIFY, TOOL, DIAGNOSTIC),
        {"help": HELP, "out_dir": option(PATH, WRITE)},
    ),
    "check_effect_trace_world.py": script(
        TRACE, option(READ, VERIFY, TOOL, DIAGNOSTIC), {
            "help": HELP, "corpus": option(READ),
            "mumei_bin": option(EXECUTE, when="Runs the given binary to record the reports the model is compared with."),
            "write_corpus": option(PATH, WRITE),
            "profile": option(READ), "trace": option(READ),
        },
    ),
    "check_structural_lemmas.py": script(
        TRACE, option(VERIFY, TOOL, DIAGNOSTIC),
        {"help": HELP, "out_dir": option(PATH, WRITE)},
    ),
    "check_translator_acceptance.py": script(
        TRACE, option(READ, VERIFY, RUNTIME, DIAGNOSTIC), {
            "help": HELP, "evidence": option(READ, TRUST),
            "output": option(PATH, DIAGNOSTIC),
            "claim_dir": option(PATH, WRITE, when="Emits a historical claim and input manifests after the checker runs; does not admit evidence."),
            "report_only": option(RUNTIME, when="Reports the decision without enforcing acceptance via the exit status."),
        },
    ),
    "export_cert.py": script(LEAN, option(READ, EVIDENCE, TRUST, FRESH), {
        "help": HELP,
        "input_cert": option(READ, TRUST),
        "build_log": option(READ, TRUST),
        "proved_atoms": option(READ, TRUST),
        "lean_version": option(EVIDENCE, when="Labels the certificate; does not choose a toolchain."),
        "out": option(PATH, EVIDENCE),
    }),
    "ingest_cert.py": script(LEAN, option(READ, GENERATE, TRUST), {
        "help": HELP, "input": option(READ, TRUST),
        "bundle": option(TRUST, when="Selects the escalation bundle format instead of a proof certificate."),
        "out": option(PATH, WRITE), "module_prefix": option(PATH, GENERATE),
        "print_summary": option(DIAGNOSTIC),
        "external_proofs": option(READ, BRIDGE, when="Injects proof bodies; ingest itself does not kernel-check them."),
    }),
    "lean_to_executable.py": script(BUILD, option(COMPILE, TOOL, EXECUTE, EVIDENCE), {
        "help": HELP, "project_dir": option(READ, RESOLUTION),
        "module": option(COMPILE), "target": option(COMPILE),
        "out_dir": option(PATH, WRITE), "cert": option(READ, TRUST, PINS),
        "binary_name": option(PATH), "lake": option(TOOL, RESOLUTION),
        "run_args": option(EXECUTE, when="Used only when binary execution is requested."),
        "run_timeout": option(TIME, when="Applies to running the binary, not to Lake build."),
    }),
    "sync_contract_constants.py": script(
        TRACE, option(READ, WRITE, "integration_injection.provenance_metadata"), {
            "help": HELP, "check": option(VERIFY),
            "write": option(WRITE, "integration_injection.provenance_metadata"),
            "catalog": option(READ, "integration_injection.provenance_metadata"),
            "mumei_repo": option(READ, WRITE), "mumei_agent_repo": option(READ, WRITE),
            "require_siblings": option(RUNTIME), "print_values": option(DIAGNOSTIC),
        },
    ),
    "verifier_fault_campaign.py": script(None, option(
        READ, DIAGNOSTIC, state="internal",
        reason="Exercises fixed synthetic adapters only; does not run the bridge or admit proof evidence.",
    ), {
        "help": option(GENERAL, state="internal", reason="Prints synthetic campaign usage without running it."),
        "fixtures": option(READ, state="internal", reason="Selects synthetic controls and faults."),
        "output": option(PATH, WRITE, DIAGNOSTIC, state="internal", reason="Selects the diagnostic report path."),
        "domains": option(GENERAL, state="internal", reason="Selects synthetic domains to exercise."),
        "fail_on_undetected": option(GENERAL, state="internal", reason="Sets the exit policy for undetected faults."),
        "fail_on_incomplete": option(GENERAL, state="internal", reason="Sets the exit policy for incomplete faults."),
    }),
    "verify_axiom_audit.py": script(TRACE, option(VERIFY, TRUST, PIN_TOOL), {
        "help": HELP, "cert": option(READ, TRUST),
        "raw_audit": option(READ, PINS),
        "toolchain_file": option(READ, PIN_TOOL),
        "run_lean": option(VERIFY, TOOL, when="Requests a live Lean audit replay."),
        "repo_dir": option(READ, RESOLUTION, when="Used as the working directory for live replay."),
    }),
    "build.sh": script(BUILD, option(COMPILE, TOOL, "execution_behavior.network_access")),
    "build-target.sh": script(BUILD, option(COMPILE, TOOL, "execution_behavior.network_access"), {
        "$1": option(COMPILE),
    }),
    "validate_structural_lemma_natural_case_scan.py": script(
        TRACE, option(READ, VERIFY),
    ),
    "check_test_lane_registration.py": script(None, option(
        VERIFY, state="internal", reason="Repository CI test selection check; does not accept producer proof evidence.",
    )),
    "gen_cli_reference.py": script(None, option(
        WRITE, DIAGNOSTIC, state="internal", reason="Contributor CLI documentation projection and drift check.",
    ), {"--check": option(VERIFY, state="internal", reason="Checks the generated CLI reference without writing.")}),
    "generate_option_surface_mapping.py": script(None, option(
        WRITE, DIAGNOSTIC, state="internal", reason="Contributor static mapping projection; does not accept proof evidence.",
    ), {"--check": option(VERIFY, state="internal", reason="Checks both static projections without writing.")}),
    "profile_boundary_audit.py": script(None, option(
        WRITE, DIAGNOSTIC, state="internal", reason="Contributor translator boundary audit; does not accept proof evidence.",
    ), {
        "--check": option(VERIFY, state="internal", reason="Checks the committed boundary report without writing."),
        "--write": option(WRITE, state="internal", reason="Refreshes the committed boundary report."),
    }),
    "validate_option_mapping.py": script(None, option(
        READ, VERIFY, state="internal", reason="Contributor static mapping validator; does not accept proof evidence.",
    )),
}

ENV = {
    "MUMEI_REPO": (TRACE, option(READ, WRITE, when="Fallback only when --mumei-repo is omitted.")),
    "MUMEI_AGENT_REPO": (TRACE, option(READ, WRITE, when="Fallback only when --mumei-agent-repo is omitted.")),
    "OSTYPE": (BUILD, option(
        GENERAL, state="internal", reason="Bash platform metadata selects the CPU-count command in build helpers.",
    )),
    "PATH": ((BUILD, LEAN, TRACE), option(
        RESOLUTION, TOOL, secret="omitted",
        when="Used for Lake and elan lookup; the local elan bin directory can take precedence.",
    )),
    "PYTHONPATH": (None, option(
        RESOLUTION, state="internal", secret="omitted",
        reason="Resolves repository-local Python test modules in the synthetic campaign lane.",
    )),
    "HOME": (BUILD, option(
        RESOLUTION, secret="omitted",
        when="On POSIX systems the home directory can resolve the local elan bin path.",
    )),
    "LEAN_NUM_THREADS": (BUILD, option(
        COMPILE, state="internal",
        reason="Build scripts derive and inject this Lake thread count from detected CPUs, overriding caller settings.",
    )),
    "MUMEI_LEAN_SKIP_LIVE": (None, option(
        VERIFY, state="internal",
        reason="Offline pytest selector used by contributors and CI, not a bridge evidence-generation mode.",
    )),
    "BRIDGE_RC": (None, option(
        "integration_injection.provenance_metadata", state="internal",
        reason="Weekly bridge scan passes its step exit code to the reporting step; not a caller configuration knob.",
    )),
}

CONFIG = {
    "lean-toolchain": (LEAN, option(RESOLUTION, PIN_TOOL)),
    "lakefile.lean": (BUILD, option(READ, COMPILE)),
    "lake-manifest.json": (BUILD, option(READ, PIN_TOOL)),
    "bridge_lemma_catalog.json": (LEAN, option(READ, GENERATE, FRESH)),
    "data/tactic_search_history.json": (LEAN, option(
        READ, CACHE, when="Used when history-based tactic ordering is enabled and the default history file is selected.",
    )),
}

WORKFLOW = {
    "bridge-e2e": (
        LEAN,
        "lean-bridge",
        option(VERIFY, BRIDGE, when="Only the toolchain-backed portions exercise fresh kernel checks; a static binding does not assert execution."),
    ),
}
