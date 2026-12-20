"""Capture Lean option syntax without reading ambient environment values."""

from __future__ import annotations

import argparse
import ast
import hashlib
import re
from pathlib import Path

import yaml

try:
    from .cli_reference import capture_parsers
except ImportError:  # Direct script invocation.
    from cli_reference import capture_parsers

ROOT = Path(__file__).resolve().parents[1]
BRIDGE_WORKFLOW = ".github/workflows/ci.yml"
BRIDGE_JOB = "bridge-e2e"
NAMED_DEFAULTS = {
    "CATALOG": "scripts/sync_contract_constants.py",
    "DEFAULT_FIXTURES": "scripts/verifier_fault_campaign.py",
    "DEFAULT_TACTIC_SEARCH_TIMEOUT_S": "scripts/tactic_search.py",
    "HISTORY_PATH": "scripts/tactic_history.py",
}


def surface(key, kind, spelling, path, source_kind, *, aliases=(), shape=None):
    row = {
        "surface_id": key,
        "surface_kind": kind,
        "spelling": spelling,
        "surface_spellings": [spelling, *aliases],
        "aliases": list(aliases),
        "source": {"kind": source_kind, "detail": path},
    }
    if shape is not None:
        row["value_shape"] = shape
    return row


def _parser_shape(parser):
    groups = [
        {"required": group.required, "members": [a.dest for a in group._group_actions]}
        for group in parser._mutually_exclusive_groups
    ]
    return {
        "allow_abbrev": parser.allow_abbrev,
        "prefix_chars": parser.prefix_chars,
        "mutually_exclusive_groups": groups,
    }


def _ast_digest(node):
    def normalize(value):
        if isinstance(value, ast.AST):
            return (
                type(value).__name__,
                [(name, normalize(field)) for name, field in ast.iter_fields(value)
                 if field is not None and field != []],
            )
        if isinstance(value, list):
            return [normalize(item) for item in value]
        return value

    return hashlib.sha256(repr(normalize(node)).encode()).hexdigest()


def _named_default_digests(root, builder):
    names = {
        node.value.id for node in ast.walk(builder)
        if isinstance(node, ast.keyword) and node.arg == "default" and isinstance(node.value, ast.Name)
    }
    result = {}
    for name in sorted(names):
        if name not in NAMED_DEFAULTS:
            raise ValueError(f"uncaptured argparse named default: {name}")
        relative = NAMED_DEFAULTS[name]
        statements = ast.parse((root / relative).read_text(encoding="utf-8")).body
        assignment = next(
            (node for node in statements if isinstance(node, ast.Assign)
             and any(isinstance(target, ast.Name) and target.id == name for target in node.targets)),
            None,
        )
        if assignment is None:
            raise ValueError(f"missing argparse named default: {name}")
        result[name] = _ast_digest(assignment.value)
    return result


def _main_guard(node):
    return (
        isinstance(node, ast.If)
        and isinstance(node.test, ast.Compare)
        and isinstance(node.test.left, ast.Name)
        and node.test.left.id == "__name__"
        and any(isinstance(part, ast.Constant) and part.value == "__main__"
                for part in node.test.comparators)
    )


def python_surfaces(root, parsers):
    rows = []
    discovered = set()
    env_sources = {}
    for file in sorted((root / "scripts").rglob("*.py")):
        path = file.relative_to(root).as_posix()
        contents = file.read_text(encoding="utf-8")
        tree = ast.parse(contents, filename=path)
        for name, shapes in python_environment(tree, path).items():
            env_sources.setdefault(name, {})[path] = shapes
        constructors = [
            node for node in ast.walk(tree)
            if isinstance(node, ast.Call) and (
                isinstance(node.func, ast.Name) and node.func.id == "ArgumentParser"
                or isinstance(node.func, ast.Attribute) and node.func.attr == "ArgumentParser"
            )
        ]
        if constructors:
            discovered.add(path)
            if path not in parsers:
                raise ValueError(f"argparse entry point missing from builders: {path}")
            parser = parsers[path]
            builder = next(
                (node for node in tree.body
                 if isinstance(node, ast.FunctionDef) and node.name == "build_parser"),
                None,
            )
            if builder is None or len(constructors) != 1 or constructors[0] not in list(ast.walk(builder)):
                raise ValueError(f"uncaptured argparse constructor: {path}")
            shape = _parser_shape(parser) | {
                "builder_digest": _ast_digest(builder),
                "named_default_digests": _named_default_digests(root, builder),
            }
            rows.append(surface(path, "cli_command", path, path, "argparse_builder", shape=shape))
            for action in parser._actions:
                if isinstance(action, argparse._SubParsersAction):
                    raise ValueError(f"uncaptured argparse subparser: {path}")
                spelling, *aliases = action.option_strings or [action.dest]
                value_type = action.type
                rows.append(surface(
                    f"{path}:{action.dest}",
                    "cli_option" if action.option_strings else "cli_positional",
                    spelling, path, "argparse_builder", aliases=aliases,
                    shape={
                        "dest": action.dest,
                        "action": type(action).__name__,
                        "type": getattr(value_type, "__name__", type(value_type).__name__),
                        "nargs": action.nargs,
                        "required": action.required,
                        "hidden": action.help == argparse.SUPPRESS,
                        "has_choices": action.choices is not None,
                    },
                ) | {"command_path": path})
        elif contents.startswith("#!") or any(_main_guard(node) for node in tree.body):
            rows.append(surface(path, "script_surface", path, path, "python_entrypoint"))
            main = next((node for node in tree.body
                         if isinstance(node, ast.FunctionDef) and node.name == "main"), None)
            if main is not None:
                options = {
                    node.value for node in ast.walk(main)
                    if isinstance(node, ast.Constant) and isinstance(node.value, str)
                    and re.fullmatch(r"--[a-z][a-z0-9-]*", node.value)
                }
                for option in sorted(options):
                    rows.append(surface(f"{path}:{option}", "cli_option", option,
                                        path, "python_entrypoint") | {"command_path": path})
    if discovered != parsers.keys():
        raise ValueError("stale argparse builder registration")
    return rows, env_sources


def python_environment(tree, path):
    """Resolve direct os reads and the existing repo helper / Lake env copy."""
    reads = {}
    os_names = {"os"}
    get_names = set()
    environ_names = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            os_names.update(n.asname or n.name for n in node.names if n.name == "os")
        elif isinstance(node, ast.ImportFrom) and node.module == "os":
            if any(n.name == "*" for n in node.names):
                raise ValueError(f"unresolved environment access: {path}:{node.lineno}")
            get_names.update(n.asname or n.name for n in node.names if n.name == "getenv")
            environ_names.update(n.asname or n.name for n in node.names if n.name == "environ")

    def os_attr(node, attr):
        return (isinstance(node, ast.Attribute) and node.attr == attr
                and isinstance(node.value, ast.Name) and node.value.id in os_names)

    def direct_environ(node):
        return (os_attr(node, "environ")
                or isinstance(node, ast.Name) and node.id in environ_names)

    def record(key, node, *, repo_helper=False):
        if isinstance(key, ast.Constant) and isinstance(key.value, str):
            reads.setdefault(key.value, []).append(_ast_digest(node))
        elif not (repo_helper and isinstance(key, ast.Name) and key.id == "env_name"):
            raise ValueError(f"unresolved environment access: {path}:{node.lineno}")

    class Visitor(ast.NodeVisitor):
        function = None

        def visit_FunctionDef(self, node):
            old, self.function = self.function, node.name
            self.generic_visit(node)
            self.function = old

        visit_AsyncFunctionDef = visit_FunctionDef

        def visit_Call(self, node):
            func = node.func
            if (os_attr(func, "getenv") or isinstance(func, ast.Name) and func.id in get_names
                or isinstance(func, ast.Attribute) and func.attr == "get"
                and direct_environ(func.value)):
                key = node.args[0] if node.args else next(
                    (kw.value for kw in node.keywords if kw.arg == "key"), None
                )
                record(key, node, repo_helper=self.is_repo_helper)
            elif (path == "scripts/sync_contract_constants.py" and isinstance(func, ast.Name)
                  and func.id == "_repo_arg"):
                record(node.args[1] if len(node.args) > 1 else None, node)
            elif (path == "scripts/lean_to_executable.py" and isinstance(func, ast.Attribute)
                  and func.attr == "get" and isinstance(func.value, ast.Name)
                  and func.value.id == "env"):
                record(node.args[0] if node.args else None, node)
            elif (isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name)
                  and (func.value.id, func.attr) in {("shutil", "which"), ("Path", "home")}):
                name = "PATH" if func.attr == "which" else "HOME"
                reads.setdefault(name, []).append(_ast_digest(node))
            else:
                self.generic_visit(node)
                return
            # Visit defaults or nested accesses without treating the handled receiver as an alias.
            for argument in [*node.args, *(kw.value for kw in node.keywords)]:
                self.visit(argument)

        def visit_Subscript(self, node):
            if direct_environ(node.value) or (
                path == "scripts/lean_to_executable.py" and isinstance(node.value, ast.Name)
                and node.value.id == "env"
            ):
                record(node.slice, node, repo_helper=self.is_repo_helper)
                self.visit(node.slice)
            else:
                self.generic_visit(node)

        def visit_Attribute(self, node):
            if (path == "scripts/lean_to_executable.py" and self.function == "_lake_env"
                and node.attr == "copy" and direct_environ(node.value)):
                return  # Inherit the environment for subprocesses; don't enumerate its values.
            if direct_environ(node) or any(os_attr(node, attr) for attr in ("environb", "getenv", "getenvb")):
                raise ValueError(f"unresolved environment access: {path}:{node.lineno}")
            self.generic_visit(node)

        def visit_Name(self, node):
            if direct_environ(node) or node.id in get_names:
                raise ValueError(f"unresolved environment access: {path}:{node.lineno}")

        @property
        def is_repo_helper(self):
            return path == "scripts/sync_contract_constants.py" and self.function == "_repo_arg"

    Visitor().visit(tree)
    if path == "scripts/sync_contract_constants.py":
        helper = next((node for node in tree.body if isinstance(node, ast.FunctionDef)
                       and node.name == "_repo_arg"), None)
        if helper is None:
            raise ValueError("missing repository environment resolver")
        for name in reads:
            reads[name].append(_ast_digest(helper))
    return {key: sorted(shapes) for key, shapes in reads.items()}


def shell_surfaces(root, env_sources):
    rows = []
    for file in sorted((root / "scripts").rglob("*.sh")):
        path = file.relative_to(root).as_posix()
        contents = file.read_text(encoding="utf-8")
        rows.append(surface(
            path, "script_surface", path, path, "shell_script",
            shape={"source_digest": hashlib.sha256(contents.encode()).hexdigest()},
        ))
        for position in sorted(set(re.findall(r"\$\{?([1-9][0-9]*)\b", contents))):
            rows.append(surface(f"{path}:${position}", "cli_positional", f"${position}",
                                path, "shell_script") | {"command_path": path})
        if re.search(r"(?m)^\s*(getopts\b|while\b.*\$\{?[#@*]|case\b.*\$\{?[1-9])", contents):
            raise ValueError(f"uncaptured shell argument parser: {path}")
        for name in sorted(set(re.findall(r"\$\{?([A-Z][A-Z0-9_]*)\b", contents))):
            if not re.search(rf"(?m)^\s*{name}=", contents):
                env_sources.setdefault(name, {})[path] = ["shell_expansion"]
        for name in re.findall(r"(?m)^\s*([A-Z][A-Z0-9_]*)=\"?\$[A-Z_]+\"?\s+lake\b", contents):
            env_sources.setdefault(name, {})[path] = ["shell_subprocess_assignment"]
    return rows


def _workflow_surfaces(root, env_sources):
    for file in sorted((root / ".github/workflows").iterdir()):
        if file.suffix not in {".yml", ".yaml"}:
            continue
        path = file.relative_to(root).as_posix()
        try:
            workflow = yaml.safe_load(file.read_text(encoding="utf-8"))
        except yaml.YAMLError:
            raise ValueError(f"malformed workflow: {path}") from None
        if not isinstance(workflow, dict) or not isinstance(workflow.get("jobs"), dict):
            raise ValueError(f"malformed workflow: {path}")
        def record(scope, location):
            if not isinstance(scope, dict):
                raise ValueError(f"malformed workflow environment scope: {path}")
            env = scope.get("env", {})
            if not isinstance(env, dict) or not all(isinstance(name, str) for name in env):
                raise ValueError(f"unresolved workflow environment registry: {path}")
            for name in env:
                env_sources.setdefault(name, {}).setdefault(path, []).append(location)

        record(workflow, "workflow")
        for job_id, job in sorted(workflow["jobs"].items()):
            record(job, f"job:{job_id}")
            for index, step in enumerate(job.get("steps", [])):
                record(step, f"job:{job_id}:step:{step.get('id', index)}")
        if path == BRIDGE_WORKFLOW:
            binding_job = workflow["jobs"].get(BRIDGE_JOB, {})
            if not binding_job.get("steps"):
                raise ValueError(f"missing workflow job: {BRIDGE_WORKFLOW}#{BRIDGE_JOB}")
    if not (root / BRIDGE_WORKFLOW).is_file():
        raise ValueError(f"missing workflow: {BRIDGE_WORKFLOW}")
    return [surface(f"workflow:{BRIDGE_JOB}", "workflow_lane", BRIDGE_JOB,
                    f"{BRIDGE_WORKFLOW}#{BRIDGE_JOB}", "github_actions_job")]


def capture(root=ROOT, parsers=None):
    if parsers is None:
        parsers = dict(capture_parsers())
    rows, env_sources = python_surfaces(root, parsers)
    rows.extend(shell_surfaces(root, env_sources))
    rows.extend(_workflow_surfaces(root, env_sources))
    registry_file = root / "scripts/cli_reference.py"
    registry = next(
        (node for node in ast.parse(registry_file.read_text(encoding="utf-8")).body
         if isinstance(node, ast.Assign) and any(
             isinstance(target, ast.Name) and target.id == "ENVIRONMENT_VARIABLES"
             for target in node.targets
         )),
        None,
    )
    if registry is None:
        raise ValueError("missing public environment registry")
    registered = {name for name, _, _ in ast.literal_eval(registry.value)}
    if missing := registered - env_sources.keys():
        raise ValueError(f"stale public environment registry: {sorted(missing)}")
    for name, sites in sorted(env_sources.items()):
        shape = {"read_sites": sites}
        if name in registered:
            shape["registry_digest"] = _ast_digest(registry.value)
        rows.append(surface(f"env:{name}", "environment_variable", name, ", ".join(sites),
                            "environment_source", shape=shape))
    for name, read_by in {
        "lean-toolchain": "lean_to_executable.py, verify_axiom_audit.py, CI",
        "lakefile.lean": "Lean/Lake build targets",
        "lake-manifest.json": "Lake dependency resolution",
        "bridge_lemma_catalog.json": "bridge catalog resolution",
        "data/tactic_search_history.json": "bridge tactic search ordering",
    }.items():
        if not (root / name).is_file():
            raise ValueError(f"missing configuration surface: {name}")
        rows.append(surface(f"config:{name}", "config_key", name, name,
                            "project_config", shape={"scope": read_by}))
    return rows
