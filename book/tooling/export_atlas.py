#!/usr/bin/env python3
"""Build data/nodes.json from content/phases.json and the built Lean tree.

The Python half of the node export. It writes the module list of the Lean checkout, runs the Lean
exporter (`ExportNodes.lean`) there with `lake env lean --run` (reading oleans only, never
building), reduces the dependency graph to the selected nodes, attaches source excerpts and
GitHub links, validates the result, and writes `data/nodes.json`.

Usage:

    python3 tooling/export_atlas.py [--skip-lean] [--raw PATH] [--out PATH]

Environment:

    BOOK_REPO        the Lean checkout (default: the repository root)
    BOOK_REPOSITORY  GitHub URL for source links (default: the checkout's origin when that is a
                     GitHub URL, else https://github.com/Robertboy18/BlowupZoo)
    BOOK_BRANCH      branch named in source links (default: main)

The project is the libraries in PROJECT_ROOTS: BoussinesqBlowup, EulerBlowup and AffineCore for the
Alpöge–Buckmaster proofs, Core, NavierStokes and Euler for the OpenAI proofs, each a directory at the
checkout root, with its root module beside it when there is one. ComparatorChallenges is left out,
since each challenge file reuses the constant names of its solution. Each phase carries the part of
the book it belongs to, so the reader can draw one proof map per part.

Nothing is written inside the checkout: the module list and the raw export live in _build/lean.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = Path(os.environ.get("BOOK_REPO", Path(__file__).resolve().parents[1].parent))
PHASES = ROOT / "content" / "phases.json"
EXPORTER = ROOT / "tooling" / "ExportNodes.lean"
SCRATCH = ROOT / "_build" / "lean"
MODULES = SCRATCH / "modules.txt"
DEFAULT_RAW = SCRATCH / "nodes.raw.json"
DEFAULT_OUT = ROOT / "data" / "nodes.json"
DEFAULT_REPOSITORY = "https://github.com/Robertboy18/BlowupZoo"
# The project libraries, each a directory of modules at the checkout root.
PROJECT_ROOTS = ("BoussinesqBlowup", "EulerBlowup", "AffineCore", "Core", "NavierStokes", "Euler")
# The parts of the book a phase may belong to, in reading order.
PARTS = ("opening", "alpoge-buckmaster", "openai", "closing")
LEAN_TIMEOUT = 1800

KINDS = {"theorem", "def", "instance", "structure", "class", "inductive", "axiom"}
DASHES = "\u2014\u2013"


def fail(message: str) -> None:
    print(f"export_atlas: {message}", file=sys.stderr)
    raise SystemExit(1)


def git(*args: str) -> str:
    return subprocess.run(["git", *args], cwd=REPO, check=True, capture_output=True,
                          text=True, timeout=60).stdout.strip()


def repository_url() -> str:
    if os.environ.get("BOOK_REPOSITORY"):
        return os.environ["BOOK_REPOSITORY"].rstrip("/")
    try:
        origin = git("remote", "get-url", "origin")
    except (subprocess.CalledProcessError, OSError):
        origin = ""
    match = re.match(r"(?:https://github\.com/|git@github\.com:)([^/]+/[^/]+?)(?:\.git)?$", origin)
    return f"https://github.com/{match.group(1)}" if match else DEFAULT_REPOSITORY


def module_file(module: str) -> str:
    """The source file of a project module, relative to the checkout."""
    return module.replace(".", "/") + ".lean"


def write_module_list() -> list[str]:
    """Every project module with a built olean, one per line, for the exporter's imports."""
    lib = REPO / ".lake" / "build" / "lib" / "lean"
    modules = []
    for root in PROJECT_ROOTS:
        files = sorted((REPO / root).rglob("*.lean"))
        if (REPO / f"{root}.lean").is_file():
            files.insert(0, REPO / f"{root}.lean")
        for file in files:
            relative = file.relative_to(REPO).with_suffix("")
            # `<root>/Original/` proves the same names by the original routes; it cannot be imported
            # together with the default modules.
            if relative.parts[1:2] == ("Original",):
                continue
            if (lib / relative).with_suffix(".olean").is_file():
                modules.append(".".join(relative.parts))
    if not modules:
        fail(f"no built modules under {lib}; is {REPO} built?")
    SCRATCH.mkdir(parents=True, exist_ok=True)
    MODULES.write_text("\n".join(modules) + "\n")
    return modules


def run_lean(*args: str) -> None:
    command = ["timeout", str(LEAN_TIMEOUT), "lake", "env", "lean", "--run", str(EXPORTER), *args]
    print("export_atlas: (in $BOOK_REPO) " + " ".join(command[2:]), flush=True)
    result = subprocess.run(command, cwd=REPO, text=True, capture_output=True)
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    if result.returncode != 0:
        fail(f"the Lean exporter failed with status {result.returncode}")


def load_phases() -> list[dict]:
    spec = json.loads(PHASES.read_text())
    phases = spec["phases"]
    ids = [phase["id"] for phase in phases]
    if len(set(ids)) != len(ids):
        fail("phase ids in phases.json are not unique")
    for phase in phases:
        if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", phase["id"]):
            fail(f"phase id {phase['id']!r} is not a kebab-case slug")
        if phase.get("part") not in PARTS:
            fail(f"phase {phase['id']!r} has part {phase.get('part')!r}, not one of {', '.join(PARTS)}")
    return phases


def first_sentence(text: str, limit: int = 90) -> str:
    text = " ".join(text.strip().split())
    text = text.replace("`", "")
    if not text:
        return ""
    match = re.match(r"(.+?[.!?])(\s|$)", text)
    sentence = match.group(1) if match else text
    if len(sentence) > limit:
        sentence = sentence[: limit - 3].rstrip() + "..."
    return sentence


def load_graph(path: Path) -> dict[str, list[str]]:
    graph: dict[str, list[str]] = {}
    for line in path.read_text().splitlines():
        name, _, uses = line.partition("\t")
        graph[name] = uses.split()
    return graph


def reach_selected(graph: dict[str, list[str]], selected: set[str]):
    """A function from a list of constants to the selected nodes reachable from it.

    Selected constants are boundaries: they are recorded and not entered. The graph has cycles
    (an inductive type and its constructors), so reachability is computed on the strongly
    connected components, iteratively, and memoized per component.
    """
    index: dict[str, int] = {}
    low: dict[str, int] = {}
    comp: dict[str, int] = {}
    comp_reach: list[frozenset[str]] = []
    counter = 0

    def inner(node: str) -> list[str]:
        return [] if node in selected else [d for d in graph.get(node, ()) if d in graph]

    def strongconnect(root: str) -> None:
        nonlocal counter
        stack: list[str] = []
        on_stack: set[str] = set()
        work = [(root, iter(inner(root)))]
        index[root] = low[root] = counter
        counter += 1
        stack.append(root)
        on_stack.add(root)
        while work:
            node, children = work[-1]
            advanced = False
            for child in children:
                if child not in index:
                    index[child] = low[child] = counter
                    counter += 1
                    stack.append(child)
                    on_stack.add(child)
                    work.append((child, iter(inner(child))))
                    advanced = True
                    break
                if child in on_stack:
                    low[node] = min(low[node], index[child])
            if advanced:
                continue
            work.pop()
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[node])
            if low[node] == index[node]:
                members = []
                while True:
                    member = stack.pop()
                    on_stack.discard(member)
                    members.append(member)
                    if member == node:
                        break
                cid = len(comp_reach)
                reach: set[str] = set()
                for member in members:
                    comp[member] = cid
                for member in members:
                    if member in selected:
                        reach.add(member)
                        continue
                    for d in graph.get(member, ()):
                        if d in selected:
                            reach.add(d)
                        elif d in comp and comp[d] != cid:
                            reach |= comp_reach[comp[d]]
                comp_reach.append(frozenset(reach))

    def from_uses(uses: list[str]) -> set[str]:
        out: set[str] = set()
        for use in uses:
            if use in selected:
                out.add(use)
            elif use in graph:
                if use not in comp:
                    strongconnect(use)
                out |= comp_reach[comp[use]]
        return out

    return from_uses


def shallow_dependencies(deps: dict[str, set[str]]) -> dict[str, set[str]]:
    """Transitive reduction: drop every edge implied by a longer path, as the Conway generator does."""

    def ancestors(label: str) -> set[str]:
        seen: set[str] = set()
        pending = list(deps[label])
        while pending:
            dependency = pending.pop()
            if dependency in seen:
                continue
            seen.add(dependency)
            pending.extend(deps[dependency])
        return seen

    ancestor_sets = {label: ancestors(label) for label in deps}
    return {
        label: {
            dependency
            for dependency in dependencies
            if not any(
                dependency in ancestor_sets[other]
                for other in dependencies
                if other != dependency
            )
        }
        for label, dependencies in deps.items()
    }


def find_cycle(deps: dict[str, set[str]]) -> list[str]:
    state: dict[str, int] = {}
    stack: list[str] = []

    def visit(node: str) -> list[str]:
        state[node] = 1
        stack.append(node)
        for dependency in sorted(deps[node]):
            if state.get(dependency) == 1:
                return stack[stack.index(dependency):] + [dependency]
            if dependency not in state:
                cycle = visit(dependency)
                if cycle:
                    return cycle
        stack.pop()
        state[node] = 2
        return []

    for node in deps:
        if node not in state:
            cycle = visit(node)
            if cycle:
                return cycle
    return []


def field_docstring(record: dict) -> str:
    """The docstring shown for a node, with a fallback for undocumented structure fields.

    A structure field is exported as its projection function, and fields often have no doc
    comment of their own. Rather than an empty card we say what the field belongs to and quote
    the structure's docstring. The generated sentence is the only text in `docstring` that is
    not copied verbatim from the library, and the export summary reports each use.
    """
    if record["docstring"]:
        return record["docstring"]
    parent = record.get("structureParent")
    parent_doc = (record.get("structureDocstring") or "").strip()
    if not parent:
        return ""
    field = record["name"].rsplit(".", 1)[-1]
    lead = f"`{field}` is a field of the structure [[{parent}]]"
    if not parent_doc:
        return lead + ", which has no docstring of its own."
    return f"{lead}; the structure's documentation follows.\n\n{parent_doc}"


def read_source(file: str, line: int, end_line: int) -> str:
    path = REPO / file
    if not path.is_file():
        fail(f"source file {file} does not exist")
    lines = path.read_text().splitlines()
    if line < 1 or end_line < line or end_line > len(lines):
        fail(f"declaration range {line}..{end_line} is outside {file} ({len(lines)} lines)")
    return "\n".join(lines[line - 1:end_line])


def build(raw_path: Path, out_path: Path) -> dict:
    phases = load_phases()
    raw = json.loads(raw_path.read_text())
    records = raw["nodes"]
    if not records:
        fail("the exporter produced no nodes")
    names = [record["name"] for record in records]
    if len(set(names)) != len(names):
        fail("the exporter produced duplicate names")
    selected = set(names)
    curated = {node if isinstance(node, str) else node["name"]
               for phase in phases for node in phase["nodes"]}
    if selected != curated:
        fail("raw export does not match content/phases.json; rerun without --skip-lean")

    graph_path = Path(str(raw_path) + ".graph")
    if not graph_path.is_file():
        fail(f"{graph_path} is missing; rerun without --skip-lean")
    reach = reach_selected(load_graph(graph_path), selected)
    kinds = {record["name"]: record["kind"] for record in records}
    deps: dict[str, set[str]] = {}
    for record in records:
        statement = reach(record["typeUses"]) - {record["name"]}
        proof = reach(record["valueUses"]) - {record["name"]} - statement
        if record["kind"] == "theorem":
            # A theorem depends on the definitions its statement mentions and the theorems its
            # proof uses; definitions a proof merely unfolds are not listed.
            proof = {name for name in proof if kinds.get(name) == "theorem"}
        direct = (statement | proof) - {record["name"]}
        deps[record["name"]] = direct & selected
    cycle = find_cycle(deps)
    if cycle:
        # Mutual references through a structure's generated API can close a loop; break it at the
        # last edge rather than fail, and say so.
        print("export_atlas: warning: dependency cycle " + " -> ".join(cycle), file=sys.stderr)
        deps[cycle[-2]].discard(cycle[-1])
    shallow = shallow_dependencies(deps)

    repository = repository_url()
    branch = os.environ.get("BOOK_BRANCH", "main")
    try:
        revision = git("rev-parse", "HEAD")
        dirty = {line[3:] for line in git("status", "--porcelain", "--untracked-files=no").splitlines()}
    except (subprocess.CalledProcessError, OSError):
        revision, dirty = "", set()

    phase_ids = {phase["id"] for phase in phases}
    warnings: list[str] = []
    nodes = []
    for record in records:
        name = record["name"]
        if record["phase"] not in phase_ids:
            fail(f"{name} is assigned to unknown phase {record['phase']!r}")
        if not record["module"] or record["line"] == 0:
            fail(f"{name} has no source range; is it declared in an imported module?")
        file = module_file(record["module"])
        title = record["title"] or re.sub(r"(?<!\.)\.$", "", first_sentence(record["docstring"])) \
            or name.rsplit(".", 1)[-1]
        # No dashes in the site's text: an en dash between two words, as in a name pair like
        # Biot-Savart, becomes a hyphen, and any other en or em dash a comma.
        title = re.sub(r"(?<=\w)\u2013(?=\w)", "-", title)
        title = re.sub(r"\s*[\u2013\u2014]\s*", ", ", title)
        if record["kind"] not in KINDS:
            fail(f"{name} has unexpected kind {record['kind']!r}")
        lean_source = read_source(file, record["line"], record["endLine"])
        nodes.append({
            "id": name,
            "name": name,
            "kind": record["kind"],
            "phase": record["phase"],
            "title": title,
            "module": record["module"],
            "file": file,
            "line": record["line"],
            "endLine": record["endLine"],
            "url": f"{repository}/blob/{branch}/{file}#L{record['line']}-L{record['endLine']}",
            "statement": record["statement"],
            "docstring": field_docstring(record),
            "axioms": list(record["axioms"]),
            "dependencies": sorted(shallow[name], key=names.index),
            "leanSource": lean_source,
            "dirty": file in dirty,
        })

    data = {
        "source": {"repository": repository, "revision": revision, "branch": branch,
                   "dirtyFiles": len(dirty)},
        "parts": list(PARTS),
        "phases": [{key: phase[key] for key in ("id", "title", "chapter", "part") if key in phase}
                   for phase in phases],
        "nodes": nodes,
    }
    validate(data)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
    report(data, warnings, out_path)
    return data


def validate(data: dict) -> None:
    def expect(condition: bool, message: str) -> None:
        if not condition:
            fail("schema: " + message)

    phase_ids = [phase["id"] for phase in data["phases"]]
    expect(len(set(phase_ids)) == len(phase_ids), "phase ids unique")
    ids = [node["id"] for node in data["nodes"]]
    expect(len(set(ids)) == len(ids), "node ids unique")
    id_set = set(ids)
    for node in data["nodes"]:
        expect(node["phase"] in phase_ids, f"{node['id']}: phase {node['phase']!r} exists")
        expect(node["title"] != "", f"{node['id']}: title is nonempty")
        expect(1 <= node["line"] <= node["endLine"], f"{node['id']}: line range")
        expect((REPO / node["file"]).is_file(), f"{node['id']}: file")
        expect(module_file(node["module"]) == node["file"], f"{node['id']}: module matches file")
        expect(node["statement"] != "", f"{node['id']}: statement is nonempty")
        expect(all(d in id_set and d != node["id"] for d in node["dependencies"]),
               f"{node['id']}: dependencies are other node ids")
        expect(node["leanSource"].count("\n") + 1 == node["endLine"] - node["line"] + 1,
               f"{node['id']}: leanSource has one line per source line")


def report(data: dict, warnings: list[str], out_path: Path) -> None:
    nodes = data["nodes"]
    print(f"export_atlas: wrote {len(nodes)} nodes to {out_path}")
    part_of = {phase["id"]: phase["part"] for phase in data["phases"]}
    phase_of = {node["id"]: node["phase"] for node in nodes}
    for part in data["parts"]:
        local = [node for node in nodes if part_of[node["phase"]] == part]
        inner = sum(1 for node in local for d in node["dependencies"] if part_of[phase_of[d]] == part)
        print(f"  part {part}: {len(local)} nodes, {inner} edges inside the part")
    for phase in data["phases"]:
        local = [node for node in nodes if node["phase"] == phase["id"]]
        print(f"  {phase['id']}: {len(local)} nodes")
    axioms = sorted({axiom for node in nodes for axiom in node["axioms"]})
    print("  axioms used: " + (", ".join(axioms) if axioms else "none"))
    unusual = [node["id"] for node in nodes
               if set(node["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}]
    if unusual:
        print("  warning: nodes using nonstandard axioms: " + ", ".join(unusual))
    for warning in warnings:
        print(f"  warning: {warning}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--skip-lean", action="store_true", help="reuse an existing raw export")
    parser.add_argument("--raw", type=Path, default=DEFAULT_RAW)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = parser.parse_args()
    if not args.skip_lean:
        write_module_list()
        args.raw.parent.mkdir(parents=True, exist_ok=True)
        run_lean("export", str(MODULES), str(PHASES), str(args.raw))
    elif not args.raw.is_file():
        fail(f"--skip-lean given but {args.raw} does not exist")
    build(args.raw, args.out)


if __name__ == "__main__":
    main()
