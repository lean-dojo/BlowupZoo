#!/usr/bin/env python3
"""Measure explicit Lean import closures and source changes at a fixed baseline.

Imports are parsed by the installed Lean compiler's actual module-header parser.
Mathlib, Lean, Init, and Std are explicit shared external boundaries: their source
lines are not counted. All resolved project/PDEAtlas/SymLean/FloatLib/etc. modules
inside that boundary are counted once per target. Code lines are nonblank lines
after removing nested Lean comments outside strings/character literals.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from functools import lru_cache
from pathlib import Path


BOUNDARIES = {"Mathlib", "Lean", "Init", "Std"}
UPSTREAM_BASELINE = "0964eac2dfb8a882a8a3f864e754890eb3904c89"
CHAR = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'")


def without_comments(source: str) -> str:
    """Preserve positions/newlines and strings; blank only actual comments."""
    chars = list(source)
    size = len(source)

    def blank(a: int, b: int) -> None:
        for k in range(a, b):
            if chars[k] != "\n":
                chars[k] = " "

    def string(i: int, hashes: str = "", interpolated: bool = False) -> int:
        # i is the opening quote; the raw prefix, if any, is already consumed.
        j = i + 1
        end = '"' + hashes
        while j < size:
            if source.startswith(end, j):
                return j + len(end)
            if not hashes and source[j] == "\\":
                j += 2
            elif interpolated and source[j] == "{":
                j = code(j + 1, closing_brace=True)
            else:
                j += 1
        return size

    def code(i: int, closing_brace: bool = False) -> int:
        depth = 0
        while i < size:
            if source.startswith("--", i):
                end = source.find("\n", i)
                end = size if end == -1 else end
                blank(i, end)
                i = end
            elif source.startswith("/-", i):
                start = i
                nesting = 1
                i += 2
                while i < size and nesting:
                    if source.startswith("/-", i):
                        nesting += 1
                        i += 2
                    elif source.startswith("-/", i):
                        nesting -= 1
                        i += 2
                    else:
                        i += 1
                blank(start, i)
            elif source[i] == "'" and (m := CHAR.match(source, i)):
                i = m.end()
            elif source[i] == "r" and (m := re.match(r'r(#+)"', source[i:])):
                i = string(i + len(m.group(0)) - 1, m.group(1))
            elif source[i] == '"':
                i = string(i, interpolated=i > 0 and source[i - 1] == "!")
            elif closing_brace and source[i] == "{":
                depth += 1
                i += 1
            elif closing_brace and source[i] == "}":
                if depth == 0:
                    return i + 1
                depth -= 1
                i += 1
            else:
                i += 1
        return i

    code(0)
    return "".join(chars)


def line_counts(source: str) -> dict[str, int]:
    return {
        "physical_lines": len(source.splitlines()),
        "code_lines": sum(bool(line.strip()) for line in without_comments(source).splitlines()),
    }


def check_lexer() -> None:
    sample = ('/- outer /- nested -/ end -/\n'
              'def a := "-- not a comment /- still string -/" -- actual\n'
              "def q := '\"'\n"
              'def r := r#"raw \\" /- text -/"#\n'
              'def s := s!"value {1 /- actual interpolation comment -/} -- text"\n'
              '/- a\n b -/\n')
    cleaned = without_comments(sample)
    assert "-- not a comment /- still string -/" in cleaned
    assert "actual interpolation comment" not in cleaned
    assert "-- text" in cleaned
    assert line_counts(sample) == {"physical_lines": 7, "code_lines": 4}


class HeaderParser:
    def __init__(self, lean: str, helper: Path, cache_path: Path, workspace: Path,
                 lean_version: str):
        self.cache_path = cache_path
        self.lean_version = lean_version
        self.cache = json.loads(cache_path.read_text()) if cache_path.exists() else {}
        self.process = subprocess.Popen(
            [str(lean), "--run", str(helper)], stdin=subprocess.PIPE,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, bufsize=1,
            cwd=workspace,
        )

    def imports(self, name: str, source: str) -> list[str]:
        digest = hashlib.sha256((self.lean_version + "\0" + source).encode()).hexdigest()
        if digest not in self.cache:
            assert self.process.stdin is not None and self.process.stdout is not None
            self.process.stdin.write(json.dumps({"name": name, "source": source}) + "\n")
            self.process.stdin.flush()
            response = self.process.stdout.readline()
            if not response:
                assert self.process.stderr is not None
                raise RuntimeError(self.process.stderr.read())
            parsed = json.loads(response)
            if parsed["has_errors"]:
                raise RuntimeError(f"Lean header parse failed: {name}")
            self.cache[digest] = sorted(set(parsed["imports"]))
        return self.cache[digest]

    def close(self) -> None:
        assert self.process.stdin is not None
        self.process.stdin.close()
        self.process.wait(timeout=15)
        self.cache_path.write_text(json.dumps(self.cache, sort_keys=True, indent=2) + "\n")


class Measurement:
    def __init__(self, workspace: Path, baseline: str, parser: HeaderParser):
        self.workspace = workspace
        self.baseline = baseline
        self.parser = parser
        self.baseline_paths = set(self.git("ls-tree", "-r", "--name-only", baseline).splitlines())
        manifest = json.loads((workspace / "lake-manifest.json").read_text())
        original_manifest = json.loads(self.git("show", f"{baseline}:lake-manifest.json"))
        self.packages = [(p["name"], workspace / ".lake/packages" / p["name"])
                         for p in manifest["packages"]]
        self.package_revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
        original_revisions = {p["name"]: p["rev"] for p in original_manifest["packages"]}
        if original_revisions != self.package_revisions:
            raise RuntimeError("Dependency revisions changed; this measurement requires identical pinned dependencies")
        for name, root in self.packages:
            actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
            if actual != self.package_revisions[name]:
                raise RuntimeError(f"Dependency {name} is not at its manifest revision")
            clean = subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "*.lean"], cwd=root)
            if clean.returncode:
                raise RuntimeError(f"Dependency {name} has changed Lean sources")

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.workspace, text=True)

    @lru_cache(maxsize=None)
    def source(self, version: str, module: str) -> tuple[str, str, str] | None:
        relative = module.replace(".", "/") + ".lean"
        if version == "baseline" and relative in self.baseline_paths:
            return relative, "BlowupZoo", self.git("show", f"{self.baseline}:{relative}")
        if version == "current" and (self.workspace / relative).is_file():
            return relative, "BlowupZoo", (self.workspace / relative).read_text()
        for name, root in self.packages:
            candidate = root / relative
            if candidate.is_file():
                path = str(Path(".lake/packages") / name / relative)
                return path, name, candidate.read_text()
        return None

    @lru_cache(maxsize=None)
    def stats(self, source: str) -> tuple[int, int]:
        row = line_counts(source)
        return row["physical_lines"], row["code_lines"]

    def closure(self, version: str, target: str) -> dict:
        todo = [target]
        visited: set[str] = set()
        records = {}
        boundaries: set[str] = set()
        unresolved: set[str] = set()
        while todo:
            module = todo.pop()
            if module in visited:
                continue
            visited.add(module)
            if module.split(".")[0] in BOUNDARIES:
                boundaries.add(module)
                continue
            loaded = self.source(version, module)
            if loaded is None:
                unresolved.add(module)
                continue
            path, origin, source = loaded
            imports = self.parser.imports(f"{version}:{path}", source)
            physical, code = self.stats(source)
            records[module] = {
                "path": path, "origin": origin, "physical_lines": physical,
                "code_lines": code, "sha256": hashlib.sha256(source.encode()).hexdigest(),
                "imports": imports,
            }
            todo.extend(imports)
        return {
            "modules": dict(sorted(records.items())),
            "external_boundaries": sorted(boundaries),
            "unresolved_nonexternal_modules": sorted(unresolved),
            "totals": {"module_count": len(records),
                       "physical_lines": sum(r["physical_lines"] for r in records.values()),
                       "code_lines": sum(r["code_lines"] for r in records.values())},
            "repository_only_totals": {
                "module_count": sum(r["origin"] == "BlowupZoo" for r in records.values()),
                "physical_lines": sum(r["physical_lines"] for r in records.values()
                                      if r["origin"] == "BlowupZoo"),
                "code_lines": sum(r["code_lines"] for r in records.values()
                                  if r["origin"] == "BlowupZoo")},
        }

    def compare(self, target: str) -> dict:
        old = self.closure("baseline", target)
        new = self.closure("current", target)
        a, b = old["modules"], new["modules"]
        removed = {m: a[m] for m in sorted(a.keys() - b.keys())}
        added = {m: b[m] for m in sorted(b.keys() - a.keys())}
        changed = {m: {"old": a[m], "new": b[m]}
                   for m in sorted(a.keys() & b.keys()) if a[m]["sha256"] != b[m]["sha256"]}
        return {
            "target": target, "baseline": old, "current": new,
            "removed": removed, "added": added, "changed": changed,
            "delta": {key: new["totals"][key] - old["totals"][key] for key in old["totals"]},
            "repository_only_delta": {
                key: new["repository_only_totals"][key] - old["repository_only_totals"][key]
                for key in old["repository_only_totals"]},
        }

    def repository_diff(self) -> dict:
        rows = {}
        for line in self.git("diff", "--numstat", self.baseline, "--", "*.lean").splitlines():
            added, removed, path = line.split("\t", 2)
            rows[path] = {"git_added_lines": int(added), "git_deleted_lines": int(removed)}
        for path in self.git("ls-files", "--others", "--exclude-standard").splitlines():
            if path.endswith(".lean"):
                rows[path] = {"git_added_lines": len((self.workspace / path).read_text().splitlines()),
                              "git_deleted_lines": 0}
        for path, row in rows.items():
            old = self.git("show", f"{self.baseline}:{path}") if path in self.baseline_paths else ""
            new = (self.workspace / path).read_text() if (self.workspace / path).exists() else ""
            row["status"] = "modified" if old else "added"
            row["old"] = line_counts(old)
            row["new"] = line_counts(new)
        return {
            "scope": "All changed/new repository .lean files, including implementation, compatibility, tests, and tooling",
            "files": dict(sorted(rows.items())),
            "git_added_lines": sum(r["git_added_lines"] for r in rows.values()),
            "git_deleted_lines": sum(r["git_deleted_lines"] for r in rows.values()),
            "physical_line_delta": sum(r["new"]["physical_lines"] - r["old"]["physical_lines"]
                                       for r in rows.values()),
            "code_line_delta": sum(r["new"]["code_lines"] - r["old"]["code_lines"]
                                   for r in rows.values()),
        }


def compact_report(full: dict) -> dict:
    def counts(record: dict) -> dict:
        return {key: record[key] for key in ("physical_lines", "code_lines")}

    def digest(closure: dict) -> str:
        inventory = [(name, row["sha256"]) for name, row in closure["modules"].items()]
        return hashlib.sha256(json.dumps(inventory, separators=(",", ":")).encode()).hexdigest()

    targets = []
    for comparison in full["targets"]:
        targets.append({
            "target": comparison["target"],
            "baseline": comparison["baseline"]["totals"],
            "current": comparison["current"]["totals"],
            "delta": comparison["delta"],
            "source_inventory_sha256": {
                "baseline": digest(comparison["baseline"]),
                "current": digest(comparison["current"])},
            "removed": {m: counts(r) for m, r in comparison["removed"].items()},
            "added": {m: counts(r) for m, r in comparison["added"].items()},
            "changed_deltas": {
                m: {key: r["new"][key] - r["old"][key]
                    for key in ("physical_lines", "code_lines")}
                for m, r in comparison["changed"].items()},
            "unresolved_nonexternal_modules": {
                "baseline": comparison["baseline"]["unresolved_nonexternal_modules"],
                "current": comparison["current"]["unresolved_nonexternal_modules"]},
        })
    return {
        "baseline_used": full["baseline_local_commit"],
        "baseline_upstream": full["baseline_remote_commit"],
        "lean_version": full["lean_version"],
        "method": full["method"],
        "package_revisions": full["package_revisions"],
        "targets": targets,
        "repository_lean_diff": {k: v for k, v in full["repository_lean_diff"].items()
                                 if k != "files"},
    }


def main() -> None:
    arg = argparse.ArgumentParser()
    arg.add_argument("--workspace", type=Path, default=Path(__file__).resolve().parents[1],
                     help="Repository root (detected from this script by default)")
    arg.add_argument("--base-ref", "--baseline", dest="baseline", default=UPSTREAM_BASELINE,
                     help="Git ref for original repository sources")
    arg.add_argument("--lean", default="lean", help="Lean executable for the pinned toolchain")
    arg.add_argument("--output", type=Path,
                     help="Compact JSON output; default docs/proof-reductions/import-closure-metrics.json")
    arg.add_argument("--details", type=Path, help="Optional complete source/import inventory JSON")
    args = arg.parse_args()
    args.workspace = args.workspace.resolve()
    if args.output is None:
        args.output = args.workspace / "docs/proof-reductions/import-closure-metrics.json"
    cache_dir = args.workspace / ".lake/proof-reductions"
    cache_dir.mkdir(parents=True, exist_ok=True)
    lean_version = subprocess.check_output([args.lean, "--version"],
                                           cwd=args.workspace, text=True).strip()
    check_lexer()
    parser = HeaderParser(args.lean, Path(__file__).resolve().with_name("ParseLeanImports.lean"),
                          cache_dir / "header-import-cache.json", args.workspace, lean_version)
    try:
        fixture = 'module\npublic import\n Mathlib.Analysis.Real.Sqrt\ndef js := "import React from x"\n'
        assert parser.imports("header-fixture", fixture) == ["Init", "Mathlib.Analysis.Real.Sqrt"]
        measurement = Measurement(args.workspace.resolve(), args.baseline, parser)
        comparisons = [measurement.compare(t) for t in
                       ["HouLuo.Blowup", "Euler.Amplification.Stability"]]
        output = {
            "baseline_local_commit": measurement.git("rev-parse", args.baseline).strip(),
            "baseline_remote_commit": UPSTREAM_BASELINE,
            "lean_version": lean_version,
            "method": {
                "imports": "Actual Lean4.35.0 Lean.Elab.parseImports module-header parser; body strings ignored",
                "external_boundaries": sorted(BOUNDARIES),
                "physical_lines": "Python str.splitlines(): all physical source lines including blanks/comments",
                "code_lines": "Nonblank lines after nested comment removal outside ordinary/raw strings and character literals; interpolation expressions lexed as Lean code",
                "limitations": "Static source import closure, not theorem-term dependency size, proof complexity, execution time, or entire project size. Boundary modules not expanded or counted.",
            },
            "package_revisions": measurement.package_revisions,
            "targets": comparisons,
            "repository_lean_diff": measurement.repository_diff(),
        }
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(json.dumps(compact_report(output), indent=2) + "\n")
        if args.details is not None:
            args.details.parent.mkdir(parents=True, exist_ok=True)
            args.details.write_text(json.dumps(output, indent=2) + "\n")
        print(json.dumps({
            "output": str(args.output),
            "targets": [{"target": c["target"], "delta": c["delta"],
                         "removed": list(c["removed"]), "added": list(c["added"]),
                         "missing_old": c["baseline"]["unresolved_nonexternal_modules"],
                         "missing_new": c["current"]["unresolved_nonexternal_modules"]}
                        for c in comparisons],
            "repository_lean_diff": {k: v for k, v in output["repository_lean_diff"].items()
                                     if k != "files"},
        }, indent=2))
    finally:
        parser.close()


if __name__ == "__main__":
    main()
