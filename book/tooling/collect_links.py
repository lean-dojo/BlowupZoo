#!/usr/bin/env python3
"""Add every Lean name linked from the chapters to content/phases.json.

Scans content/landing.md and content/chapters/*.md for `[[Full.Lean.Name]]` (or
`[[Name|label]]`) outside fenced code, asks the Lean tree which names exist (one cheap
`ExportNodes.lean resolve` run, about ten seconds), and rewrites the automatic part of
phases.json: entries marked `"auto": true` are dropped and regenerated, each existing name going
to the phase of the first chapter that links it. Curated entries (without `auto`) are never
touched. A name written without its full namespace is added when exactly one project
constant ends with it, so the link resolves; the report lists these so the chapter can be fixed.

Names that do not resolve are listed with suggestions in data/unresolved-links.md and on stdout.
The answer for every linked name goes to _build/lean/link-check.json, which
tooling/check_chapters.py reads to check the links without Lean.

Usage: python3 tooling/collect_links.py [--strict]   (--strict: exit 1 on unresolved names)
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_atlas  # noqa: E402

ROOT = export_atlas.ROOT
CHAPTERS = ROOT / "content" / "chapters"
LANDING = ROOT / "content" / "landing.md"
REPORT = ROOT / "data" / "unresolved-links.md"
NAMES = export_atlas.SCRATCH / "linked-names.txt"
RESOLVED = export_atlas.SCRATCH / "linked-names.json"
LINK_CHECK = export_atlas.SCRATCH / "link-check.json"

LINK = re.compile(r"\[\[([^\[\]\n|]+?)(?:\|[^\]\n]*)?\]\]")
FENCE = re.compile(r"^(```|~~~)")


def front_matter(text: str) -> dict:
    match = re.match(r"^---\r?\n([\s\S]*?)\r?\n---", text)
    meta = {}
    if match:
        for line in match.group(1).splitlines():
            pair = re.match(r"^([A-Za-z_][\w-]*):\s*(.*)$", line)
            if pair:
                meta[pair.group(1)] = pair.group(2).strip().strip("\"'")
    return meta


def links_in(text: str) -> list[str]:
    names, fenced = [], False
    for line in text.splitlines():
        if FENCE.match(line.strip()):
            fenced = not fenced
            continue
        if not fenced:
            names.extend(match.group(1).strip() for match in LINK.finditer(line))
    return names


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--strict", action="store_true")
    args = parser.parse_args()

    spec = json.loads(export_atlas.PHASES.read_text())
    phases = spec["phases"]
    by_chapter = {phase.get("chapter"): phase for phase in phases}
    curated = {}
    for phase in phases:
        phase["nodes"] = [node for node in phase["nodes"]
                          if not (isinstance(node, dict) and node.get("auto"))]
        for node in phase["nodes"]:
            curated[node if isinstance(node, str) else node["name"]] = phase["id"]

    # Linked names in reading order, with the phase of the first chapter that links each.
    sources = [(LANDING, "what-is-proved")] if LANDING.is_file() else []
    for file in sorted(CHAPTERS.glob("*.md")):
        text = file.read_text()
        slug = front_matter(text).get("slug") or re.sub(r"^\d{2}-", "", file.stem)
        sources.append((file, slug))
    first_phase: dict[str, str] = {}
    where: dict[str, list[str]] = {}
    for file, slug in sources:
        phase = by_chapter.get(slug)
        for name in links_in(file.read_text()):
            where.setdefault(name, [])
            if file.name not in where[name]:
                where[name].append(file.name)
            if name not in first_phase and phase is not None:
                first_phase[name] = phase["id"]
    # A name linked only from pages without a phase of their own (chapter 0, `phases: []`, or a
    # chapter missing from phases.json) goes to the last phase. Chapter 0 comes first in reading
    # order but must not claim names for the last phase before their own chapter is reached.
    for name in where:
        first_phase.setdefault(name, phases[-1]["id"])

    wanted = [name for name in first_phase if name not in curated]
    found: set[str] = set()
    missing: list[dict] = []
    # Every linked name is resolved, curated ones too, so that tooling/check_chapters.py can check
    # each [[link]] against the built tree from LINK_CHECK without running Lean.
    linked = list(first_phase)
    if linked:
        export_atlas.write_module_list()
        NAMES.write_text("\n".join(linked) + "\n")
        export_atlas.run_lean("resolve", str(export_atlas.MODULES), str(NAMES), str(RESOLVED))
        result = json.loads(RESOLVED.read_text())
        found = {entry["name"] for entry in result["found"]}
        missing = result["missing"]

    short: list[tuple[str, str]] = []
    unresolved: list[dict] = []
    added = []
    for entry in missing:
        suggestions = entry["suggestions"]
        name = entry["name"]
        if len(suggestions) == 1 and suggestions[0].endswith("." + name):
            short.append((name, suggestions[0]))
            if suggestions[0] not in curated and suggestions[0] not in found:
                found.add(suggestions[0])
                first_phase.setdefault(suggestions[0], first_phase[name])
                wanted.append(suggestions[0])
        else:
            unresolved.append(entry)
    phase_by_id = {phase["id"]: phase for phase in phases}
    for name in wanted:
        if name in found and name not in curated:
            phase_by_id[first_phase[name]]["nodes"].append({"name": name, "auto": True})
            curated[name] = first_phase[name]
            added.append(name)

    export_atlas.PHASES.write_text(json.dumps(spec, indent=2, ensure_ascii=False) + "\n")
    LINK_CHECK.write_text(json.dumps({
        "found": sorted(name for name in found if name in where or name in dict(short).values()),
        "short": dict(short),
        "missing": sorted(entry["name"] for entry in unresolved),
    }, indent=2, ensure_ascii=False) + "\n")

    lines = [f"# Unresolved [[links]] ({len(unresolved)})", ""]
    for entry in unresolved:
        hint = ", ".join(entry["suggestions"]) or "no project constant has this last component"
        lines.append(f"- `{entry['name']}` in {', '.join(where.get(entry['name'], []))}: {hint}")
    lines += ["", f"# Links written without the full namespace ({len(short)})", ""]
    lines += [f"- `{name}` resolves to `{full}` ({', '.join(where[name])})" for name, full in short]
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_text("\n".join(lines) + "\n")

    print(f"collect_links: {len(first_phase)} linked names, {len(added)} added automatically, "
          f"{len(unresolved)} unresolved, {len(short)} written short; report in {REPORT}")
    for entry in unresolved:
        print(f"  unresolved: {entry['name']} ({', '.join(where.get(entry['name'], []))})"
              + (f"; did you mean {', '.join(entry['suggestions'][:3])}" if entry["suggestions"] else ""))
    if args.strict and unresolved:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
