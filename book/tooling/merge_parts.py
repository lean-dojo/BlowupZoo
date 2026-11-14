#!/usr/bin/env python3
"""Merge the chapters' parts in content/_parts into content/references.json and content/phases.json.

Each chapter keeps its references in `_parts/refs-chNN.json` (a list of entries with `key`,
`authors`, `title`, `venue`, `year`, `url`) and its phase in `_parts/phases-chNN.json` (one phase
object `{"id", "title", "chapter", "nodes"}`, or a list of them).

References: the parts come first, in file order, then the entries already in references.json
(written by select_references.py from tooling/references_pool.py). The first entry with a key
wins, so a chapter's own entry overrides a pool entry that happens to share its key. A later entry
with the same key and different fields is reported. The result is sorted by key, which fixes the
citation numbers.

Phases: a phase from the parts replaces the phase with the same id. Its `auto: true` entries (the
nodes tooling/collect_links.py collected from chapter links) are kept unless a phase now lists the
name itself, so an export made before the merge still matches. Phases no part defines are kept.
The phases are ordered by chapter number, taken from the chapter files and else from the part's
file name, and every top-level field other than `phases` (such as `_comment`) is kept.

Running it twice gives the same files.

Usage: python3 tooling/merge_parts.py [--content DIR]   (DIR defaults to content/)
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FIELDS = ("key", "authors", "title", "venue", "year", "url")


def fail(message: str) -> None:
    raise SystemExit(f"merge_parts: {message}")


def warn(message: str) -> None:
    print(f"merge_parts: warning: {message}")


def read_json(path: Path):
    try:
        return json.loads(path.read_text())
    except (OSError, ValueError) as error:
        fail(f"{path}: {error}")


def part_number(path: Path) -> int | None:
    match = re.search(r"ch(\d+)", path.stem)
    return int(match.group(1)) if match else None


def cited_keys(content: Path) -> set[str]:
    files = [content / "landing.md", *sorted((content / "chapters").glob("*.md"))]
    return {key for file in files if file.is_file()
            for key in re.findall(r"\[@([A-Za-z0-9_:.-]+)\]", file.read_text())}


def merge_references(content: Path) -> None:
    target = content / "references.json"
    parsed = read_json(target) if target.is_file() else []
    existing = parsed if isinstance(parsed, list) else parsed.get("references", [])
    merged: dict[str, dict] = {}
    origin: dict[str, str] = {}
    sources = []
    for part in sorted((content / "_parts").glob("refs-*.json")):
        extra = read_json(part)
        sources.append((part.name, extra if isinstance(extra, list) else extra.get("references", [])))
    sources.append((target.name, existing))
    for source, entries in sources:
        for entry in entries:
            if not isinstance(entry, dict) or not entry.get("key"):
                fail(f"{source}: every reference needs a key, found {entry!r}")
            key = str(entry["key"])
            if key not in merged:
                merged[key], origin[key] = entry, source
                continue
            first = merged[key]
            if any(str(first.get(field) or "") != str(entry.get(field) or "") for field in FIELDS):
                warn(f"reference {key} in {source} differs from the one in {origin[key]}; "
                     f"keeping {origin[key]}")
    references = [merged[key] for key in sorted(merged)]
    target.write_text(json.dumps(references, indent=2, ensure_ascii=False) + "\n")
    uncited = sorted(set(merged) - cited_keys(content))
    print(f"merge_parts: {len(references)} references ({len(existing)} from {target.name}, "
          f"{len(sources) - 1} part files)"
          + (f"; not cited anywhere: {', '.join(uncited)}" if uncited else ""))


def node_name(node) -> str:
    return node if isinstance(node, str) else node["name"]


def is_auto(node) -> bool:
    return isinstance(node, dict) and bool(node.get("auto"))


def merge_phases(content: Path) -> None:
    target = content / "phases.json"
    spec = read_json(target) if target.is_file() else {}
    if not isinstance(spec, dict):
        fail(f"{target}: expected an object with a phases list")
    current = spec.get("phases", [])

    numbers = {}
    for file in (content / "chapters").glob("*.md"):
        if re.match(r"\d{2}-", file.name):
            numbers[file.stem[3:]] = int(file.stem[:2])

    parts: dict[str, dict] = {}
    part_numbers: dict[str, int | None] = {}
    defined_in: dict[str, str] = {}
    files = sorted((content / "_parts").glob("phases-*.json"))
    for part in files:
        loaded = read_json(part)
        for phase in loaded if isinstance(loaded, list) else [loaded]:
            if not isinstance(phase, dict) or not phase.get("id") or not isinstance(phase.get("nodes"), list):
                fail(f"{part.name}: a phase needs an id and a nodes list")
            for node in phase["nodes"]:
                if not (isinstance(node, str) or isinstance(node, dict) and isinstance(node.get("name"), str)):
                    fail(f"{part.name}: node entries must be names or objects with a name, found {node!r}")
            if phase["id"] in parts:
                fail(f"phase {phase['id']!r} is defined in both {defined_in[phase['id']]} and {part.name}")
            parts[phase["id"]] = phase
            part_numbers[phase["id"]] = part_number(part)
            defined_in[phase["id"]] = part.name

    kept = [phase for phase in current if phase["id"] not in parts]
    curated = {node_name(node) for phase in [*kept, *parts.values()]
               for node in phase["nodes"] if not is_auto(node)}
    by_id = {phase["id"]: phase for phase in current}
    merged = list(kept)
    for phase_id, phase in parts.items():
        auto = [node for node in by_id.get(phase_id, {}).get("nodes", []) if is_auto(node)]
        merged.append({**phase, "nodes": [*phase["nodes"], *auto]})

    position = {phase["id"]: index for index, phase in enumerate(merged)}

    def order(phase: dict) -> tuple[int, int]:
        number = numbers.get(phase.get("chapter"))
        if number is None:
            number = part_numbers.get(phase["id"])
        return (number if number is not None else 1000, position[phase["id"]])

    merged.sort(key=order)

    # An automatic entry is dropped when some phase lists the name itself or an earlier phase
    # already has it.
    seen: dict[str, str] = {}
    for phase in merged:
        nodes = []
        for node in phase["nodes"]:
            name = node_name(node)
            if is_auto(node) and (name in curated or name in seen):
                continue
            if name in seen:
                warn(f"{name} is listed in phase {seen[name]} and again in phase {phase['id']}")
            seen.setdefault(name, phase["id"])
            nodes.append(node)
        phase["nodes"] = nodes

    out = {key: value for key, value in spec.items() if key != "phases"}
    out["phases"] = merged
    target.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n")
    nodes = sum(len(phase["nodes"]) for phase in merged)
    print(f"merge_parts: {len(merged)} phases ({len(parts)} from {len(files)} part files), {nodes} nodes")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--content", type=Path, default=ROOT / "content")
    args = parser.parse_args()
    if not (args.content / "_parts").is_dir():
        print(f"merge_parts: no {args.content / '_parts'}, nothing to merge")
        return
    merge_references(args.content)
    merge_phases(args.content)


if __name__ == "__main__":
    main()
