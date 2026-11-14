#!/usr/bin/env python3
"""Draw one static proof map per part of the book from data/nodes.json.

The reader draws the same graph interactively. This offline picture shows, for each part in
content/parts.json, the declarations its chapters link to, layered as the reader layers them: a
node sits one row above the highest node it depends on, so results stand above what they use.
Each dot is coloured by its chapter's phase, and the edges are the dependencies inside the part.
The part summary (nodes, edges, edges that leave the part) is printed, and the pictures go to
data/proof-maps/<part>.png.

Usage: python3 tooling/proof_maps.py [--nodes data/nodes.json]
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "content" / "assets" / "figures"))
import figstyle as fs  # noqa: E402

COLOURS = [fs.BLUE, fs.ORANGE, fs.GREEN, fs.VERMILION, fs.PURPLE, fs.SKY, "#6d5b20", "#5361a6",
           "#077f73", "#935b50", "#817b00", "#79509b", "#627b69", "#a24a21", "#3b749d", "#c03593"]


def levels(ids: list[str], deps: dict[str, list[str]]) -> dict[str, int]:
    level: dict[str, int] = {}
    visiting: set[str] = set()

    def visit(node: str) -> int:
        if node in level:
            return level[node]
        if node in visiting:
            return 0
        visiting.add(node)
        inner = [d for d in deps[node] if d in deps]
        value = 1 + max(map(visit, inner)) if inner else 0
        visiting.discard(node)
        level[node] = value
        return value

    for node in ids:
        visit(node)
    return level


def draw(part: dict, nodes: list[dict], phases: list[dict], out: Path) -> tuple[int, int, int]:
    ids = [node["id"] for node in nodes]
    inside = set(ids)
    deps = {node["id"]: [d for d in node["dependencies"] if d in inside] for node in nodes}
    leaving = sum(1 for node in nodes for d in node["dependencies"] if d not in inside)
    level = levels(ids, deps)
    rows: dict[int, list[str]] = {}
    for node in ids:
        rows.setdefault(level[node], []).append(node)
    x: dict[str, float] = {}
    for row in sorted(rows):
        members = rows[row]
        centre = {m: (sum(x[d] for d in deps[m] if d in x) / max(1, sum(1 for d in deps[m] if d in x))
                      if any(d in x for d in deps[m]) else 0.5) for m in members}
        members.sort(key=lambda m: (centre[m], m))
        for index, member in enumerate(members):
            x[member] = (index + 0.5) / len(members)
    phase_ids = [phase["id"] for phase in phases if any(node["phase"] == phase["id"] for node in nodes)]
    colour = {pid: COLOURS[i % len(COLOURS)] for i, pid in enumerate(phase_ids)}
    height = max(3.0, min(12.0, 0.18 * (max(rows) + 1) + 1.8))
    fs.setup()
    fig, ax = fs.figure(height)
    for node in ids:
        for d in deps[node]:
            ax.plot([x[node], x[d]], [level[node], level[d]], color=fs.LINE, linewidth=0.4, zorder=1)
    by_id = {node["id"]: node for node in nodes}
    for pid in phase_ids:
        members = [node for node in ids if by_id[node]["phase"] == pid]
        title = next(phase["title"] for phase in phases if phase["id"] == pid)
        ax.scatter([x[m] for m in members], [level[m] for m in members], s=9 if len(ids) > 80 else 30,
                   color=colour[pid], label=title, zorder=2, edgecolors="none")
    if len(ids) <= 60:
        for node in ids:
            ax.text(x[node], level[node] + 0.25, node.rsplit(".", 1)[-1], ha="center", va="bottom",
                    fontsize=6.5, color=fs.MUTED)
    ax.set_xticks([])
    ax.set_ylabel("level above what it uses")
    ax.grid(False)
    ax.spines["bottom"].set_visible(False)
    ax.set_title(f"{part['label']}: {len(ids)} declarations", fontsize=11)
    ax.legend(loc="upper left", bbox_to_anchor=(1.0, 1.0), fontsize=7, frameon=False)
    out.parent.mkdir(parents=True, exist_ok=True)
    fs.save(fig, out.name, out=out)
    edges = sum(len(v) for v in deps.values())
    return len(ids), edges, leaving


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--nodes", type=Path, default=ROOT / "data" / "nodes.json")
    args = parser.parse_args()
    data = json.loads(args.nodes.read_text())
    parts = json.loads((ROOT / "content" / "parts.json").read_text())["parts"]
    part_of = {phase["id"]: phase.get("part") for phase in data["phases"]}
    for part in parts:
        nodes = [node for node in data["nodes"] if part_of.get(node["phase"]) == part["id"]]
        if not nodes:
            print(f"proof_maps: {part['id']}: no declarations")
            continue
        out = ROOT / "data" / "proof-maps" / f"{part['id']}.png"
        count, edges, leaving = draw(part, nodes, data["phases"], out)
        print(f"proof_maps: {part['id']}: {count} declarations, {edges} edges inside, "
              f"{leaving} to other parts, {out.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
