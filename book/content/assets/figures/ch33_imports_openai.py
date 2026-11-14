"""The import graph of the formalization, computed from the `import` lines of $BOOK_REPO.

Left: the OpenAI libraries (Core, NavierStokes, Euler), with ComparatorChallenges and their
directly imported dependencies (Mathlib, and LeanPDE with SymLean and FloatLib in one box), with
the number of files in each library and the number of project import lines crossing between each
pair. Dependency-internal imports are not counted. Right: for each library, the number of modules at each
depth of the module import graph, where a module's depth is one more than the largest depth among
the project modules it imports (a module importing no project module has depth 0). The solution
modules NavierStokes.Comparator.Solution and Euler.Comparator.Solution are marked. The modules
NavierStokes/Nonuniqueness.lean and NavierStokes/Nonuniqueness/ belong to the library
NavierStokesNonuniqueness, not to NavierStokes, and are left out. So are Euler/Original/ and
NavierStokes/Original/, the libraries EulerOriginal and NavierStokesOriginal, which keep the
original proofs of the steps that the default proofs replaced.
Output: content/assets/ch33-imports-openai.png.
"""
from __future__ import annotations

import collections
import os
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from lean_header import header_imports  # noqa: E402

REPO = Path(os.environ.get("BOOK_REPO", Path(__file__).resolve().parents[4]))
LIBRARIES = ["Core", "NavierStokes", "Euler", "ComparatorChallenges"]
# The modules of the library NavierStokesNonuniqueness, which sit under NavierStokes/.
OTHER_LIBRARY = {("NavierStokes", "Nonuniqueness"), ("NavierStokes", "Nonuniqueness.lean")}


def load():
    modules = {}
    for library in LIBRARIES:
        for path in sorted((REPO / library).rglob("*.lean")):
            if path.relative_to(REPO).parts[:2] in OTHER_LIBRARY or fs.is_original(path.resolve()):
                continue
            name = ".".join(path.relative_to(REPO).with_suffix("").parts)
            modules[name] = header_imports(path)
    return modules


def depths(modules):
    memo: dict[str, int] = {}

    def depth(name: str) -> int:
        stack = [(name, iter(modules[name]))]
        while stack:
            current, children = stack[-1]
            for child in children:
                if child in modules and child not in memo:
                    stack.append((child, iter(modules[child])))
                    break
            else:
                stack.pop()
                memo[current] = 1 + max((memo[c] for c in modules[current] if c in modules),
                                        default=-1)
        return memo[name]

    for name in modules:
        depth(name)
    return memo


def main() -> None:
    modules = load()
    def top(name):
        prefix = name.split(".")[0]
        return "LeanPDE" if prefix in ("PDE", "CAS", "FloatLib") else prefix
    files = collections.Counter(top(m) for m in modules)
    cross = collections.Counter()
    for module, imports in modules.items():
        for imported in imports:
            source, target = top(module), top(imported)
            if source != target and target in {"Core", "NavierStokes", "Euler", "Mathlib",
                                               "LeanPDE"}:
                cross[(source, target)] += 1
    depth = depths(modules)

    fs.setup()
    fig = fs.plt.figure(figsize=(fs.WIDTH, 4.8))
    ax = fig.add_axes([0.0, 0.0, 0.47, 1.0])
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 9)
    ax.axis("off")
    positions = {
        "NavierStokes": (0.3, 7.0, 4.0, 1.3), "Euler": (5.7, 7.0, 4.0, 1.3),
        "Core": (3.4, 5.1, 3.2, 1.1), "LeanPDE": (3.4, 2.9, 3.2, 1.1),
        "Mathlib": (0.3, 0.6, 9.4, 1.3),
    }
    colours = {"NavierStokes": fs.VERMILION, "Euler": fs.BLUE, "Core": fs.GREEN,
               "Mathlib": fs.MUTED, "LeanPDE": fs.PURPLE}
    for name, (x, y, w, h) in positions.items():
        label = f"{name}\n{files[name]} files" if name in files else name
        if name == "LeanPDE":
            label = "LeanPDE, SymLean\nand FloatLib"
        if name == "Mathlib":
            label = (f"Mathlib\nalso the only import of the {files['ComparatorChallenges']} "
                     "challenge files")
        fs.box(ax, x, y, w, h, label, edgecolor=colours[name], fontsize=10.5)
    edges = [
        ("NavierStokes", "Core", (3.5, 7.0), (4.1, 6.2), (3.5, 6.5)),
        ("Euler", "Core", (6.5, 7.0), (5.9, 6.2), (6.5, 6.5)),
        ("NavierStokes", "LeanPDE", (2.4, 7.0), (3.4, 3.7), (2.8, 5.1)),
        ("Euler", "LeanPDE", (7.6, 7.0), (6.6, 3.7), (7.2, 5.1)),
        ("NavierStokes", "Mathlib", (1.2, 7.0), (1.2, 1.9), (1.2, 4.6)),
        ("Euler", "Mathlib", (9.2, 7.0), (9.2, 1.9), (9.2, 4.6)),
        ("Core", "Mathlib", (3.4, 5.3), (2.4, 1.9), (2.7, 2.6)),
        ("Core", "LeanPDE", (5.0, 5.1), (5.0, 4.0), (5.3, 4.55)),
        ("Euler", "NavierStokes", (5.7, 7.85), (4.3, 7.85), (5.0, 8.25)),
        ("NavierStokes", "Euler", (4.3, 7.45), (5.7, 7.45), (5.0, 7.0)),
    ]
    for source, target, start, end, (lx, ly) in edges:
        count = cross[(source, target)]
        if not count:
            continue
        fs.arrow(ax, start, end, color=fs.MUTED)
        ax.text(lx, ly, str(count), fontsize=10.5, color=fs.INK, ha="center", va="center",
                bbox=dict(facecolor="white", edgecolor="none", pad=0.6))
    ax.text(5.0, 0.15, "Numbers count direct project imports", fontsize=10,
            color=fs.MUTED, ha="center", va="center")

    right = fig.add_axes([0.58, 0.13, 0.41, 0.8])
    right.grid(True)
    for library, colour in (("NavierStokes", fs.VERMILION), ("Euler", fs.BLUE),
                            ("Core", fs.GREEN)):
        values = [d for m, d in depth.items() if top(m) == library]
        counts = np.bincount(values)
        right.plot(np.arange(len(counts)), counts, color=colour, label=library, lw=1.4)
    peak = max(np.bincount([d for m, d in depth.items() if top(m) == library]).max()
               for library in ("NavierStokes", "Euler", "Core"))
    y_top = max(50, float(peak) * 1.1)
    for solution, colour in (("NavierStokes.Comparator.Solution", fs.VERMILION),
                             ("Euler.Comparator.Solution", fs.BLUE)):
        if solution in depth:
            right.axvline(depth[solution], color=colour, lw=0.9, ls=(0, (3, 2)))
            right.text(depth[solution] - 1.2, y_top - 1, solution.split(".")[0] + " solution",
                       color=colour, fontsize=10, ha="right", va="top", rotation=90)
    right.set_ylim(0, y_top)
    right.set_xlabel("import depth", fontsize=11)
    right.set_ylabel("modules at that depth", fontsize=11)
    right.tick_params(labelsize=10)
    right.legend(loc="lower center", bbox_to_anchor=(0.5, 1.0), ncol=3, fontsize=10.5)
    fs.save(fig, "ch33-imports-openai.png")
    split = collections.Counter((top(m), i.split(".")[0]) for m, imports in modules.items()
                                for i in imports if i.split(".")[0] in ("PDE", "CAS"))
    print({k: v for k, v in files.items()}, dict(cross), dict(split),
          {s: depth.get(s) for s in ("NavierStokes.Comparator.Solution",
                                     "Euler.Comparator.Solution")})


if __name__ == "__main__":
    main()
