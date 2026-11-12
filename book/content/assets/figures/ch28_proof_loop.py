"""The proof of the unforced Euler theorem as a loop of stages with one exit, labelled by chapter.

Data: the five steps of chapter 28, in the order of the Euler paper's Sections 3 to 6, with the
declaration chapter 28 names for each: Euler.PacketProfileRecursion.profiles (the expansion of
Section 3), Euler.ParentPacketFrames.exists_geometryJoinedChoice (the exact packet solution of
Section 3.6), Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry (amplification and
transfer, Section 4), EulerPacketInduction.stages (the scales and the iteration, Section 5) and
EulerPacketInduction.initialDatum_finite_lifespan (the limiting datum, Section 6). Each name is
checked against the Euler sources before drawing. Chapter numbers follow the book plan.
"""

import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

DECLARED = ["profiles", "exists_geometryJoinedChoice", "exists_geometry", "stages",
            "initialDatum_finite_lifespan"]
SOURCES = "\n".join(path.read_text() for path in (fs.REPO / "Euler").rglob("*.lean"))
for name in DECLARED:
    if f" {name}" not in SOURCES:
        raise SystemExit(f"no Euler module mentions {name}")

LOOP = [
    ("mean and oscillatory\ncorrections of a packet", "PacketProfileRecursion.profiles", "chapter 29, Section 3"),
    ("an exact Euler solution\nwith the packet added", "exists_geometryJoinedChoice", "chapter 29, Section 3.6"),
    ("the parent shear amplifies\nthe packet, the frame moves", "PhysicalGeometryData.exists_geometry", "chapter 30, Section 4"),
    ("scales fixed in one order,\nthe child becomes the parent", "EulerPacketInduction.stages", "chapter 31, Section 5"),
]

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 5.6))
ax = fs.diagram_axes(fig, (0, 36), (0, 22.4))
ax.set_aspect("auto")
W, H = 9.6, 3.8
centre, radius_x, radius_y = (19.5, 11.6), 9.4, 6.4
points = []
for index, (text, name, where) in enumerate(LOOP):
    angle = math.pi / 2 - index * math.pi / 2
    x = centre[0] + radius_x * math.cos(angle) - W / 2
    y = centre[1] + radius_y * math.sin(angle) - H / 2
    points.append((x + W / 2, y + H / 2))
    fs.box(ax, x, y, W, H, "", facecolor="white", edgecolor=fs.GREEN, linewidth=1.6)
    ax.text(x + W / 2, y + H - 0.35, text, ha="center", va="top", fontsize=8.4, linespacing=1.25)
    ax.text(x + W / 2, y + 0.3, name, ha="center", va="bottom", fontsize=6.6, color=fs.MUTED,
            family="monospace")
    ax.text(x + W / 2, y + H + 0.2, where, ha="center", va="bottom", fontsize=7.8, color=fs.GREEN)
for index in range(len(points)):
    (x0, y0), (x1, y1) = points[index], points[(index + 1) % len(points)]
    fs.arrow(ax, (x0 + (x1 - x0) * 0.42, y0 + (y1 - y0) * 0.42), (x0 + (x1 - x0) * 0.58, y0 + (y1 - y0) * 0.58),
             linewidth=1.3, connection="arc3,rad=-0.25")
ax.text(centre[0], centre[1], "one stage\nper turn", ha="center", va="center", fontsize=9, color=fs.MUTED)
fs.box(ax, 0.6, 1.2, 9.4, 4.4, "", facecolor="white", edgecolor=fs.VERMILION, linewidth=1.6)
ax.text(5.3, 5.25, "the packet data converge\nto a smooth datum with\na finite lifespan", ha="center",
        va="top", fontsize=8.4, linespacing=1.25)
ax.text(5.3, 1.5, "initialDatum_finite_lifespan", ha="center", va="bottom", fontsize=6.6,
        color=fs.MUTED, family="monospace")
ax.text(5.3, 5.8, "chapter 32, Section 6", ha="center", va="bottom", fontsize=7.8, color=fs.VERMILION)
fs.arrow(ax, (points[3][0] - 1.5, points[3][1] - H / 2), (6.5, 6.6), linewidth=1.3)
ax.text(3.4, 8.6, "after infinitely\nmany stages", ha="center", va="center", fontsize=8.2, color=fs.MUTED)
fs.save(fig, "ch28-proof-loop.png")
