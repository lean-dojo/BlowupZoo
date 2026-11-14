"""Which layers each layer's field reads, on a time axis of stages (chapter 08, figure ch08-history).

A schematic, not to scale (the real stage lengths shrink superexponentially; see ch09-staircase).
It draws the frame k = 3 of `BoussinesqBlowup.Evolution.Tower` at a time t inside stage 3. The facts it
shows are read from the source:

* `Tower.TowerData.tIn`: layer m enters at tIn m = t (m - 1), so layer 1 enters at t 0 = 0 and the
  child layer 4 of the frame k = 3 enters at t 3. Stage k is the interval [t k, t (k + 1)]
  (`Tower.TowerData.I`), and `StateRed` asks Omega k (t k) = 0: layer k is parked when its stage ends.
* `Evolution.Tower.bg0` and `Evolution.Tower.fieldOf_succ`: the background of layer n + 1 is the sum of layers 0 to n,
  and `Evolution.Tower.Ufull` adds the steering velocity; so layer n reads the stirrer and layers 0 to n - 1
  and nothing above it. Layer 0 (`Evolution.Tower.baseLF`) is a function of psi and Omega_0 at the same time.
* `Evolution.Tower.kinOf` builds each layer's two time propagators Y(s) Y(t)^(-1) from the state, and the
  layer's Duhamel pieces integrate over [tIn m, t]: the field at time t depends on the whole
  history since the layer entered, which is why the tower equation is a Volterra equation.
* `Evolution.Tower.historyOf` holds a layer's entry at its value at tIn before it enters
  (the time argument is max s (tIn m)).
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

T = [0.0, 4.6, 7.2, 8.75]          # t 0 .. t 3, schematic
T4 = 9.75                          # t 4, the end of stage 3
NOW = 9.3
MAN = [None, 3.2, 6.1, 8.05]       # manStart 1 .. 3, schematic, inside (t (m - 1), t m)

fs.setup()
fig = fs.plt.figure(figsize=(fs.WIDTH, 4.3))
ax = fs.diagram_axes(fig, (-2.6, 11.4), (-1.55, 5.6))

rows = {0: 4.4, 1: 3.4, 2: 2.4, 3: 1.4, 4: 0.4}
labels = {0: "layer 0, the base", 1: "layer 1", 2: "layer 2", 3: "layer 3, parent", 4: "layer 4, child"}
colour = {0: fs.MUTED, 1: fs.BLUE, 2: fs.BLUE, 3: fs.GREEN, 4: fs.ORANGE}

from matplotlib.patches import Rectangle  # noqa: E402

for k in range(4):
    right = T[k + 1] if k < 3 else T4
    ax.add_patch(Rectangle((T[k], -0.05), right - T[k], 5.05, facecolor=fs.PAPER_2 if k % 2 == 0 else "#eef4f9",
                           edgecolor="none", zorder=0))
    ax.text((T[k] + right) / 2, 5.25, f"stage {k}", ha="center", fontsize=9.5, color=fs.MUTED)

for n, y in rows.items():
    ax.text(-0.25, y, labels[n], ha="right", va="center", fontsize=9.5)
    if n == 0:
        ax.text(-0.25, y - 0.32, r"a function of $\psi$ and $\Omega_0$", ha="right", va="center", fontsize=8.5,
                color=fs.MUTED)
    enter = 0.0 if n == 0 else T[n - 1]
    if enter > 0:
        ax.plot([0, enter], [y, y], color=colour[n], lw=1.0, ls=":")
    ax.plot([enter, NOW], [y, y], color=colour[n], lw=1.2 if n == 0 else 3.0, solid_capstyle="butt")
    if n >= 1:
        ax.plot([enter], [y], marker="|", ms=12, color=colour[n], mew=2)
    if 1 <= n <= 3:
        ax.plot([T[n]], [y], "o", color=colour[n], ms=6, mfc="white", mew=1.6)
    if 1 <= n <= 3 and MAN[n] is not None:
        ax.plot([MAN[n]], [y], marker="v", color=fs.INK, ms=5)

ax.plot([NOW, NOW], [-0.05, 5.0], color=fs.VERMILION, lw=1.2, ls="--")
ax.text(NOW - 0.08, -0.3, "now, t", ha="right", fontsize=9.5, color=fs.VERMILION)
for n in range(4):
    fs.arrow(ax, (NOW + 0.08, rows[n]), (NOW + 0.55, rows[4] + 0.15), color=colour[n], linewidth=0.9,
             connection="arc3,rad=-0.25")
ax.text(NOW + 0.7, rows[4] + 0.1, "the child's field\nreads the stirrer\nand layers 0 to 3", fontsize=9,
        va="center", ha="left")

for i, tk in enumerate(T):
    ax.text(tk, -0.75, f"$t_{i}$", ha="center", fontsize=10)
ax.text(T4, -0.75, "$t_4$", ha="center", fontsize=10)

leg_y = -1.35
items = [("|", "enters at $t_{m-1}$"), ("o", "parks at $t_m$"), ("v", "manoeuvre starts"),
         (":", "held at its entry value"), ("-", "history the Duhamel pieces integrate over")]
x = -2.4
for mk, text in items:
    if mk == ":":
        ax.plot([x, x + 0.4], [leg_y, leg_y], color=fs.BLUE, ls=":", lw=1.0)
    elif mk == "-":
        ax.plot([x, x + 0.4], [leg_y, leg_y], color=fs.BLUE, lw=3.0)
    elif mk == "o":
        ax.plot([x + 0.2], [leg_y], "o", color=fs.BLUE, mfc="white", mew=1.6, ms=6)
    elif mk == "|":
        ax.plot([x + 0.2], [leg_y], marker="|", color=fs.BLUE, ms=12, mew=2)
    else:
        ax.plot([x + 0.2], [leg_y], marker="v", color=fs.INK, ms=5)
    ax.text(x + 0.55, leg_y, text, va="center", fontsize=9)
    x += 0.75 + 0.118 * len(text.replace("$", "").replace("_", "").replace("{", "").replace("}", ""))

print(fs.save(fig, "ch08-history.png"))
