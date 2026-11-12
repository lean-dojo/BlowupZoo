"""Disjoint auxiliary rectangles on the torus (NS paper, Lemma 6.1 and Lemma 6.2).

Uses the explicit centres of the Lean proof, NavierStokes.SlotGeometry.center m D i =
((i + 1) / ((m + 1) 6^D), 0), here with m = 3 colours and covering gap D = 1, the matrix
J_g = [[3, 1], [1, 5]] (NavierStokes.SlotGeometry.cover) and the eigenvectors
v_r = (1, 1 - sqrt 2), v_t = (sqrt 2 - 1, 1). The rectangle radius r is the largest value (up to a
factor 0.9 search) for which the separation (6.15) holds, found here by testing sample points:
no point of J_g^n R_i lies in R_j modulo Z^2 for n in {0, 1}, unless n = 0 and i = j.

Panel (a): the full band torus, with the centres c_i, their images J_g c_i one covering level up,
and the 14 preimages of the first rectangle's centre under J_g (the 14 = det J_g lifts of
Lemma 6.2). Panel (b): a zoom showing the actual rectangles R_i (sides along v_r, v_t) and the
stretched images J_g R_i, which miss every R_j.
"""
import numpy as np
from matplotlib.patches import Polygon
import figstyle as fs

fs.setup()
s2 = np.sqrt(2)
vr = np.array([1.0, 1 - s2])
vt = np.array([s2 - 1, 1.0])
J = np.array([[3, 1], [1, 5]])
m, D = 3, 1
den = (m + 1) * 6 ** D
cs = [np.array([(i + 1) / den, 0.0]) for i in range(m)]
B = np.linalg.inv(np.c_[vr, vt])


def separated(r):
    g = np.linspace(-r, r, 11)
    for n in range(D + 1):
        Jn = np.linalg.matrix_power(J, n)
        for i in range(m):
            X = np.array([cs[i] + a * vr + b * vt for a in g for b in g]) @ Jn.T
            for j in range(m):
                if n == 0 and i == j:
                    continue
                d = X - cs[j]
                d = d - np.round(d)
                co = d @ B.T
                if np.any((abs(co[:, 0]) <= r) & (abs(co[:, 1]) <= r)):
                    return False
    return True


r = 0.05
while not separated(r):
    r *= 0.97
print(f"rectangle half side r = {r:.5f} (sides along v_r, v_t)")


def para(c, a, b):
    return np.array([c + sa * a + sb * b for sa, sb in [(-1, -1), (1, -1), (1, 1), (-1, 1)]])


cols = [fs.BLUE, fs.ORANGE, fs.GREEN]
fig, (ax1, ax2) = fs.figure(4.6, ncols=2, gridspec_kw={"width_ratios": [1, 1.45]})
for ax in (ax1, ax2):
    ax.set_aspect("equal")
ax1.plot([0, 1, 1, 0, 0], [0, 0, 1, 1, 0], color=fs.INK, lw=0.8)
for i, c in enumerate(cs):
    ax1.plot(*c, "o", color=cols[i], ms=6, label=rf"$c_{i+1}$")
    Jc = (J @ c) % 1
    ax1.plot(*Jc, "s", color=cols[i], ms=6, mfc="white", mew=1.6)
pre = [(np.linalg.solve(J, cs[0] + np.array([k, 0.0]))) % 1 for k in range(14)]
pre = np.array(pre)
ax1.plot(pre[:, 0], pre[:, 1], "^", color=fs.VERMILION, ms=5.5)
for p in pre:
    ax1.plot([p[0]], [p[1]], "^", color=fs.VERMILION, ms=5.5)
o = np.array([0.30, 0.45])
ax1.annotate("", xy=o + 0.16 * vr / np.linalg.norm(vr), xytext=o,
             arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.2))
ax1.annotate("", xy=o + 0.16 * vt / np.linalg.norm(vt), xytext=o,
             arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.2))
ax1.text(*(o + 0.17 * vr / np.linalg.norm(vr) + [0.0, -0.06]), r"$v_r$", fontsize=10)
ax1.text(*(o + 0.17 * vt / np.linalg.norm(vt) + [0.02, -0.01]), r"$v_t$", fontsize=10)
ax1.add_patch(Polygon([[0, -0.02], [0.42, -0.02], [0.42, 0.15], [0, 0.15]], closed=True,
                      fill=False, ec=fs.MUTED, lw=0.8))
ax1.plot([], [], "o", color=fs.MUTED, label="centres $c_i$")
ax1.plot([], [], "s", color=fs.MUTED, mfc="white", label=r"images $J_g c_i$")
ax1.plot([], [], "^", color=fs.VERMILION, label=r"14 preimages of $c_1$")
h, l = ax1.get_legend_handles_labels()
ax1.legend(h[3:], l[3:], loc="upper center", fontsize=8.5, bbox_to_anchor=(0.5, -0.16), ncol=2)
ax1.set_xlim(-0.03, 1.03)
ax1.set_ylim(-0.03, 1.03)
ax1.set_xlabel(r"$Y_1$")
ax1.set_ylabel(r"$Y_2$")
ax1.set_title(r"(a) band torus $\mathbb{T}^2$, $m=3$ colours, gap $D=1$", fontsize=10)
ax1.grid(False)

for i, c in enumerate(cs):
    P = para(c, r * vr, r * vt)
    ax2.add_patch(Polygon(P, closed=True, fc=cols[i], ec=fs.INK, lw=0.7, alpha=0.9))
    Jc = (J @ c) % 1
    PJ = para(Jc, r * 2.5858 * vr, r * 5.4142 * vt)
    ax2.add_patch(Polygon(PJ, closed=True, fc="white", ec=cols[i], lw=1.4, hatch="////"))
    ax2.text(c[0], c[1] - 0.012, rf"$R_{i+1}$", ha="center", va="top", fontsize=9)
    ax2.text(Jc[0] - 0.035, Jc[1] + 0.02, rf"$J_g R_{i+1}$", ha="right", va="center", fontsize=9)
ax2.set_xlim(0, 0.42)
ax2.set_ylim(-0.045, 0.17)
ax2.set_xlabel(r"$Y_1$")
ax2.set_title(rf"(b) zoom: rectangles of half side $r={r:.4f}$", fontsize=10)
fs.save(fig, "ch23-auxiliary-rectangles.png")
