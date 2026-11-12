"""Exponent ledger of the correction cycles (NS paper, Definition 9.4, Proposition 9.6).

Panel (a) draws the residual orders of (9.8), B_j = 1/2 + sigma_j and C_j* = 1 + sigma_j with
sigma_j = 1/5 + j/10 (Lean: NavierStokes.ExponentLedger.stageParameter, waveExponent,
meanExponent), together with the fixed floors of the cumulative bounds (9.9): 0.68 for the
wave increments beyond the primary tangential part, 0.9 for tangential means and mean pressure,
1.9 for the radial mean.

Panel (b) draws, at stage j = 0 (B = 0.7, C* = 1.2), every gain in the closing inequalities at
the end of the proof of Proposition 9.6: the new error exponent minus the old order, with
kappa_s = 1/100000 (Lean: NavierStokes.ChartScales.kappa). Each gain must exceed 1/10.
"""
import numpy as np
import figstyle as fs

fs.setup()
k = 1e-5
J = np.arange(0, 11)
sigma = 0.2 + J / 10
B = 0.5 + sigma
C = 1 + sigma

fig, (ax1, ax2) = fs.figure(8.6, nrows=2, gridspec_kw={"hspace": 0.38, "height_ratios": [1, 1.05]})
ax1.step(J, B, where="post", color=fs.BLUE, label=r"wave order $B_j=1/2+\sigma_j$")
ax1.step(J, C, where="post", color=fs.ORANGE, label=r"mean order $C_j^*=1+\sigma_j$")
ax1.plot(J, B, "o", color=fs.BLUE)
ax1.plot(J, C, "s", color=fs.ORANGE)
# Floor labels sit to the right of the last stage, on a white plate, clear of lines and markers.
for y, lab in [(0.68, r"floor $w-w_0^{\mathrm{tan}}\in W_{0.68}$"),
               (0.9, r"floor $v,\gamma,p_m\in M_{0.9}$"),
               (1.9, r"floor $\beta\in M_{1.9}$")]:
    ax1.axhline(y, color=fs.MUTED, lw=0.9, ls="--")
    ax1.text(10.55, y, lab, ha="left", va="center", fontsize=10, color=fs.INK, clip_on=False)
ax1.set_xlabel("stage $j$ (correction cycles completed)")
ax1.set_ylabel("exponent in powers of $\\varepsilon = Q^h$")
ax1.set_xlim(-0.3, 10.4)
ax1.set_xticks(range(0, 11))
ax1.set_ylim(0.5, 2.45)
ax1.legend(loc="upper left", bbox_to_anchor=(0.0, 1.0), fontsize=10)
ax1.set_title("(a) residual orders (9.8) and correction floors (9.9)", fontsize=11, loc="left")

for a_ in (ax1, ax2):
    a_.tick_params(labelsize=10)

b, Cs = 0.7, 1.2
H = Cs - 2 * k
rows = [
    ("step 1: linear remainder", 0.5 - 3 * k, fs.BLUE),
    ("step 1: cross with old waves", 0.5 - k, fs.BLUE),
    ("step 1: self interaction", b - k, fs.BLUE),
    ("step 1: cross with means", 0.4, fs.BLUE),
    ("step 2: signed increments", 0.4 - k, fs.GREEN),
    ("step 3: wave change, $H-B$", H - b, fs.ORANGE),
    ("steps 2 and 3: averaged means", 0.17, fs.ORANGE),
    ("step 3: slow leftovers", 1 - 4 * k, fs.ORANGE),
    ("step 4: defects", 0.9 - 4 * k, fs.VERMILION),
]
y = np.arange(len(rows))[::-1]
for yi, (lab, g, c) in zip(y, rows):
    ax2.barh(yi, g, color=c, alpha=0.85, height=0.62)
    ax2.text(g + 0.01, yi, f"{g:.5f}".rstrip("0").rstrip("."), va="center", fontsize=10)
ax2.set_yticks(y)
ax2.set_yticklabels([r[0] for r in rows], fontsize=10)
ax2.axvline(0.1, color=fs.INK, lw=1.2)
ax2.text(0.11, len(rows) - 0.35, "required gain 1/10", fontsize=10, va="center")
ax2.set_xlim(0, 1.18)
ax2.set_ylim(-0.6, len(rows) + 0.05)
ax2.set_xlabel("gain over the old order, at $j=0$: $B=0.7$, $C^*=1.2$, $\\kappa_s=10^{-5}$")
ax2.set_title("(b) closing inequalities of Proposition 9.6", fontsize=11, loc="left")
ax2.grid(axis="y", visible=False)
fs.save(fig, "ch26-exponent-ledger.png")
print("saved")
