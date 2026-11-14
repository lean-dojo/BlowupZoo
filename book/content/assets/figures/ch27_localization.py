"""The cutoffs of Proposition 10.1 as they are fixed in Lean (NS paper, (10.4)).

Panel (a) draws NavierStokes.SpatialLocalization.spatialCutoff, the product
chi(16 r^2) chi(4 z) of the cutoff NavierStokes.SmoothCutoffs.cutoff (a Mathlib ContDiffBump with
inner radius 1/2 and outer radius 1), in the (r, z) half plane, with the plateau
{r^2 < 1/32, |z| < 1/8} where it equals one (spatialCutoff_eq_one) and the support cylinder
{r^2 <= 1/16, |z| <= 1/4} (supportCylinder).

Panel (b) draws NavierStokes.SmoothCutoffs.timeSwitch t = 1 - chi(4t/3), which vanishes for
|t| <= 3/8 and equals one for t >= 3/4 (timeSwitch_zero_of_abs_le and the lemma for late times).
The bump profile is Mathlib's: smoothTransition((1 - |x|)/(1 - 1/2)) with
smoothTransition s = g(s)/(g(s) + g(1 - s)), g(s) = exp(-1/s) for s > 0.
"""
import numpy as np
import figstyle as fs

fs.setup()


def glue(s):
    s = np.asarray(s, dtype=float)
    out = np.zeros_like(s)
    m = s > 0
    out[m] = np.exp(-1 / s[m])
    return out


def chi(x):
    s = (1 - np.abs(x)) / 0.5
    return glue(s) / (glue(s) + glue(1 - s))


fig, (ax, ax2) = fs.figure(3.8, ncols=2, gridspec_kw={"width_ratios": [1.25, 1.3], "wspace": 0.28})
r = np.linspace(0, 0.5, 780)
z = np.linspace(-0.32, 0.32, 700)
R, Z = np.meshgrid(r, z)
C = chi(16 * R ** 2) * chi(4 * Z)
im = ax.imshow(C, origin="lower", extent=[r[0], r[-1], z[0], z[-1]], cmap="Blues", vmin=0,
               vmax=1.15, aspect="equal")
ax.grid(False)
ax.plot([0, 0.25, 0.25, 0], [-0.25, -0.25, 0.25, 0.25], color=fs.INK, lw=1.2)
rp = np.sqrt(1 / 32)
ax.plot([0, rp, rp, 0], [-0.125, -0.125, 0.125, 0.125], color=fs.ORANGE, lw=1.6, ls="--")
ax.text(0.265, 0.24, "support\ncylinder\n$r^2\\leq 1/16$\n$|z|\\leq 1/4$", fontsize=9,
        va="top", ha="left")
ax.text(0.01, 0.0, "plateau:\ncutoff = 1\n$r^2<1/32$\n$|z|<1/8$", fontsize=9, va="center",
        color="white")
ax.text(0.265, -0.2, "cutoff = 0\noutside", fontsize=9, ha="left")
ax.set_xlabel("$r$")
ax.set_ylabel("$z$")
ax.set_title(r"(a) spatialCutoff $=\chi(16r^2)\,\chi(4z)$", fontsize=10)

t = np.linspace(-0.1, 1.1, 800)
ax2.plot(t, 1 - chi(4 * t / 3), color=fs.BLUE)
ax2.axvspan(-0.1, 3 / 8, color=fs.MUTED, alpha=0.12, lw=0)
ax2.axvspan(3 / 4, 1.0, color=fs.GREEN, alpha=0.15, lw=0)
ax2.axvline(1.0, color=fs.VERMILION, lw=1.2)
ax2.text(0.13, 0.55, "fields vanish\n$t\\leq 3/8$", ha="center", fontsize=9)
ax2.text(0.875, 0.55, "local fields\nunchanged\n$t\\geq 3/4$", ha="center", fontsize=9)
ax2.text(0.99, 0.1, "$t=1$", color=fs.VERMILION, fontsize=9, ha="right")
ax2.set_xlabel("$t$")
ax2.set_ylabel("timeSwitch$(t)$")
ax2.set_xlim(-0.1, 1.1)
ax2.set_title(r"(b) timeSwitch $=1-\chi(4t/3)$", fontsize=10)
fs.save(fig, "ch27-localization.png")
print("saved")
