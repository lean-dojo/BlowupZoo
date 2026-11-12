"""Figure 17.1: the explicit datum of the third theorem and the core on which it is affine.

The datum is AffineCore.External.thetaIn: theta_in(x) = -(A0/N0) sin(N0 x_1) chi0(x) with N0 =
datumN0 A0 = ceil(sqrt(A0)/2), and the velocity is zero (uIn). The figure takes the witness of
AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited (designW): A0 = 1, so N0 = 1, and chi0W(x) =
smoothTransition(9 - |x|^2), which is 1 for |x| <= 2 sqrt 2 and 0 for |x| >= 3. IsRadialCutoff asks
chi0 = 1 on |x| < 2. The core radii are those of the nesting lemma
(AffineCore.TwoScale.NestingTubeBallStatement and NestingRadiusStatement, AffineCore/Design/Statement/TwoScale.lean):
the first tube is the closed ball of radius ell_1 = s0 / (Cell N0) (Schedule.ell,
NestingTubeBallStatement), which is 1/8 for s0 = 1/2, Cell = 4, N0 = 1, and every core lies in the
closed ball of radius 1/4 (NestingRadiusStatement: K_m ell_m <= 1/4). Once the force has swapped sin
for the profile F (Fields.baseTheta, with eta(t) = 1 for t >= 1), the base temperature is -(A0/N0)
F(N0 <ehat0(t), x>) chi0(x) (baseTheta0), where ehat0(t) = unitAt(-psi(t)) is e_1 turned by the
stirring angle (SkeletonReadout.ehat, e_1 while psi = 0), and F(s) = s for |s| <= s0
(DesignParams.Admissible.F_linear), so it is exactly -A0 <ehat0(t), x> on the core. The right panels
compare sin with the witness profile FW(s) = arctan(sin s / cos s) smoothTransition(4 cos s - 2),
which equals s for |s| <= arccos(3/4), and plot the distance of the datum from its linear part along
the vertical axis. Coordinates are numbered x = (x_0, x_1) as in the Lean source, x_1 vertical.

Data sources: AffineCore/Statement/External.lean (thetaIn, datumN0, IsRadialCutoff),
AffineCore/Design/Statement/Schedule.lean (DesignParams, ell), AffineCore/Design/Statement/TwoScale.lean (NestingTubeBallStatement,
NestingRadiusStatement), AffineCore/Cascade/Statement/LayerFields.lean (baseTheta0, baseTheta),
AffineCore/Design/Proofs/DesignParams/AdmissibleInhabited.lean (designW, chi0W, FW).
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import Circle  # noqa: E402


def glue(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    pos = x > 0
    out[pos] = np.exp(-1.0 / x[pos])
    return out


def smooth_transition(x):
    a = glue(x)
    b = glue(1.0 - np.asarray(x, dtype=float))
    return a / (a + b)


A0 = 1.0
N0 = int(np.ceil(np.sqrt(A0) / 2))
S0 = 0.5
CELL = 4.0
ELL1 = S0 / (CELL * N0)


def chi0(x1, x2):
    return smooth_transition(9 - (x1 ** 2 + x2 ** 2))


def theta_in(x1, x2):
    return -(A0 / N0) * np.sin(N0 * x2) * chi0(x1, x2)


def FW(s):
    s = np.asarray(s, dtype=float)
    with np.errstate(divide="ignore", invalid="ignore"):
        q = np.where(np.cos(s) == 0, 0.0, np.sin(s) / np.cos(s))
    return np.arctan(q) * smooth_transition(4 * np.cos(s) - 2)


def main():
    fig = plt.figure(figsize=(fs.WIDTH, 4.6))
    gs = fig.add_gridspec(2, 2, width_ratios=[1.15, 1], hspace=0.55, wspace=0.38)
    ax = fig.add_subplot(gs[:, 0])
    axF = fig.add_subplot(gs[0, 1])
    axE = fig.add_subplot(gs[1, 1])

    g = np.linspace(-3.3, 3.3, 661)
    X1, X2 = np.meshgrid(g, g)
    T = theta_in(X1, X2)
    im = ax.imshow(T, extent=(g[0], g[-1], g[0], g[-1]), origin="lower", cmap="RdBu_r",
                   vmin=-1, vmax=1, interpolation="bilinear")
    ax.grid(False)
    for r, col, ls, lab in [(ELL1, fs.BLACK, "-", "first tube, radius 1/8"),
                            (0.25, fs.BLACK, "--", "all cores, radius 1/4"),
                            (2.0, fs.GREEN, "-", "chi0 = 1 required, radius 2"),
                            (3.0, fs.MUTED, ":", "support of chi0W, radius 3")]:
        ax.add_patch(Circle((0, 0), r, fill=False, color=col, ls=ls, lw=1.2, label=lab))
    ax.set_xlabel("$x_0$")
    ax.set_ylabel("$x_1$ (vertical)")
    ax.set_aspect("equal")
    ax.set_xlim(g[0], g[-1])
    ax.set_ylim(g[0], g[-1])
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, -0.42), ncol=2, fontsize=8)
    fig.colorbar(im, ax=ax, fraction=0.046, pad=0.03)
    ins = ax.inset_axes([0.02, 0.66, 0.32, 0.32])
    z = np.linspace(-0.3, 0.3, 241)
    Z1, Z2 = np.meshgrid(z, z)
    ins.imshow(theta_in(Z1, Z2), extent=(z[0], z[-1], z[0], z[-1]), origin="lower",
               cmap="RdBu_r", vmin=-0.3, vmax=0.3)
    ins.contour(Z1, Z2, theta_in(Z1, Z2), levels=np.linspace(-0.25, 0.25, 11), colors=fs.INK,
                linewidths=0.4)
    for r, ls in [(ELL1, "-"), (0.25, "--")]:
        ins.add_patch(Circle((0, 0), r, fill=False, color=fs.BLACK, ls=ls, lw=1.0))
    ins.set_xticks([])
    ins.set_yticks([])
    ins.grid(False)
    ins.set_title("zoom to |x| < 0.3", fontsize=7.5, pad=2)
    ax.set_title(r"$\theta_{in} = -(A_0/N_0)\,\sin(N_0 x_1)\,\chi_0$ at $A_0 = N_0 = 1$", fontsize=10.5)

    s = np.linspace(-np.pi, np.pi, 2001)
    axF.axvspan(-S0, S0, color=fs.YELLOW, alpha=0.3, lw=0)
    axF.plot(s, np.sin(s), color=fs.MUTED, label="sin s")
    axF.plot(s, FW(s), color=fs.BLUE, label="F(s), witness FW")
    axF.plot(s, s, color=fs.INK, lw=0.7, ls="--", label="s")
    axF.set_ylim(-1.2, 1.2)
    axF.set_xlim(-np.pi, np.pi)
    axF.set_xlabel("s")
    axF.legend(loc="upper left", fontsize=7.5)
    axF.text(0, -1.05, "|s| <= s0 = 1/2", ha="center", fontsize=8)
    axF.set_title("profile after the swap: F(s) = s near 0", fontsize=10)

    x2 = np.linspace(1e-3, 2.0, 800)
    err_sin = np.abs(np.sin(N0 * x2) / N0 - x2) * A0
    axE.semilogy(x2, err_sin, color=fs.MUTED, label=r"$|\theta_{in} + A_0 x_1|$")
    axE.axvline(0.25, color=fs.BLACK, ls="--", lw=1)
    axE.axvline(ELL1, color=fs.BLACK, lw=1)
    axE.set_xlabel("$x_1$ on the vertical axis")
    axE.set_ylim(1e-9, 2)
    axE.text(0.3, 1e-7, "base after the swap:\nerror exactly 0 for |x| <= 1/4", fontsize=8,
             color=fs.BLUE)
    axE.legend(loc="lower right", fontsize=8)
    axE.set_title("distance of the datum from its linear part", fontsize=10)

    fs.save(fig, "ch17-affine-core.png")
    print(f"N0={N0} ell1={ELL1} err at 1/4 = {abs(np.sin(0.25)-0.25):.3e}")


if __name__ == "__main__":
    main()
