"""The two-point argument of the readout followed while the growing layer gains amplitude.

Data: the bounds that BoussinesqBlowup.SolutionConstruction.readout_grad combines during stage k,
in units of the parked amplitude A_k(tau) = BoussinesqBlowup.Tower.TowerData.Agrad k tau, with
r = Agrad (k + 1) tau divided by Agrad k tau the amplitude ratio of the growing layer.
* Parked gradient a at the origin: its length lies in [a_lo, a_hi] with
  a_lo = 1 - S - 1e-4 (S + 1) and a_hi = 1 + S + 1e-4 (S + 1), S = 1e-9 the older sum of
  BoussinesqBlowup.SolutionConstruction.readout_grad_aux_older_sum and 1e-4 the site error
  N^(-beta) of BoussinesqBlowup.SolutionConstruction.parked_site_grad and
  BoussinesqBlowup.SolutionConstruction.readout_errors_small.
* Parked gradient a' at x_h: |a' - a| <= 1e-2
  (BoussinesqBlowup.SolutionConstruction.parked_sum_two_points).
* Growing layer: gradient within E of +b at the origin and of -b at x_h, |b| = r
  (BoussinesqBlowup.SolutionConstruction.growing_site_grad_two_points), with E <= 1e-4 r + 1e-3
  (BoussinesqBlowup.SolutionConstruction.readout_errors_small).
* The case split of readout_grad at A_(k+1) = 3 A_k. For r >= 3 the origin alone gives
  r - E - a_hi. For r < 3 the proof writes the sum of the two gradients as 2a plus the three small
  errors, so |grad 0| + |grad x_h| >= 2 a_lo - 1e-2 - 2E and the larger is at least
  a_lo - 5e-3 - E. The target A_k / 2 is at most exp(1e-6) / 2 in these units by
  BoussinesqBlowup.SolutionConstruction.readout_grad_aux_amp_window.
* The range of r over a stage: at t_k the ramp BoussinesqBlowup.Tower.TowerData.ramp of layer
  k + 1 is wb 0 = 0 (BoussinesqBlowup.Tower.TowerData.tIn, BoussinesqBlowup.Layer.IsRampProfile),
  so r = 0; at t_(k+1) it is BoussinesqBlowup.Tower.TowerData.Aflat (k + 1) over Agrad k, at least
  1e10 exp(-0.123) by BoussinesqBlowup.SolutionConstruction.readout_grad_aux_aflat_sum and the
  window above.
The vectors drawn have the geometry of ch11_two_points.py, turned so that a = (1, 0): b = r u with
u the unit vector 20 degrees off the direction of -a, the near cancellation of Figure 11.2. The
left panel is the parallelogram with sides a + b and a - b and diagonal 2a, which is the sum the
proof bounds. The frames run r from 0 to 3.6 in 48 equal steps. Nothing is integrated.
Writes ch11-two-point-sweep.gif and a still ch11-two-point-sweep.png of the last frame.
"""

from __future__ import annotations

import io
import sys
from pathlib import Path

import numpy as np
from PIL import Image

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
from ch11_two_points import PARK_SHIFT, rot  # noqa: E402

# The readout of the original planar proof of the Boussinesq theorem, in the library
# BoussinesqBlowupOriginal.
SOURCE = fs.original_file("BoussinesqBlowup", "SolutionConstruction/Readout/Gradient.lean")

OLDER = 1e-9            # readout_grad_aux_older_sum
SITE = 1e-4             # N^(-beta) <= 1e-4, readout_errors_small
SEED = 1e-3             # 21 |xi| thetaSeed N^(-beta) <= 1e-3 Agrad k, readout_errors_small
SPLIT = 3.0             # by_cases hbig : 3 * Ak <= A1 in readout_grad
A_LO = 1 - OLDER - SITE * (OLDER + 1)
A_HI = 1 + OLDER + SITE * (OLDER + 1)
TARGET = np.exp(1e-6) / 2
R_MAX = 3.6
N_FRAMES = 48

AHAT = np.array([1.0, 0.0])
U = rot(-AHAT, 20.0)


def check_source() -> None:
    """Fail loudly if the constants drawn here are no longer the ones of the Lean proof."""
    text = " ".join(SOURCE.read_text().split())
    for needle in ("1e-2 * T.Agrad k τ", "≤ 1e-9 * T.Agrad k τ", "T.N m ^ (-(T.P m).β) ≤ 1e-4",
                   "≤ 1e-3 * T.Agrad k τ", "by_cases hbig : 3 * Ak ≤ A1",
                   "(a + g0) + (a' + g1) = (2 : ℝ) • a + X",
                   "Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T.Agrad k τ", "2e-10 * T.Aflat k",
                   "T.Agrad m τ ≤ Real.exp 0.123 * T.Aflat m", "1e-10 * T.Aflat (n + 1)"):
        if needle not in text:
            raise SystemExit(f"not found in {SOURCE.name}: {needle!r}")


def err(r):
    return SITE * r + SEED


def proof_bound(r):
    """The lower bound readout_grad gives for the better of 0 and x_h, in units of A_k(tau)."""
    r = np.asarray(r, dtype=float)
    return np.where(r >= SPLIT, r - err(r) - A_HI, A_LO - PARK_SHIFT / 2 - err(r))


def origin_worst(r):
    """What the origin alone guarantees when b may point straight against a."""
    r = np.asarray(r, dtype=float)
    return np.maximum(0.0, np.maximum(A_LO - r - err(r), r - err(r) - A_HI))


def grad0(r):
    return np.linalg.norm(AHAT[:, None] + np.outer(U, np.atleast_1d(r)), axis=0)


def gradh(r):
    return np.linalg.norm(AHAT[:, None] - np.outer(U, np.atleast_1d(r)), axis=0)


RS = np.linspace(0.0, R_MAX, 721)


LEFT = [0.015, 0.02, 0.50, 0.90]       # axes box of the vector panel, figure fraction
FIG_H = 4.4
BASE_VIEW = (-1.2, 3.0, -0.75, 0.75)    # the smallest view, kept until the parallelogram outgrows it


def view(r):
    """Data limits of the vector panel: the parallelogram and the target disc with a margin, in the
    lower two thirds of the panel, at the panel's aspect ratio."""
    pts = np.array([[0, 0], [2, 0], AHAT + r * U, AHAT - r * U])
    x0 = min(BASE_VIEW[0], pts[:, 0].min() - 0.35)
    x1 = max(BASE_VIEW[1], pts[:, 0].max() + 0.45)
    y0 = min(BASE_VIEW[2], pts[:, 1].min() - 0.3)
    y1 = max(BASE_VIEW[3], pts[:, 1].max() + 0.3)
    aspect = (LEFT[2] * fs.WIDTH) / (LEFT[3] * FIG_H)
    h = max((x1 - x0) / aspect, (y1 - y0) / 0.64)
    w = h * aspect
    xc = 0.5 * (x0 + x1)
    return xc - w / 2, xc + w / 2, y0 - 0.02 * h, y0 + 0.98 * h


def draw(fig, r):
    ax = fig.add_axes(LEFT)
    a = AHAT
    b = r * U
    p0, ph = a + b, a - b
    x0, x1, y0, y1 = view(r)
    ax.add_patch(fs.plt.Circle((0, 0), TARGET, facecolor="#fbe3d6", edgecolor=fs.VERMILION,
                               lw=1.0, ls=(0, (4, 3))))
    ax.annotate("|∇θ| < A_k / 2", (0, TARGET), textcoords="offset points", xytext=(0, 3),
                color=fs.VERMILION, fontsize=9, ha="center", va="bottom")

    def arrow(start, end, col, lw=2.0, ls="-", alpha=1.0):
        if np.linalg.norm(np.asarray(end) - np.asarray(start)) < 1e-9:
            return
        ax.annotate("", xy=end, xytext=start,
                    arrowprops=dict(arrowstyle="-|>", color=col, lw=lw, linestyle=ls, alpha=alpha,
                                    shrinkA=0, shrinkB=0, mutation_scale=12))

    o = np.zeros(2)
    # The other two sides of the parallelogram, thin: the two gradients add up to 2a.
    arrow(p0, 2 * a, fs.PURPLE, lw=1.0, alpha=0.6)
    arrow(ph, 2 * a, fs.GREEN, lw=1.0, alpha=0.6)
    arrow(o, 2 * a, fs.BLUE, lw=1.4, ls=(0, (4, 2)))
    if r > 0:
        ax.plot([ph[0], p0[0]], [ph[1], p0[1]], color=fs.ORANGE, lw=1.3)
    arrow(o, a, fs.BLUE, lw=2.2)
    arrow(o, p0, fs.GREEN, lw=2.6)
    arrow(o, ph, fs.PURPLE, lw=2.6)
    ax.plot(0, 0, "o", color=fs.INK, ms=3)
    ax.plot(*a, "o", color=fs.BLUE, ms=3.5)
    plate = dict(facecolor="white", edgecolor="none", pad=0.6, alpha=0.85)
    ax.annotate("a", 0.45 * a, textcoords="offset points", xytext=(0, 3), color=fs.BLUE,
                fontsize=11, ha="center", va="bottom", bbox=plate)
    ax.annotate("2a", 2 * a, textcoords="offset points", xytext=(4, -3), color=fs.BLUE,
                fontsize=11, ha="left", va="top", bbox=plate)
    if r > 0.45:
        ax.annotate("b", a - 0.6 * b, textcoords="offset points", xytext=(3, -3), color=fs.ORANGE,
                    fontsize=11, ha="left", va="top", bbox=plate)
    ax.set_xlim(x0, x1)
    ax.set_ylim(y0, y1)
    ax.set_aspect("equal")
    ax.axis("off")
    g0, gh = float(grad0(r)[0]), float(gradh(r)[0])
    tx = ax.transAxes
    ax.text(0.02, 0.98, f"r = $\\mathcal{{A}}_{{k+1}}/\\mathcal{{A}}_k$ = {r:.2f}", fontsize=11, va="top",
            transform=tx)
    ax.text(0.02, 0.885, f"at 0:  |∇θ| ≈ |a + b| = {g0:.2f}", color=fs.GREEN, fontsize=10, va="top",
            transform=tx)
    ax.text(0.02, 0.80, f"at x_h:  |∇θ| ≈ |a' - b| = {gh:.2f}", color=fs.PURPLE, fontsize=10,
            va="top", transform=tx)
    if r < SPLIT:
        case = f"r < 3: the two add up to 2a, the longer is at least {float(proof_bound(r)):.3f}"
    else:
        case = f"r ≥ 3: the origin alone gives at least {float(proof_bound(r)):.3f}"
    ax.text(0.02, 0.715, case, color=fs.INK, fontsize=9.5, va="top", transform=tx)

    ax2 = fig.add_axes([0.585, 0.14, 0.40, 0.74])
    m = RS <= r + 1e-12
    ax2.axhline(TARGET, color=fs.VERMILION, lw=1.3, ls=(0, (5, 3)), label="target A_k / 2")
    ax2.axvline(SPLIT, color=fs.MUTED, lw=0.9, ls=(0, (1, 2)))
    ax2.text(SPLIT + 0.06, 4.7, "case\nsplit", color=fs.MUTED, fontsize=9, va="top")
    ax2.plot(RS[m], grad0(RS[m]), color=fs.GREEN, lw=1.8, label="|a + b|, at 0")
    ax2.plot(RS[m], gradh(RS[m]), color=fs.PURPLE, lw=1.8, label="|a' - b|, at x_h")
    ax2.plot(RS[m], origin_worst(RS[m]), color=fs.MUTED, lw=1.2, label="origin alone, b against a")
    lo = m & (RS < SPLIT)
    hi = m & (RS >= SPLIT)
    ax2.plot(RS[lo], proof_bound(RS[lo]), color=fs.INK, lw=2.4, label="bound of readout_grad")
    if hi.any():
        ax2.plot(RS[hi], proof_bound(RS[hi]), color=fs.INK, lw=2.4)
    ax2.plot([r], grad0(r), "o", color=fs.GREEN, ms=5)
    ax2.plot([r], gradh(r), "o", color=fs.PURPLE, ms=5)
    ax2.plot([r], [proof_bound(r)], "o", color=fs.INK, ms=5)
    ax2.set_xlim(0, R_MAX + 0.08)
    ax2.set_ylim(0, 4.8)
    ax2.set_xlabel("r = $\\mathcal{A}_{k+1}/\\mathcal{A}_k$, rising from 0 in stage k")
    ax2.set_ylabel("gradient size, units of $\\mathcal{A}_k$")
    ax2.set_title("the sizes and the bound of the proof", fontsize=11)
    ax2.legend(loc="upper left", fontsize=9, handlelength=1.6, borderaxespad=0.2)


def main() -> None:
    check_source()
    fs.setup()
    rs = np.linspace(0.0, R_MAX, N_FRAMES)
    print(f"b at 20 degrees from -a, r from 0 to {R_MAX} in {N_FRAMES} frames")
    print(f"a_lo = {A_LO:.6f}, a_hi = {A_HI:.6f}, target = {TARGET:.7f}")
    for r in (0.0, 0.9, 1.0, 2.99, 3.0, R_MAX):
        print(f"r = {r:4.2f}: |a+b| = {float(grad0(r)[0]):.3f}, |a-b| = {float(gradh(r)[0]):.3f}, "
              f"origin worst = {float(origin_worst(r)):.4f}, proof bound = {float(proof_bound(r)):.4f}")
    print(f"min of |a+b| over the sweep: {grad0(RS).min():.3f} at r = {RS[np.argmin(grad0(RS))]:.3f}")
    bad = RS[origin_worst(RS) < TARGET]
    print(f"origin alone below the target for r in ({bad.min():.3f}, {bad.max():.3f})")
    print(f"largest error allowance: {SITE * (OLDER + 1) + OLDER + PARK_SHIFT + err(R_MAX):.4f}")
    print(f"ratio at t_(k+1) at least {1e10 * np.exp(-0.123):.3e}")

    frames = []
    for r in rs:
        fig = fs.plt.figure(figsize=(fs.WIDTH, FIG_H))
        draw(fig, r)
        fs.check_no_dashes(fig)
        buf = io.BytesIO()
        fig.savefig(buf, format="png", dpi=80, facecolor="white")
        fs.plt.close(fig)
        buf.seek(0)
        frames.append(Image.open(buf).convert("RGB").quantize(colors=64, method=Image.MEDIANCUT))
    durations = [100] * (len(frames) - 1) + [1800]
    out = fs.ASSETS / "ch11-two-point-sweep.gif"
    frames[0].save(out, save_all=True, append_images=frames[1:], duration=durations, loop=0,
                   optimize=True)
    print("gif bytes", out.stat().st_size)
    fig = fs.plt.figure(figsize=(fs.WIDTH, FIG_H))
    draw(fig, rs[-1])
    print(fs.save(fig, "ch11-two-point-sweep.png"))


if __name__ == "__main__":
    main()
