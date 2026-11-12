"""Figure 10.2: inverting the curl on a compact set, the construction of `BoussinesqBlowup.CurlInversion`.

A synthetic vorticity residual F is even, smooth, has mean zero and is supported in the ball of
radius R = 1, which is what EvenMeanZeroData R F asks. The script computes the gradient of its Newton
potential, newtonGrad F = grad (G * F) with G(z) = (2 pi)^(-1) log |z|, by a zero padded FFT
convolution with grad G(z) = z / (2 pi |z|^2). Rotating by Jrot(a, b) = (-b, a) gives the planar
Biot and Savart field, whose curl is F but which does not vanish outside the support of F. A
cutoff chi equal to 1 on the ball of radius 13R/8 and 0 outside 27R/16 (the radii of the bump in
cutoff_exists, inside the 3R/2 and 7R/4 of IsCutoff) localizes it. The defect it creates is
cutoffError chi F = grad chi . newtonGrad F, supported where grad chi is nonzero. Its integral
vanishes, which is why a Bogovskii field on the annulus between 5R/4 and 15R/8 can remove it.
The Bogovskii field itself is not computed here.

Data sources, all in BoussinesqBlowup:
* CurlInversion/Basic/Construction.lean: EvenMeanZeroData, newtonGrad, IsCutoff (radii 3R/2,
  7R/4), cutoffError, BogovskiiOn, recOp, forceRec and cutoff_exists (bump radii 13R/8, 27R/16).
* CurlInversion/Basic.lean: exists_odd_curl_inverse, with the annulus (5R/4, 15R/8) of its
  Bogovskii field and the support radius 2R.
* Hypotheses/BiotSavart.lean: Gfun z = (2 pi)^(-1) log |z|, newtonPotential, Jrot.
The residual F itself is synthetic: two bumps at +a and -a minus a central bump, weighted so that
the mean is exactly zero.
"""

from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.signal import fftconvolve

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

fs.setup()
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.colors import LinearSegmentedColormap, LogNorm  # noqa: E402

R = 1.0
L = 2.6
H = 0.01


def bump(s: np.ndarray) -> np.ndarray:
    out = np.zeros_like(s)
    inside = s < 1
    out[inside] = np.exp(-1.0 / (1.0 - s[inside] ** 2))
    return out


def smoothstep(s: np.ndarray) -> np.ndarray:
    """Smooth 0 to 1 transition on [0, 1] built from exp(-1/x), flat at both ends."""
    def f(x):
        y = np.zeros_like(x)
        pos = x > 0
        y[pos] = np.exp(-1.0 / x[pos])
        return y
    return f(s) / (f(s) + f(1 - s))


def main() -> None:
    n = int(round(L / H))
    xs = H * np.arange(-n, n + 1)
    X, Y = np.meshgrid(xs, xs, indexing="xy")
    r = np.hypot(X, Y)

    a = np.array([0.42, 0.22])
    r1, r2 = 0.4, 0.5
    c = 2 * r1 ** 2 / r2 ** 2            # exact: each bump integral scales with radius squared
    F = (bump(np.hypot(X - a[0], Y - a[1]) / r1) + bump(np.hypot(X + a[0], Y + a[1]) / r1)
         - c * bump(r / r2))
    assert np.max(r[np.abs(F) > 0]) < R

    ks = H * np.arange(-2 * n, 2 * n + 1)
    KX, KY = np.meshgrid(ks, ks, indexing="xy")
    K2 = KX ** 2 + KY ** 2
    K2[K2 == 0] = np.inf
    gx = fftconvolve(F, KX / (2 * np.pi * K2), mode="same") * H * H
    gy = fftconvolve(F, KY / (2 * np.pi * K2), mode="same") * H * H
    vx, vy = -gy, gx                     # Jrot(newtonGrad F)
    speed = np.hypot(vx, vy)

    rin, rout = 13 / 8 * R, 27 / 16 * R
    chi = 1 - smoothstep((r - rin) / (rout - rin))
    chix = np.gradient(chi, H, axis=1)
    chiy = np.gradient(chi, H, axis=0)
    cerr = chix * gx + chiy * gy        # cutoffError chi F

    mean_F = F.sum() * H * H
    mean_cerr = cerr.sum() * H * H
    abs_cerr = np.abs(cerr).sum() * H * H
    print(f"integral of F: {mean_F:.2e}, integral of cutoffError: {mean_cerr:.2e} "
          f"(of its absolute value: {abs_cerr:.2e})")

    fig, axes = plt.subplots(1, 3, figsize=(fs.WIDTH, 3.4),
                             gridspec_kw={"width_ratios": [1, 1, 1.25]})
    div_cmap = LinearSegmentedColormap.from_list("bo", [fs.BLUE, "white", fs.VERMILION])
    seq_cmap = LinearSegmentedColormap.from_list("wb", ["white", fs.SKY, fs.BLUE])
    view = 2.3
    ext = (xs[0], xs[-1], xs[0], xs[-1])

    ax = axes[0]
    m = np.max(np.abs(F))
    ax.imshow(F, origin="lower", extent=ext, cmap=div_cmap, vmin=-m, vmax=m)
    ax.add_patch(plt.Circle((0, 0), R, fill=False, ls="--", color=fs.INK, lw=1))
    ax.text(0, -R - 0.12, "R", ha="center", va="top", fontsize=9)
    ax.set_title("(a) residual F: even, mean zero")

    ax = axes[1]
    ax.imshow(speed, origin="lower", extent=ext, cmap=seq_cmap,
              norm=LogNorm(vmin=speed.max() * 1e-3, vmax=speed.max()))
    ax.streamplot(xs, xs, vx, vy, color=fs.INK, density=0.9, linewidth=0.6, arrowsize=0.6)
    for rad, name, col in [(R, "R", fs.INK), (1.5 * R, "3R/2", fs.GREEN), (1.75 * R, "7R/4", fs.GREEN),
                           (2 * R, "2R", fs.VERMILION)]:
        ax.add_patch(plt.Circle((0, 0), rad, fill=False, ls="--", color=col, lw=1))
    ax.set_title("(b) rotated Newton gradient")

    for ax in axes[:2]:
        ax.set_xlim(-view, view)
        ax.set_ylim(-view, view)
        ax.set_aspect("equal")
        ax.set_xticks([-2, 0, 2])
        ax.set_yticks([-2, 0, 2])
        ax.grid(False)

    ax = axes[2]
    nb = 120
    edges = np.linspace(0, view, nb + 1)
    idx = np.digitize(r.ravel(), edges) - 1
    def radial_max(field):
        out = np.full(nb, np.nan)
        flat = np.abs(field).ravel()
        for i in range(nb):
            sel = idx == i
            if sel.any():
                out[i] = flat[sel].max()
        return out
    mid = 0.5 * (edges[1:] + edges[:-1])
    s_full = radial_max(speed)
    s_cut = radial_max(chi * speed)
    s_err = radial_max(cerr)
    ax.axvspan(1.25 * R, 1.875 * R, color=fs.PAPER_2, zorder=0)
    ax.text(1.5625 * R, 3e-4 * speed.max(), "Bogovskii\nannulus", ha="center", fontsize=8, color=fs.MUTED)
    ax.semilogy(mid, s_full, color=fs.BLUE, label="rotated Newton gradient")
    ax.semilogy(mid, np.where(s_cut > 0, s_cut, np.nan), color=fs.ORANGE, ls="--",
                label="after the cutoff chi")
    ax.semilogy(mid, np.where(s_err > 1e-14, s_err, np.nan), color=fs.GREEN, ls="-.",
                label="cutoffError, integral 0")
    for rad in (R, 2 * R):
        ax.axvline(rad, color=fs.MUTED, lw=0.8, ls=":")
    ax.text(R, speed.max() * 3, "R", ha="center", fontsize=9)
    ax.text(2 * R, speed.max() * 3, "2R", ha="center", fontsize=9)
    ax.set_ylim(1e-6 * speed.max(), speed.max() * 10)
    ax.set_xlim(0, view)
    ax.set_xlabel("distance from the origin")
    ax.set_ylabel("largest size on the circle")
    ax.set_title("(c) where each piece lives")
    ax.legend(loc="lower left", fontsize=8)

    fig.tight_layout()
    print(fs.save(fig, "ch10-curl-inversion.png"))


if __name__ == "__main__":
    main()
