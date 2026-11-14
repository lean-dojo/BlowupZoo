"""The profile f_delta and why raising the frequency keeps the gradient and shrinks the velocity.

Left: the profile of (3.4) in the Euler paper, built as in its proof.  A bump g(theta) =
exp(1 - 1/(1 - (theta/w)^2)) with w = 1 gives c_g = <delta^{-1} g(theta/delta)>_theta, the
derivative h_delta = (delta^{-1} g(theta/delta) - c_g)/(1 - c_g delta) with maximum 1/delta at zero
and a uniform floor, and f_delta its odd mean-zero primitive.  The pressure increment (2.7) is
proportional to -f_delta', so the tall spike is the negative semidefinite part and the floor bounds
the positive part.

Right: along the line y = (s, 0, 0), the velocity of the leading packet (2.5), (1/k) chi_1 f_delta(k s),
and its gradient chi_1 f_delta'(k s), for k = 20, 40, 80 and delta = 0.25.  The velocity falls like
1/k while the gradient keeps the height 1/delta.

Writes ch28-profile-scaling.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import cumulative_trapezoid, quad

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

W = 1.0


def bump(z):
    z = np.asarray(z, float)
    out = np.zeros_like(z)
    inside = np.abs(z) < W
    out[inside] = np.exp(1 - 1 / (1 - (z[inside] / W) ** 2))
    return out


CG = quad(lambda z: float(bump(np.array([z]))[0]), -W, W)[0] / (2 * np.pi)


def profile(delta, n=20001):
    th = np.linspace(-np.pi, np.pi, n)
    hd = (bump(th / delta) / delta - CG) / (1 - CG * delta)
    f = cumulative_trapezoid(hd, th, initial=0.0)
    f -= f[n // 2]                   # odd: f(0) = 0
    return th, f, hd


def periodic(th, vals, x):
    xw = (x + np.pi) % (2 * np.pi) - np.pi
    return np.interp(xw, th, vals)


def chi1(s):
    return bump(np.asarray(s) / 0.5)   # supported in |y| < 1/2, chi_1(0) = 1


if __name__ == "__main__":
    fs.setup()
    fig, axes = fs.figure(4.1, ncols=3, gridspec_kw={"width_ratios": [1.1, 1, 1]})
    ax = axes[0]
    for delta, dl, col, ls in [(0.5, "1/2", fs.SKY, ":"), (0.25, "1/4", fs.BLUE, "-"),
                               (0.125, "1/8", fs.VERMILION, "--")]:
        th, f, hd = profile(delta)
        ax.plot(th, hd, color=col, ls=ls, label=rf"$\delta={dl}$")
        print(delta, "max", hd.max(), "min", hd.min(), "mean", np.trapezoid(hd, th) / (2 * np.pi))
    ax.axhline(0, color=fs.MUTED, lw=0.8)
    ax.set_xlabel(r"angle $\theta$")
    ax.set_title(r"(a) derivative $f_\delta'(\theta)$")
    ax.set_xlim(-np.pi, np.pi)
    ax.legend(loc="upper right", fontsize=9.5)
    th, f, hd = profile(0.25)
    s = np.linspace(-0.55, 0.55, 6000)
    for k, col, ls in [(20, fs.SKY, ":"), (40, fs.BLUE, "-"), (80, fs.VERMILION, "--")]:
        axes[1].plot(s, chi1(s) * periodic(th, f, k * s) / k, color=col, ls=ls, lw=1.3,
                     label=f"$k = {k}$")
        axes[2].plot(s, chi1(s) * periodic(th, hd, k * s), color=col, ls=ls, lw=1.1,
                     label=f"$k = {k}$")
    axes[1].set_title(r"(b) velocity $k^{-1}\chi_1 f_\delta(ks)$")
    axes[2].set_title(r"(c) gradient $\chi_1 f_\delta'(ks)$")
    for a in axes[1:]:
        a.set_xlabel(r"label $s$  ($\delta = 1/4$)")
    fig.tight_layout(rect=(0, 0.08, 1, 1))
    handles, labels = axes[1].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", bbox_to_anchor=(0.62, 0.0), ncol=3,
               fontsize=9.5, handlelength=2.6)
    fs.save(fig, "ch28-profile-scaling.png")
    print("c_g", CG)
