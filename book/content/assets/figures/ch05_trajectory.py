"""Figure 5.1: the path of (C, Phi, r) through one stage, coloured by phase.

Data: the reduced ODE integrated in ch05_common.py from the Lean definitions `rsField`,
`rsInit`, `flatControl`, `flatOverTiltField` (trivial dressing) and `holdControl`, at the
27 box points psi0 in {0.002, 0.006, 0.01}, c0 in {0, 1/2, 1}, w in {0, 3/4, 3/2} of `InBox`.
Each run starts at rsInit psi0 c0 1 w, stops the ramp and coast where `overTilt` reaches 1, runs
the over-tilt window for the landing root D_land (the first zero of the landing slope), and
then holds for half a unit of slow time. Writes ch05-trajectory.gif and ch05-trajectory.png.
"""

from __future__ import annotations

import io

import numpy as np
from PIL import Image

import figstyle as fsy
from ch05_common import box_grid, hold_run, stage

HOLD = 0.5
PHASES = [("ramp (p = flatStep s)", fsy.BLUE, "-"), ("coast (p = 1)", fsy.SKY, "-"),
          ("over-tilt window", fsy.ORANGE, "-"), ("hold", fsy.GREEN, "-")]


def path(st):
    """Sampled (s, C, Phi, r, phase) along one stage."""
    sv, D = st["sv"], st["D_land"]
    s1 = np.linspace(0, sv, 400)
    y1 = st["pre"].sol(s1)
    u2 = np.linspace(0, D, 300)
    y2 = st["ot"].sol(u2)
    h = hold_run(st["psi"], st["x_land"], HOLD)
    u3 = np.linspace(0, HOLD, 80)
    y3 = h.sol(u3)
    s = np.concatenate([s1, sv + u2, sv + D + u3])
    C = np.concatenate([y1[0], y2[0], y3[0]])
    Phi = np.concatenate([y1[1], y2[1], y3[1]])
    r = np.concatenate([y1[2], y2[2], y3[2]])
    ph = np.concatenate([np.where(s1 <= 1, 0, 1), np.full(u2.size, 2), np.full(u3.size, 3)])
    return s, C, Phi, r, ph


def draw(ax, P, upto=None, alpha=1.0, lw=1.8):
    s, C, Phi, r, ph = P
    n = len(s) if upto is None else upto
    for k, (_, col, ls) in enumerate(PHASES):
        m = np.where(ph[:n] == k)[0]
        if m.size == 0:
            continue
        lo, hi = m[0], min(m[-1] + 2, n)
        ax.plot(C[lo:hi], Phi[lo:hi], r[lo:hi], color=col, ls=ls, lw=lw, alpha=alpha)


def main():
    fsy.setup()
    runs = [stage(*pt, need_w5=False, need_w8=False) for pt in box_grid()]
    paths = [path(st) for st in runs]
    hero = paths[13]                          # psi0 = 0.006, c0 = 1/2, w = 3/4
    hs = runs[13]

    def frame(k, n_frames, az):
        fig = fsy.plt.figure(figsize=(fsy.WIDTH, 5.4))
        ax = fig.add_subplot(111, projection="3d")
        for P in paths:
            draw(ax, P, alpha=0.18, lw=1.0)
        upto = max(2, int(len(hero[0]) * k / (n_frames - 1)))
        draw(ax, hero, upto=upto, lw=2.4)
        s, C, Phi, r, ph = hero
        i = upto - 1
        ax.scatter([C[i]], [Phi[i]], [r[i]], color=fsy.INK, s=28, depthshade=False)
        iv = np.searchsorted(s, hs["sv"])
        il = np.searchsorted(s, hs["SD"])
        if upto > iv:
            ax.scatter([C[iv]], [Phi[iv]], [r[iv]], marker="D", color=fsy.INK, s=24, depthshade=False)
            ax.text(C[iv] + 0.1, Phi[iv], r[iv] + 0.03, "crossing", fontsize=9)
        if upto > il:
            ax.scatter([C[il]], [Phi[il]], [r[il]], marker="s", color=fsy.INK, s=24, depthshade=False)
            ax.text(C[il], Phi[il] - 0.35, r[il] + 0.04, "landing", fontsize=9)
        ax.set_xlabel("tilt C")
        ax.set_ylabel("rate Φ")
        ax.set_zlabel("r = V/Θ")
        ax.set_xlim(0, 6.5)
        ax.set_ylim(0, 2.6)
        ax.set_zlim(0, 0.33)
        ax.view_init(elev=22, azim=az)
        ax.set_title(f"slow time s = {s[i]:.2f}   (ψ₀ = {hs['psi']:.3f}, c₀ = {hs['c0']:.2f}, "
                     f"w = {hs['w']:.2f}; 26 other box points faint)", fontsize=10)
        handles = [fsy.plt.Line2D([], [], color=c, ls=l, lw=2.4, label=n) for n, c, l in PHASES]
        ax.legend(handles=handles, loc="upper left", fontsize=9)
        return fig

    n_frames = 44
    images = []
    for k in range(n_frames):
        fig = frame(k, n_frames, -62 + 0.6 * k)
        buf = io.BytesIO()
        fsy.check_no_dashes(fig)
        fig.savefig(buf, format="png", dpi=100, facecolor="white")
        fsy.plt.close(fig)
        buf.seek(0)
        images.append(Image.open(buf).convert("RGB").quantize(colors=64, method=Image.MEDIANCUT))
    images += [images[-1]] * 10
    out = fsy.ASSETS / "ch05-trajectory.gif"
    images[0].save(out, save_all=True, append_images=images[1:], duration=110, loop=0, optimize=True)
    fig = frame(n_frames - 1, n_frames, -62 + 0.6 * (n_frames - 1))
    fsy.save(fig, "ch05-trajectory.png")
    print(out, out.stat().st_size)


if __name__ == "__main__":
    main()
