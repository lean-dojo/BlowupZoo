"""A wave packet carried by a shear: the phase normal turns and the gradient grows.

Draws the leading gradient of the packet (2.5) of the Euler paper, alpha chi_1 v (x) m f'(k m0.y),
carried by the parent shear M = h q p^T with h = 1 (the rank-one part of M(t, 0) in (4.3)).
The phase normal and the velocity coefficient solve the leading system (2.4),

    m_t = -M^T m,    v_t = -M v + 2 m (m.Mv)/|m|^2,

integrated with scipy from m0 = (0.3, -1, 1)/|.| and v0 orthogonal to m0.  In the (p, q) plane the
particle map is F = I + h t q p^T, so the fringes are level sets of k m.x and the envelope is
chi(F^{-1} x).  The colour shows the p, q block of the gradient amplitude |v||m| cos(k m.x) times
the envelope; the right panel shows |m|, |v| and their product, the size of the leading gradient.

Writes ch28-packet-shear.gif (48 frames) and the key frame ch28-packet-shear.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.animation import FuncAnimation, PillowWriter  # noqa: E402

H = 1.0
TMAX = 5.0
K = 16.0
M = np.zeros((3, 3))
M[1, 0] = H                     # u = h (p.x) q with p = e1, q = e2, n = e3

m0 = np.array([0.3, -1.0, 1.0])
m0 /= np.linalg.norm(m0)
v0 = np.cross(m0, [0.0, 0.0, 1.0])
v0 /= np.linalg.norm(v0)


def rhs(t, y):
    m, v = y[:3], y[3:]
    return np.r_[-M.T @ m, -M @ v + 2 * m * (m @ M @ v) / (m @ m)]


sol = solve_ivp(rhs, [0, TMAX], np.r_[m0, v0], rtol=1e-10, atol=1e-12, dense_output=True)
ts = np.linspace(0, TMAX, 400)
Y = sol.sol(ts)
mn = np.linalg.norm(Y[:3], axis=0)
vn = np.linalg.norm(Y[3:], axis=0)

g = np.linspace(-1.6, 1.6, 150)
X1, X2 = np.meshgrid(g, g)


def field(t):
    y = sol.sol(t)
    m, v = y[:3], y[3:]
    a1, a2 = X1, X2 - H * t * X1           # label F^{-1} x in the (p, q) plane
    env = np.exp(-(a1**2 + a2**2) / (2 * 0.34**2))
    return np.linalg.norm(v) * np.linalg.norm(m) * np.cos(K * (m[0] * X1 + m[1] * X2)) * env, m


def build(fig_h=3.9):
    fig = plt.figure(figsize=(fs.WIDTH, fig_h))
    ax = fig.add_axes([0.05, 0.09, 0.38, 0.72])
    bx = fig.add_axes([0.56, 0.15, 0.41, 0.66])
    ax.set_aspect("equal")
    ax.set_xticks([]); ax.set_yticks([]); ax.grid(False)
    ax.set_xlabel("$p$ direction"); ax.set_ylabel("$q$ direction")
    for s in ax.spines.values():
        s.set_visible(True); s.set_color(fs.LINE)
    vmax = float((mn * vn).max())
    f0, _ = field(0.0)
    im = ax.imshow(f0, extent=[g[0], g[-1], g[0], g[-1]], origin="lower", cmap="PuOr",
                   vmin=-vmax, vmax=vmax, interpolation="bilinear")
    quiv = ax.quiver([0], [0], [m0[0]], [m0[1]], color=fs.BLACK, scale=6, width=0.012)
    title = ax.set_title("", fontsize=10.5)
    bx.plot(ts, mn, color=fs.BLUE, label=r"$|m|$  (phase normal)")
    bx.plot(ts, vn, color=fs.ORANGE, ls="--", label=r"$|v|$  (velocity coefficient)")
    bx.plot(ts, mn * vn, color=fs.GREEN, lw=2.4, label=r"$|m|\,|v|$  (leading gradient)")
    dot, = bx.plot([0], [mn[0] * vn[0]], "o", color=fs.VERMILION, ms=7, clip_on=False)
    vline = bx.axvline(0, color=fs.MUTED, lw=0.8)
    bx.set_xlabel(r"time $t$  (shear $h = 1$)")
    bx.set_ylabel("size")
    bx.set_title("the phase normal grows, so does the gradient", fontsize=10.5)
    bx.set_xlim(0, TMAX)
    bx.set_ylim(0, 1.08 * vmax)
    bx.legend(loc="upper left")

    def draw(t):
        f, m = field(t)
        im.set_data(f)
        mp = m[:2] / np.linalg.norm(m[:2])
        quiv.set_UVC([mp[0]], [mp[1]])
        title.set_text(rf"$t = {t:.2f}$" + "\n" + r"fringes normal to $m$, envelope sheared by $F$")
        i = np.searchsorted(ts, t)
        i = min(i, len(ts) - 1)
        dot.set_data([t], [mn[i] * vn[i]])
        vline.set_xdata([t, t])
        return im, quiv, dot, vline, title

    return fig, draw


if __name__ == "__main__":
    fs.setup()
    frames = np.linspace(0, TMAX, 48)
    fig, draw = build()
    anim = FuncAnimation(fig, lambda i: draw(frames[i]), frames=len(frames), blit=False)
    anim.save(fs.ASSETS / "ch28-packet-shear.gif", writer=PillowWriter(fps=12), dpi=100)
    plt.close(fig)
    fig, draw = build()
    draw(3.5)
    fs.save(fig, "ch28-packet-shear.png")
    print("ratio |m||v| at TMAX over t=0:", mn[-1] * vn[-1] / (mn[0] * vn[0]))
