"""The phase map Y = v_r r^(d_r) + v_t t on a band torus (NS paper, (6.3), (6.5), (6.10) to (6.12)).

SCHEMATIC in its rectangle sizes: the three rectangles have half side r0 = 0.06 so that they are
visible; the proof's radius comes from Lemma 6.1 and is far smaller. Everything else is computed.

At a fixed slow point, the band representative Y_i = J_g^i Y moves along v_t as time advances,
because t* = -eps d_T + c_i N_i with N_i = v_t . d_(Y_i). Three nearby radii give three parallel
lines, offset along v_r (the radial derivative D_r carries M_i d_r R^(d_r - 1) L_i with
L_i = v_r . d_(Y_i)). A line crosses a rectangle R_gamma in a segment of length 2 r0 along v_t;
there the pulse coordinate v = (eta_g + r0)/c_i of (6.11) runs at unit speed, t* v = 1 (6.12).
The right panel plots the product cutoff psi(xi_g) psi(eta_g) seen along each line, so each
bump is one visit of the pulse window. The slope of v_t is irrational, so the lines wind densely.
"""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
from matplotlib.patches import Polygon
import figstyle as fs

fs.setup()
bg = np.sqrt(2) - 1
vr = np.array([1.0, -bg]) / np.hypot(1, bg)
vt = np.array([bg, 1.0]) / np.hypot(1, bg)
r0 = 0.06
centers = np.array([[0.22, 0.30], [0.62, 0.18], [0.45, 0.72], [0.82, 0.62]])
colors = [fs.BLUE, fs.ORANGE, fs.GREEN, fs.PURPLE]
offsets = np.array([-0.03, 0.0, 0.03])          # radial offsets along v_r (three radii)
line_cols = [fs.SKY, fs.INK, fs.VERMILION]
base = np.array([0.05, 0.02])
S_END = 7.0
s = np.linspace(0, S_END, 3500)                 # arc length along v_t, proportional to time


def bump(x):
    out = np.zeros_like(x)
    m = np.abs(x) < 1
    out[m] = np.exp(1 - 1 / (1 - x[m] ** 2))
    return out


def coords(P, c):
    """(xi_g, eta_g) of P relative to centre c, using the nearest lift (k_copy in (6.11))."""
    d = P - c
    d = d - np.round(d)
    return d @ vr, d @ vt


signals = []
for off in offsets:
    P = (base + off * vr)[None, :] + s[:, None] * vt[None, :]
    total = np.zeros_like(s)
    for c in centers:
        xi, eta = coords(P, c)
        total += bump(xi / r0) * bump(eta / r0)
    signals.append(total)


def draw_static(ax):
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.set_aspect("equal")
    ax.set_xticks([0, 0.5, 1])
    ax.set_yticks([0, 0.5, 1])
    ax.set_xlabel(r"$Y_{i,1}$")
    ax.set_ylabel(r"$Y_{i,2}$")
    for c, col in zip(centers, colors):
        corners = [c + a * r0 * vr + b * r0 * vt for a, b in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
        ax.add_patch(Polygon(corners, closed=True, fc=col, ec=col, alpha=0.35, lw=1.2))
    ax.annotate("", xy=(0.93, 0.08) + 0.12 * vt, xytext=(0.93, 0.08),
                arrowprops=dict(arrowstyle="-|>", color=fs.INK, lw=1.0))
    ax.text(0.93 + 0.12 * vt[0] + 0.01, 0.08 + 0.12 * vt[1], r"$v_t$", fontsize=9,
            bbox=dict(facecolor="white", edgecolor="none", pad=0.8))


def torus_path(P):
    """Split a path on the torus where it wraps, so no line crosses the square."""
    Pm = P % 1.0
    jumps = np.where(np.any(np.abs(np.diff(Pm, axis=0)) > 0.5, axis=1))[0] + 1
    return np.split(Pm, jumps)


def make(fig, ax1, ax2, s_now):
    ax1.clear()
    ax2.clear()
    draw_static(ax1)
    k = np.searchsorted(s, s_now)
    for off, col in zip(offsets, line_cols):
        P = (base + off * vr)[None, :] + s[: k + 1, None] * vt[None, :]
        for seg in torus_path(P):
            ax1.plot(seg[:, 0], seg[:, 1], color=col, lw=0.9, alpha=0.8)
        ax1.plot(*(P[-1] % 1.0), "o", color=col, ms=5, mec=fs.INK, mew=0.6)
    ax1.set_title("(a) band torus: three radii, time running", fontsize=10)
    for j, (sig, col) in enumerate(zip(signals, line_cols)):
        ax2.plot(s[: k + 1], sig[: k + 1] + 1.3 * j, color=col, lw=1.3)
        ax2.plot(s[k], sig[k] + 1.3 * j, "o", color=col, ms=4, mec=fs.INK, mew=0.5)
    ax2.set_xlim(0, S_END)
    ax2.set_ylim(-0.2, 3.8)
    ax2.set_yticks([0.5, 1.8, 3.1], [r"$r_1$", r"$r_2$", r"$r_3$"])
    ax2.set_xlabel(r"distance along $v_t$ (time $\times\,T_g^{\,i}$)")
    ax2.set_title(r"(b) cutoff $\psi(\xi_g)\psi(\eta_g)$ met along each line", fontsize=10)


fig, (ax1, ax2) = fs.figure(3.9, ncols=2, gridspec_kw={"width_ratios": [1, 1.5]})
make(fig, ax1, ax2, S_END)
fig.text(0.01, 0.005, "Schematic: rectangle size enlarged for visibility.", fontsize=8, color=fs.MUTED)
fig.tight_layout(rect=(0, 0.03, 1, 1))
fs.save(fig, "ch23-phase-map.png")

plt.rcParams["figure.dpi"] = 100
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9, 4.1), gridspec_kw={"width_ratios": [1, 1.5]})
frames = np.linspace(0.05, S_END, 64)


def update(i):
    make(fig, ax1, ax2, frames[i])
    return []


make(fig, ax1, ax2, S_END)
fig.text(0.01, 0.005, "Schematic: rectangle size enlarged for visibility.", fontsize=8, color=fs.MUTED)
fig.tight_layout(rect=(0, 0.05, 1, 1))
fs.check_no_dashes(fig)
anim = FuncAnimation(fig, update, frames=len(frames), blit=False)
anim.save(fs.ASSETS / "ch23-phase-map.gif", writer=PillowWriter(fps=10), dpi=90)
