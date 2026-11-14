"""A pulse sheared by the background (NS paper, (7.2) to (7.5), Lemma 7.1, Lemma 7.4).

Illustrative background from ch24_common (F0 = 1, g0 = (-3, 1), u* = 1, eps k^2 = 1, L_s = 60).
Left: the wave w = t(v) cos(k n_Phi . X) in the plane spanned by e_r and the tangential
direction K, over a window of a few wavelengths. The phase normal n_Phi = B_s (s(v), K) + O(1/S*)
of (7.9) has radial part s(v) = u*/2 + u* v / L_s (sign sigma = +), so the crests tilt as v
advances: the radial shear g0 is rotating the wavevector. The arrows are the in plane part
x(v)(e_r - s_a K_a) of the amplitude from the three dimensional solve of t' = A_Phi t - d t
(Lemma 7.4); the colour scale is fixed, so the pulse fades in and out with P(v) of (7.12).
Right: P(v) and the solved |t(v)|, and the tilt angle arctan s(v) of the wavevector.
"""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
import figstyle as fs
import matplotlib.patheffects as pe
import ch24_common as C
from matplotlib.colors import LinearSegmentedColormap

CMAP = LinearSegmentedColormap.from_list("okabe_div", [fs.BLUE, "white", fs.VERMILION])

fs.setup()
C.larger_text()
sigma = +1
vv = np.linspace(0, C.Ls, 601)
tt = C.pulse(sigma, vv)
lp = C.logP(vv)
X = np.linspace(-1, 1, 121)
RR, KK = np.meshgrid(X, X)
kdisp = 2 * np.pi * 2.2          # display wavenumber: about four crests across the window
Xq = np.linspace(-0.78, 0.78, 7)
Rq, Kq = np.meshgrid(Xq, Xq)


def state(v):
    i = np.argmin(np.abs(vv - v))
    n = C.n_phi(vv[i], sigma)
    nr, nk = n[0], n[1:] @ C.Kt           # components along e_r and K
    t = tt[i]
    tr, tk = t[0], t[1:] @ C.Kt
    return i, nr, nk, tr, tk


def draw(fig, axw, axp, axs, v):
    for a in (axw, axp, axs):
        a.clear()
    i, nr, nk, tr, tk = state(v)
    norm = np.hypot(nr, nk)
    phase = kdisp * (nr * RR + nk * KK) / norm
    field = tr * np.cos(phase)
    axw.pcolormesh(RR, KK, field, cmap=CMAP, vmin=-0.8, vmax=0.8, shading="auto")
    ph_q = kdisp * (nr * Rq + nk * Kq) / norm
    axw.quiver(Rq, Kq, tr * np.cos(ph_q), tk * np.cos(ph_q), color=fs.INK, scale=9.0, width=0.007,
               headwidth=4, headlength=4.5, minlength=0)
    axw.annotate("", xy=(0.45 * nr / norm - 0.5, 0.45 * nk / norm - 0.5), xytext=(-0.5, -0.5),
                 arrowprops=dict(arrowstyle="-|>,head_width=0.4,head_length=0.6", color=fs.YELLOW, lw=3.0,
                                 path_effects=[pe.withStroke(linewidth=5, foreground=fs.INK)]))
    axw.text(-0.5 + 0.5 * nr / norm, -0.5 + 0.5 * nk / norm, r"$n_\Phi$", color=fs.INK, fontsize=14,
             ha="left", va="bottom", bbox=dict(fc="white", ec="none", alpha=0.9, pad=1.5))
    axw.set_xlim(-1, 1)
    axw.set_ylim(-1, 1)
    axw.set_aspect("equal")
    axw.set_xticks([])
    axw.set_yticks([])
    axw.set_xlabel(r"along $e_r$")
    axw.set_ylabel(r"along $K$")
    axw.grid(False)
    axw.set_title(rf"wave $t\,\cos(k\Phi)$ at $v={vv[i]:.0f}$", fontsize=12.5)

    axp.plot(vv, np.exp(lp), color=fs.INK, lw=2.0, label=r"$P(v)$")
    axp.plot(vv, np.linalg.norm(tt, axis=1), color=fs.SKY, lw=1.2, label=r"$|t|$ solved")
    axp.plot(vv[i], np.linalg.norm(tt[i]), "o", color=fs.VERMILION, ms=5, clip_on=False, zorder=5)
    axp.set_xlim(0, C.Ls)
    axp.set_ylim(0, 1.4)
    axp.set_xticklabels([])
    axp.legend(loc="upper right", fontsize=11)
    axp.set_title("amplitude along the pulse", fontsize=12.5)

    ang = np.degrees(np.arctan(C.s_of(vv, sigma)))
    axs.plot(vv, ang, color=fs.GREEN, lw=1.6)
    axs.plot(vv[i], ang[i], "o", color=fs.VERMILION, ms=5, clip_on=False, zorder=5)
    axs.set_xlim(0, C.Ls)
    axs.set_ylim(20, 60)
    axs.set_xlabel(r"pulse coordinate $v$")
    axs.set_ylabel("degrees")
    axs.set_title(r"tilt $\arctan s(v)$ of $n_\Phi$ from $K$", fontsize=12.5)


def layout(dpi=None):
    fig = plt.figure(figsize=(9, 4.6), dpi=dpi)
    gs = fig.add_gridspec(2, 2, width_ratios=[1, 1.25], height_ratios=[1.3, 1], wspace=0.28, hspace=0.55)
    return fig, fig.add_subplot(gs[:, 0]), fig.add_subplot(gs[0, 1]), fig.add_subplot(gs[1, 1])


fig, axw, axp, axs = layout()
draw(fig, axw, axp, axs, C.Ls / 2)
fs.save(fig, "ch24-pulse-shear.png")

plt.rcParams["figure.dpi"] = 100
fig, axw, axp, axs = layout(100)
fig.subplots_adjust(left=0.05, right=0.98, top=0.92, bottom=0.13)
frames = np.linspace(0, C.Ls, 50)
anim = FuncAnimation(fig, lambda j: draw(fig, axw, axp, axs, frames[j]) or [], frames=len(frames))
fs.check_no_dashes(fig)
anim.save(fs.ASSETS / "ch24-pulse-shear.gif", writer=PillowWriter(fps=8), dpi=80)
