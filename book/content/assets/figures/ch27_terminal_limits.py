"""What stays bounded and what blows up as t -> 1 (NS paper, (3.5), (3.6), (10.7), (10.21),
and the energy heuristics of Section 3.5).

Panel (a): along the growth path x_tau = (sqrt(2 X_in tau), 0, 0), t = 1 - tau, the swirl is
u_theta = tau^(-A) (e_0 + O(tau^(2h))) with A = 1/2 + h ((3.6), (10.21)); we draw tau^(-A) e_0
with e_0 = 1. On the same axes, the core energy E_core ~ tau^(1/2 - 3h) and the cumulative
dissipation int_tau D_core ~ tau^(1/2 - 3h) - 0 (Section 3.5: D_core ~ tau^(-1/2 - 3h), which is
integrable since h < 1/6); these are scalings with unit constants, not computed energies.

Panel (b): the ratio K/(c_inf s^(-A)) = H(2 tau / s) of the exterior swirl K(r, tau) = c_inf s^(-A) H(2 tau / s), s = r^2/2 (10.7), with the
heat factor H(Z) = Gamma(a_K)^(-1) int_0^inf e^(-v) v^(a_K - 1) (1 + Z v)^(-h) dv, a_K = 1 + h
(A.32), and c_inf = 1. Each profile with r > 0 converges as tau -> 0 to c_inf s^(-A), since
H(0) = 1: the exterior field has a limit at t = 1 away from the axis, which is why the force built
from it in Lemma 10.2 has one-sided limits. h = 1/200 is illustrative (0 < h < 1/100).
Output: ch27-terminal-limits.gif and key frame ch27-terminal-limits.png.
"""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
from scipy.integrate import quad
from scipy.special import gamma
import figstyle as fs

fs.setup()
h = 1 / 200
A = 0.5 + h
aK = 1 + h


def H(Z):
    f = lambda v: np.exp(-v) * v ** (aK - 1) * (1 + Z * v) ** (-h)
    return quad(f, 0, np.inf, limit=200)[0] / gamma(aK)


Zs = np.geomspace(1e-6, 1e8, 300)
Hs = np.array([H(z) for z in Zs])


def Hinterp(Z):
    Z = np.asarray(Z)
    out = np.interp(np.log(np.clip(Z, 1e-6, 1e8)), np.log(Zs), Hs)
    return np.where(Z < 1e-6, 1.0, out)


r = np.geomspace(1e-3, 1.0, 400)
s = r ** 2 / 2
taus = np.geomspace(0.3, 1e-6, 60)
tau_line = np.geomspace(1, 1e-6, 400)


def sci(x):
    """x as m x 10^e in mathtext, e.g. 4.9\times10^{-4}."""
    e = int(np.floor(np.log10(x)))
    m = x / 10 ** e
    return rf"{m:.1f}\times 10^{{{e}}}"


def draw(axes, k):
    ax1, ax2 = axes
    ax1.clear(); ax2.clear()
    tau = taus[k]
    ax1.loglog(tau_line, tau_line ** (-A), color=fs.VERMILION, label=r"swirl on growth path $\tau^{-A}$")
    ax1.loglog(tau_line, tau_line ** (0.5 - 3 * h), color=fs.BLUE, ls="--",
               label=r"core energy $\tau^{1/2-3h}$ (heuristic)")
    ax1.plot([tau], [tau ** (-A)], "o", color=fs.VERMILION, clip_on=False)
    ax1.plot([tau], [tau ** (0.5 - 3 * h)], "s", color=fs.BLUE, clip_on=False)
    ax1.set_xlim(1, 1e-6)
    ax1.set_ylim(1e-4, 1e4)
    ax1.set_xlabel(r"$\tau = 1-t$")
    ax1.set_ylabel("size (unit constants)")
    ax1.legend(loc="upper left", fontsize=9)
    ax1.set_title("(a) on the growth path at " + rf"$\tau={sci(tau)}$" + "\n"
                  + r"speed $\to\infty$, energy bounded", fontsize=10)
    ax2.semilogx(r, np.ones_like(r), color=fs.MUTED, lw=1.0, ls="--", label=r"limit $H(0)=1$ at $t=1$")
    pairs = [(taus[k - 20], fs.SKY)] if k >= 20 else []
    for tt, c in pairs + [(tau, fs.BLUE)]:
        ax2.semilogx(r, Hinterp(2 * tt / s), color=c, label=rf"$\tau={sci(tt)}$")
    ax2.axvline(np.sqrt(2 * tau), color=fs.ORANGE, lw=0.9)
    rg = np.sqrt(2 * tau)
    if rg < 0.1:
        ax2.text(rg * 1.1, 1.0025, r"$r=\sqrt{2\tau}$", fontsize=9, color=fs.ORANGE, ha="left")
    else:
        ax2.text(rg / 1.1, 1.0025, r"$r=\sqrt{2\tau}$", fontsize=9, color=fs.ORANGE, ha="right")
    ax2.set_xlim(1e-3, 1)
    ax2.set_ylim(0.92, 1.008)
    ax2.set_xlabel("$r$")
    ax2.set_ylabel(r"$K/(c_\infty s^{-A}) = H(2\tau/s)$")
    ax2.legend(loc="lower right", fontsize=9, facecolor="white", frameon=True, edgecolor="none",
               framealpha=1)
    ax2.set_title("(b) exterior swirl (10.7)\n" + r"converges at each fixed $r>0$", fontsize=10)

fig, axes = fs.figure(4.2, ncols=2, gridspec_kw={"wspace": 0.38})
draw(axes, 30)
fs.save(fig, "ch27-terminal-limits.png")

fig, axes = plt.subplots(1, 2, figsize=(9.0, 4.2), dpi=100)
fig.subplots_adjust(left=0.08, right=0.98, bottom=0.13, top=0.86, wspace=0.38)
anim = FuncAnimation(fig, lambda k: draw(axes, k), frames=len(taus))
fs.check_no_dashes(fig)
anim.save(fs.ASSETS / "ch27-terminal-limits.gif", writer=PillowWriter(fps=10), dpi=100)
plt.close(fig)
print("H(1)=", H(1.0), "H(100)=", H(100.0))
