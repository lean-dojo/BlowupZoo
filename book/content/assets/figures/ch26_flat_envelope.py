"""How summation with shrinking cutoffs turns finite residual orders into flatness
(NS paper, Lemma 5.4 applied in Proposition 9.9, estimates (5.37), (9.18), (9.20)).

The finite state after J cycles has residual bounded by C_J q^(h sigma_J), sigma_J = 1/5 + J/10
(Lemma 9.8, (9.18), with the derivative loss K_m dropped, i.e. m = 0). Lemma 5.4 chooses cutoff
scales a_J with a_(J+1) >= 2 a_J and C_J q^(g_J/2) <= 2^(-J) for q <= 1/a_J, g_J = hJ/10 (5.37).
On the window 1/(2 a_(J+1)) < q <= 1/(2 a_J) the summed field agrees with the J-th partial sum
up to a tail, so its residual is bounded there by the J-th line. In coordinates
L = log2(1/q) each bound is a straight line; the envelope bends below every line q^N through
the origin, which is the statement |R(u_loc)| = O(q^N) for every N in (9.20).

The stage constants C_J = J! and the value h = 1/200 are illustrative: the lemma only needs
C_J finite for each J and 0 < h < 1/100. Output: ch26-flat-envelope.gif and the key frame
ch26-flat-envelope.png.
"""
import math
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
import figstyle as fs

fs.setup()
h = 1 / 200
Jmax = 20000
J = np.arange(1, Jmax + 1)
sigma = 0.2 + J / 10
g = h * J / 10
logC = np.array([math.lgamma(j + 1) / math.log(2) for j in J])  # log2 J!
# scales: log2 a_J = max(1 + log2 a_(J-1), 2 (log2 C_J + J) / g_J)
loga = np.zeros(Jmax)
prev = 0.0
for i in range(Jmax):
    need = 2 * (logC[i] + J[i]) / g[i]
    loga[i] = max(prev + 1, need)
    prev = loga[i]
Lwin = loga + 1          # L = log2(1/q) at q = 1/(2 a_J)
# The plot runs a little past the start of the last window, so the window of stage Jmax shows.
Lmax = 1.06 * Lwin[-1]


def envelope(upto):
    xs, ys = [], []
    for i in range(upto):
        L0 = Lwin[i]
        L1 = Lwin[i + 1] if i + 1 < Jmax else Lmax
        L1 = min(L1, Lmax)
        if L0 >= Lmax:
            break
        x = np.linspace(L0, L1, 8)
        xs.append(x)
        ys.append(logC[i] - h * sigma[i] * x)
    return np.concatenate(xs), np.concatenate(ys)


_x, _y = envelope(Jmax)
YMIN = 1.05 * _y.min()
frames_J = np.unique(np.round(np.geomspace(1, Jmax, 60)).astype(int))


def draw(ax, Jc, dpi_small=False):
    ax.clear()
    Ls = np.linspace(0, Lmax, 400)
    for N, ls in [(1, ":"), (2, "--"), (4, "-.")]:
        ax.plot(Ls / 1e3, -N * Ls / 1e3, color=fs.MUTED, lw=1.0, ls=ls)
        # Label just outside the right end of each reference line, off the data.
        ax.text(Lmax / 1e3 * 1.01, -N * Lmax / 1e3, rf"$q^{{{N:g}}}$", ha="left",
                va="center", fontsize=10, color=fs.INK, clip_on=False)
    i = Jc - 1
    ax.plot(Ls / 1e3, (logC[i] - h * sigma[i] * Ls) / 1e3, color=fs.ORANGE, lw=1.2,
            label=rf"stage bound $C_J q^{{h\sigma_J}}$, $J={Jc}$")
    x, y = envelope(Jc)
    ax.plot(x / 1e3, y / 1e3, color=fs.BLUE, lw=2.4, label="residual of the summed field")
    L0 = Lwin[i]
    L1 = Lwin[i + 1] if i + 1 < Jmax else Lmax
    if L0 < Lmax:
        ax.axvspan(L0 / 1e3, min(L1, Lmax) / 1e3, color=fs.SKY, alpha=0.25, lw=0)
        # Most windows are far narrower than a pixel; a line marks where the window starts.
        ax.axvline(L0 / 1e3, color=fs.SKY, lw=1.2)
    ax.set_xlim(0, Lmax / 1e3)
    ax.set_ylim(YMIN / 1e3, 5)
    ax.set_xlabel(r"$\log_2(1/q)$, thousands")
    ax.set_ylabel(r"$\log_2$ of residual bound, thousands")
    ax.legend(loc="lower left", fontsize=10)
    ax.set_title(rf"stage $J={Jc}$: window starts at $\log_2(1/q)={L0/1e3:.1f}$ thousand,"
                 rf" slope $h\sigma_J={h*sigma[i]:.3f}$", fontsize=10.5)


fig, ax = fs.figure(4.6)
draw(ax, frames_J[-1])
fs.save(fig, "ch26-flat-envelope.png")

fig, ax = plt.subplots(figsize=(7.2, 4.0), dpi=100)
fig.subplots_adjust(left=0.11, right=0.94, top=0.91, bottom=0.13)
anim = FuncAnimation(fig, lambda k: draw(ax, frames_J[k]), frames=len(frames_J))
fs.check_no_dashes(fig)
anim.save(fs.ASSETS / "ch26-flat-envelope.gif", writer=PillowWriter(fps=8), dpi=100)
plt.close(fig)
print(len(frames_J), "frames; last window", Lwin[-1], "slope", h * sigma[-1])
