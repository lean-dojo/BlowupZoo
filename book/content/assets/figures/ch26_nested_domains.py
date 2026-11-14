"""The common domain of the finite states and the nested summation cutoffs
(NS paper, Lemma 9.7, Lemma 5.4 and (9.21); coordinates (3.2)).

In the (z, tau) half plane, tau = 1 - t, the self-similar variable q solves
q - z^2 q^(2h) = tau (equation (3.2) with eta eliminated), so the level sets of q are the curves
tau = c - z^2 c^(2h). Lemma 9.7 gives one threshold q_big for every finite state; in Lean it is
NavierStokes.SelectedCandidateConstruction.qbig = Q(firstBand) = 2^(-firstBand), with firstBand >= 4
(four_le_firstBand), so q_big <= 1/16, the value drawn. The cutoff chi(a_j q) of (9.21) equals one on
q <= 1/(2 a_j) and vanishes for q >= 1/a_j (NavierStokes.SmoothCutoffs.cutoff). The drawn scales
a_j = 2^j/q_big are schematic: Lemma 5.4 only requires a_(j+1) >= 2 a_j, and the scales it
selects grow far faster. The value h = 1/200 is illustrative.
"""
import numpy as np
import figstyle as fs

fs.setup()
h = 1 / 200
qbig = 1 / 16
fig, (ax, ax2) = fs.figure(4.4, ncols=2, gridspec_kw={"width_ratios": [1.35, 1], "wspace": 0.28})
z = np.linspace(-0.45, 0.45, 800)


def tau_of(c, z):
    return c - z ** 2 * c ** (2 * h)


cols = [fs.BLUE, fs.ORANGE, fs.GREEN, fs.VERMILION, fs.PURPLE]
t_big = np.clip(tau_of(qbig, z), 0, None)
ax.fill_between(z, 0, t_big, color=fs.SKY, alpha=0.18, lw=0)
ax.plot(z, tau_of(qbig, z), color=fs.INK, lw=1.6)
ax.text(0.0, qbig + 0.002, r"$q=q_{\mathrm{big}}=1/16$", ha="center", va="bottom", fontsize=10)
for j in range(1, 5):
    a = 2 ** j / qbig
    c = cols[(j - 1) % len(cols)]
    lo, hi = 1 / (2 * a), 1 / a
    ax.fill_between(z, np.clip(tau_of(lo, z), 0, None), np.clip(tau_of(hi, z), 0, None),
                    color=c, alpha=0.35, lw=0)
    ax.plot(z, tau_of(hi, z), color=c, lw=1.0)
    # Bands 1 and 2 are tall enough to hold their label; 3 and 4 get a leader to the right.
    if j <= 2:
        ax.text(0.0, (lo + hi) / 2, rf"$j={j}$", color=fs.INK, fontsize=10, ha="center",
                va="center")
    else:
        tc = 0.5 * (lo + hi)
        zc = 0.5 * (np.sqrt(max(lo - tc, 0) / lo ** (2 * h)) + np.sqrt((hi - tc) / hi ** (2 * h)))
        ax.annotate(rf"$j={j}$", xy=(zc, tc), xytext=(0.27, 0.016 if j == 3 else 0.006),
                    fontsize=10, color=fs.INK, ha="left", va="center",
                    arrowprops=dict(arrowstyle="-", color=c, lw=1.2, shrinkA=2, shrinkB=0))
ax.set_xlim(z[0], z[-1])
ax.set_ylim(0, 0.075)
ax.set_xlabel("$z$")
ax.set_ylabel(r"$\tau = 1-t$")
ax.set_title(r"(a) bands $1/(2a_j)\leq q\leq 1/a_j$ where $\chi(a_jq)$ switches", fontsize=10.5, loc="left")

x = np.linspace(0, 1.3, 600)
t = np.clip(x, 0, 1)
# Mathlib ContDiffBump value: smoothTransition((rOut - |x|)/(rOut - rIn)), rIn = 1/2, rOut = 1.
def glue(s):
    out = np.zeros_like(s)
    m = s > 0
    out[m] = np.exp(-1 / s[m])
    return out
def smooth_transition(s):
    return glue(s) / (glue(s) + glue(1 - s))
chi = smooth_transition((1 - np.abs(x)) / 0.5)
ax2.plot(x, chi, color=fs.BLUE)
ax2.axvspan(0.5, 1.0, color=fs.YELLOW, alpha=0.25, lw=0)
ax2.text(0.6, 0.12, "transition", ha="center", fontsize=10)
ax2.set_xlabel(r"$s = a_j q$")
ax2.set_ylabel(r"$\chi(s)$")
ax2.set_title(r"(b) the cutoff $\chi(s)$", fontsize=10.5, loc="left")
fs.save(fig, "ch26-nested-domains.png")
print("saved")
