"""Corollary 10.6 as Lean builds it (NS paper, Section 10.5; NavierStokes.PeriodicPaper and
NavierStokesR3.ParabolicScaling).

Panel (a): a slice x2 = 0 of the periodized compressed swirl |U_theta|. The whole-space field is a
model profile u_theta = chi(16 r^2) chi(4 z) r (r^2 + 2 tau)^(-A - 1/2), with the Lean cutoffs of
NavierStokes.SpatialLocalization.spatialCutoff; it has the right support and the peak size tau^(-A)
at r ~ sqrt(2 tau), but it is not the constructed field. Compression by l (here l = 5/4) gives
l u(clock l t, l x), supported in |x_i| <= 1/(4 l) <= 1/4 (exists_compression_scale), and
periodize sums the integer translates. The fundamental cube |x_i| < 1/2 and the cube |x_i| <= 1/4
are outlined. The dots mark the growth points x = l^(-1) (sqrt(2 tau), 0, 0) + k.

Panel (b): the clock t -> clock l t = l^2 (t - 1) + 1. It fixes the singular time one and sends the
compressed start 1 - l^(-2) to the original time zero; before that the compressed velocity is zero
(zeroBefore). The time support [0, 2] of the force (CandidateFromLimits.force_zero_from) becomes
[1 - l^(-2), 1 + l^(-2)].
Output: ch27-torus.png.
"""
import numpy as np
import figstyle as fs

fs.setup()
h = 1 / 200
A = 0.5 + h
l = 1.25
tau = 2e-3        # original-time distance to one
TAU_C = tau / l ** 2  # compressed-time distance to one


def glue(s):
    s = np.asarray(s, dtype=float)
    out = np.zeros_like(s)
    m = s > 0
    out[m] = np.exp(-1 / s[m])
    return out


def chi(x):
    s = (1 - np.abs(x)) / 0.5
    return glue(s) / (glue(s) + glue(1 - s))


def swirl(x1, x3):
    r = np.abs(x1)
    return chi(16 * r ** 2) * chi(4 * x3) * r * (r ** 2 + 2 * tau) ** (-A - 0.5)


n = 900
xs = np.linspace(-1.5, 1.5, n)
X1, X3 = np.meshgrid(xs, xs)
U = np.zeros_like(X1)
for k1 in (-2, -1, 0, 1, 2):
    for k3 in (-2, -1, 0, 1, 2):
        U += l * swirl(l * (X1 + k1), l * (X3 + k3))

fig, (ax, ax2) = fs.figure(4.6, ncols=2, gridspec_kw={"width_ratios": [1.15, 1], "wspace": 0.3})
im = ax.imshow(np.log10(1 + U), origin="lower", extent=[xs[0], xs[-1], xs[0], xs[-1]],
               cmap="Blues", aspect="equal")
ax.grid(False)
for c, w, style, lab in [(fs.INK, 0.5, "-", r"$|x_i|<1/2$"), (fs.ORANGE, 0.25, "--", r"$|x_i|\leq 1/4$")]:
    for k1 in (-1, 0, 1):
        for k3 in (-1, 0, 1):
            ax.plot([k1 - w, k1 + w, k1 + w, k1 - w, k1 - w], [k3 - w, k3 - w, k3 + w, k3 + w, k3 - w],
                    color=c, lw=0.8 if c == fs.INK else 0.9, ls=style,
                    label=lab if (k1, k3) == (0, 0) else None)
            ax.plot([k1 + np.sqrt(2 * tau) / l], [k3], "o", color=fs.VERMILION, ms=3)
ax.set_xlim(-1.5, 1.5)
ax.set_ylim(-1.5, 1.5)
ax.set_xlabel("$x_1$")
ax.set_ylabel("$x_3$")
ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.15), ncol=2, fontsize=9)
ax.set_title(rf"(a) $\log_{{10}}(1+|U_\theta|)$ on $x_2=0$, $l={l}$", fontsize=10)

t = np.linspace(-0.2, 1.75, 400)
clk = l ** 2 * (t - 1) + 1
ax2.plot(t, clk, color=fs.BLUE, label=r"clock $l^2(t-1)+1$")
t0 = 1 - l ** -2
ax2.axvspan(t.min(), t0, color=fs.LINE, alpha=0.5, label="compressed flow at rest")
ax2.axvspan(t0, 1 + l ** -2, ymin=0, ymax=0.05, color=fs.GREEN, alpha=0.8, label="force time support")
ax2.axhline(1, color=fs.MUTED, lw=0.8, ls=":")
ax2.axvline(1, color=fs.MUTED, lw=0.8, ls=":")
ax2.plot([t0], [0], "o", color=fs.BLUE)
ax2.plot([1], [1], "o", color=fs.VERMILION)
ax2.text(t0 + 0.05, -0.2, rf"$t=1-l^{{-2}}={t0:.2f}$", fontsize=9, va="top")
ax2.text(0.95, 1.1, "singular time\nstays at 1", fontsize=9, color=fs.VERMILION, ha="right",
         va="bottom")
ax2.set_xlabel(r"compressed time $t$")
ax2.set_ylabel(r"original time $l^2(t-1)+1$")
ax2.set_xlim(t.min(), t.max())
ax2.set_ylim(-0.7, 2.6)
ax2.legend(loc="upper left", fontsize=9, facecolor="white", frameon=True, edgecolor="none",
           framealpha=1)
ax2.set_title("(b) the parabolic clock", fontsize=10)
fs.save(fig, "ch27-torus.png")
print("t0", t0, "1+l^-2", 1 + l ** -2, "peak", U.max(), "tau^-A l", l * tau ** -A)
