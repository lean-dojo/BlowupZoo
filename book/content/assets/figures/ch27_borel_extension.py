"""The Taylor-Borel extension of Lemma 10.3 (NS paper, (10.11), (10.12)), in the one-variable form
NavierStokes.BorelExtension proves.

The jets are a_j = (j!)^2, so the Taylor series sum a_j s^j / j! = sum j! s^j diverges for every
s != 0. The summands are term b_j j a_j (s) = chi0(b_j s) s^j / j! a_j with chi0 the cutoff
NavierStokes.SmoothCutoffs.cutoff (a Mathlib ContDiffBump, radii 1/2 and 1).

The scales follow the Lean definitions:
  templateBound j k  = a bound for sup |d^k/ds^k (chi0(s) s^j / j!)| a_j,
  boundSum j        = sum over k < j of templateBound j k,
  localScale j      = an integer > 2^j boundSum j,
  scale j           = doubling envelope: b_0 = max 1 localScale_0, b_{j+1} = max(localScale_{j+1}, 2 b_j).
Lean only needs some bound. Here we use the Leibniz bound
  templateBound j k = a_j sum_{i <= k} C(k, i) S_i / (j - k + i)!,
with S_i = sup |chi0^(i)| computed with mpmath on a grid of the transition layer.

Panel (a): log10 of the bound (b_j^k / b_j^j) templateBound j k of norm_iteratedDeriv_term_le for
k = 0..3 and j > k, against 2^(-j). For k < j it sits below 2^(-j) (term_derivative_tail_bound), so
every differentiated series is dominated by a geometric one. Panel (b): log10 of localScale and of b_j.
Output: ch27-borel-extension.png.
"""
import math
import numpy as np
import mpmath as mp
import figstyle as fs

fs.setup()
mp.mp.dps = 40
JMAX = 10


def g(s):
    return mp.e ** (-1 / s) if s > 0 else mp.mpf(0)


def T(s):
    return g(s) / (g(s) + g(1 - s))


# chi0(x) = T(2 (1 - |x|)) on 1/2 <= |x| <= 1, so sup |chi0^(i)| = 2^i sup |T^(i)|.
S = [1.0]
grid = mp.linspace(mp.mpf("0.005"), mp.mpf("0.995"), 397)
for i in range(1, JMAX + 1):
    S.append(float(max(abs(mp.diff(T, s, i)) for s in grid)) * 2 ** i)

a = [float(math.factorial(j)) ** 2 for j in range(JMAX + 1)]


def template_bound(j, k):
    return a[j] * sum(math.comb(k, i) * S[i] / math.factorial(j - k + i) for i in range(k + 1))


bound_sum = [sum(template_bound(j, k) for k in range(j)) for j in range(JMAX + 1)]
local = [math.floor(2 ** j * bound_sum[j]) + 1 for j in range(JMAX + 1)]
b = [max(1, local[0])]
for j in range(1, JMAX + 1):
    b.append(max(local[j], 2 * b[-1]))


def chi0(x):
    x = np.abs(x)
    out = np.where(x <= 0.5, 1.0, 0.0)
    m = (x > 0.5) & (x < 1)
    s = 2 * (1 - x[m])
    gs = np.exp(-1 / s)
    g1 = np.exp(-1 / np.clip(1 - s, 1e-300, None))
    g1[s >= 1] = 0
    out[m] = gs / (gs + g1)
    return out


fig, (ax, ax2) = fs.figure(3.9, ncols=2, gridspec_kw={"wspace": 0.3})
js = np.arange(JMAX + 1)
for k, c in zip(range(4), [fs.BLUE, fs.GREEN, fs.VERMILION, fs.PURPLE]):
    jj = [j for j in js if j > k]
    ys = [(k - j) * math.log10(b[j]) + math.log10(template_bound(j, k)) for j in jj]
    ax.plot(jj, ys, "o-", color=c, ms=3.5, label=rf"$k={k}$")
ax.plot(js, -js * math.log10(2), "--", color=fs.MUTED, label=r"$2^{-j}$")
ax.set_xlabel("$j$")
ax.set_ylabel(r"$\log_{10}$ of the bound (10.12)")
ax.legend(loc="lower left", fontsize=9)
ax.set_title(r"(a) $\sup|\partial_s^k\,$term$_j| \leq b_j^{k-j}\,$templateBound$_{j,k}$", fontsize=10)

ax2.plot(js, [math.log10(x) for x in local], "o", color=fs.ORANGE, label="localScale $j$ (need)")
ax2.plot(js, [math.log10(x) for x in b], "-", color=fs.BLUE, label="scale $b_j$ (doubling envelope)")
ax2.set_xlabel("$j$")
ax2.set_ylabel(r"$\log_{10}$ of the scale")
ax2.legend(loc="upper left", fontsize=9)
ax2.set_title(r"(b) the scales $b_j$", fontsize=10)
fs.save(fig, "ch27-borel-extension.png")
print("S", ["%.3g" % x for x in S])
print("b", b[:8])
print("log10 b", ["%.2f" % math.log10(x) for x in b])
