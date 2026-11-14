"""Small divisors of the torus directions (NS paper, equation (6.7)).

For every nonzero n in Z^2 the paper proves |v_r . n|, |v_t . n| >= c/(1 + |n|), with
v_r = (1, -b_g), v_t = (b_g, 1), b_g = sqrt(2) - 1. The Lean statements are
NavierStokes.DiophantineGraph.radial_reciprocal_bound and time_reciprocal_bound, which give
|1/(v . n)| <= 6(1 + |n|), that is c = 1/6.

Panel (a) plots (1 + |n|)|v_r . n| for every n with |n| <= 200 and the value below 3; the
record lows are the convergents of b_g. Panel (b) plots the algebraic norm p^2 - 2q^2 of the
quadratic integer v_r . n = p + q sqrt 2, which is a nonzero integer; this is the whole proof.
"""
import numpy as np
import figstyle as fs

fs.setup()
bg = np.sqrt(2) - 1
N = 200
m, n = np.meshgrid(np.arange(-N, N + 1), np.arange(-N, N + 1), indexing="ij")
m, n = m.ravel(), n.ravel()
L = np.hypot(m, n)
keep = (L > 0) & (L <= N)
m, n, L = m[keep], n[keep], L[keep]
radial = m - bg * n            # radialSymbol m n = (m + n) - n sqrt 2
time = n + bg * m              # timeSymbol m n = (n - m) + m sqrt 2
wr = (1 + L) * np.abs(radial)
wt = (1 + L) * np.abs(time)

fig, (ax1, ax2) = fs.figure(3.9, ncols=2)
sel = wr < 3
ax1.scatter(L[sel], wr[sel], s=9, color=fs.BLUE, alpha=0.8, lw=0, label=r"$(1+|n|)\,|v_r\cdot n|$ (same set for $v_t$)")
assert np.allclose(np.sort(wr), np.sort(wt))   # v_t . (m, n) = v_r . (n, -m): same values
ax1.axhline(1 / 6, color=fs.VERMILION, lw=1.4)
ax1.text(125, 0.21, r"Lean constant $1/6$", color=fs.VERMILION, fontsize=9, ha="center")
# convergents p/q of b_g = 0.41421...: n = (p, q) makes m - b_g n small
conv = [(1, 2), (2, 5), (5, 12), (12, 29), (29, 70), (70, 169)]
for p, q in conv[2:]:
    Lc = np.hypot(p, q)
    val = (1 + Lc) * abs(p - bg * q)
    ax1.plot(Lc, val, "o", mfc="none", mec=fs.INK, ms=6)
    dy, va = (-9, "top") if p == 5 else (8, "baseline")
    ax1.annotate(f"({p},{q})", (Lc, val), textcoords="offset points", xytext=(0, dy),
                 ha="center", va=va, fontsize=8.5, color=fs.MUTED)
ax1.set_xlim(0, N)
ax1.set_ylim(0, 3)
ax1.set_yticks([1/6, 0.5, 1, 1.5, 2, 2.5, 3], ["1/6", "0.5", "1", "1.5", "2", "2.5", "3"])
ax1.set_xlabel(r"$|n|$")
ax1.set_title(r"(a) weighted small divisors, $|n|\leq 200$")
ax1.legend(loc="upper right", markerscale=1.6)

p = m + n                     # radialSymbol = p + q sqrt 2 with p = m + n, q = -n
q = -n
normv = p ** 2 - 2 * q ** 2
sel = L <= 60
ax2.scatter(L[sel], np.abs(normv[sel]), s=4, color=fs.BLUE, alpha=0.35, lw=0)
ax2.set_yscale("log")
ax2.axhline(1, color=fs.VERMILION, lw=1.4, zorder=0)
ax2.text(30, 0.62, r"$|p^2-2q^2|\geq 1$", color=fs.VERMILION, fontsize=9, ha="center")
ax2.set_ylim(0.4, 1e4)
ax2.set_xlim(0, 60)
ax2.set_xlabel(r"$|n|$")
ax2.set_title(r"(b) norm of $v_r\cdot n = p+q\sqrt{2}$")
fig.tight_layout()
fs.save(fig, "ch23-diophantine.png")
print("min weighted radial", wr.min(), "min weighted time", wt.min(), "min |norm|", np.abs(normv).min())
