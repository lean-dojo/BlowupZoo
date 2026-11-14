"""Dyadic bands of the auxiliary torus construction (NS paper, Section 6.1 and 6.2).

Panel (a) draws the squared partition of unity sum_l chi_l(q)^2 = 1 of Section 6.2, built as the
paper says: translates of one smooth bump in log2(q/Q), normalized by the square root of their
squared sum, so chi_l is supported where q/Q lies in [1/2, 2].

Panel (b) draws, at one fixed time tau = 1 - t, the pulse annulus Xa <= r^2/(2q) <= Xb in the
(z, r) half plane, coloured by which dyadic band chi_l(q(z, tau)) is active. q(z, tau) solves
q - z^2 q^(2h) = tau (equation (3.2) eliminated), computed here by Newton's method. The values
h = 1/200 and (Xa, Xb) = (1, 2) are illustrative; the paper only requires 0 < h < 1/100 and
fixes Xa < Xb in Theorem 4.6.
"""
import numpy as np
import figstyle as fs

fs.setup()
h = 1 / 200
D = 0.5 - h


def bump(s):
    out = np.zeros_like(s)
    m = np.abs(s) < 1
    out[m] = np.exp(-1 / (1 - s[m] ** 2))
    return out


def chi_sq(logq, ells):
    """chi_l(q)^2 for each l, with s = log2(q / 2^-l)."""
    raw = np.array([bump(logq + l) ** 2 for l in ells])
    tot = raw.sum(axis=0)
    return raw / np.where(tot > 0, tot, 1)


def q_of(z, tau):
    q = tau + np.abs(z) ** (1 / D)
    for _ in range(60):
        f = q - z ** 2 * q ** (2 * h) - tau
        fp = 1 - 2 * h * z ** 2 * q ** (2 * h - 1)
        q = np.maximum(q - f / fp, 1e-300)
    return q


fig, (ax1, ax2) = fs.figure(3.6, ncols=2, gridspec_kw={"width_ratios": [1, 1.25]})
ells = np.arange(10, 31)
logq = np.linspace(-26, -14, 3000)
w = chi_sq(logq, ells)
cols = [fs.BLUE, fs.ORANGE, fs.GREEN, fs.VERMILION, fs.PURPLE, fs.SKY]
for j, l in enumerate(range(15, 26)):
    k = list(ells).index(l)
    ax1.plot(logq, w[k], color=cols[j % len(cols)], lw=1.4)
    if 16 <= l <= 24:
        ax1.text(-l, 1.04, f"{l}", ha="center", fontsize=8, color=cols[j % len(cols)])
ax1.plot(logq, w.sum(axis=0), color=fs.INK, lw=1.0)
ax1.text(-20, 1.13, r"black line: $\sum_\ell\chi_\ell^2 = 1$", ha="center", fontsize=9, color=fs.INK)
ax1.set_xlim(-25, -15)
ax1.set_ylim(0, 1.22)
ax1.set_yticks([0, 0.2, 0.4, 0.6, 0.8, 1.0])
ax1.set_xlabel(r"$\log_2 q$")
ax1.set_ylabel(r"$\chi_\ell(q)^2$")
ax1.set_title(r"(a) squared dyadic partition, band $\ell$ on top", fontsize=10)

tau = 2.0 ** -20
Xa, Xb = 1.0, 2.0
zs = np.linspace(-4.0, 4.0, 1000) * np.sqrt(tau)
rs = np.linspace(0, 7.0, 900) * np.sqrt(tau)
Zg, Rg = np.meshgrid(zs, rs)
qg = q_of(Zg, tau)
Xg = Rg ** 2 / (2 * qg)
inside = (Xg >= Xa) & (Xg <= Xb)
wq = chi_sq(np.log2(qg), ells)
band = ells[np.argmax(wq, axis=0)]
img = np.ones(Zg.shape + (3,))
from matplotlib.colors import to_rgb
for j, l in enumerate(range(15, 26)):
    c = np.array(to_rgb(cols[j % len(cols)]))
    m = inside & (band == l)
    img[m] = 0.35 + 0.65 * c
ax2.imshow(img, origin="lower", aspect="auto",
           extent=[zs[0] / np.sqrt(tau), zs[-1] / np.sqrt(tau), 0, rs[-1] / np.sqrt(tau)])
ax2.grid(False)
for X, lab in [(Xa, r"$X=X_a$"), (Xb, r"$X=X_b$")]:
    r = np.sqrt(2 * q_of(zs, tau) * X)
    ax2.plot(zs / np.sqrt(tau), r / np.sqrt(tau), color=fs.INK, lw=1.0)
def edge_point(X, zval):
    zz = np.array([zval]) * np.sqrt(tau)
    return zval, float(np.sqrt(2 * q_of(zz, tau)[0] * X) / np.sqrt(tau))


arrow = dict(arrowstyle="-", color=fs.MUTED, lw=0.8)
ax2.annotate(r"outer edge $X=X_b$", edge_point(Xb, -1.9), (-1.2, 6.6), fontsize=9,
             ha="center", arrowprops=arrow)
ax2.annotate(r"inner edge $X=X_a$", edge_point(Xa, 1.6), (2.4, 0.7), fontsize=9,
             ha="center", arrowprops=arrow)
for j, l in enumerate(range(15, 26)):
    m = inside & (band == l) & (Zg > 0)
    if m.sum() > 50:
        zc = Zg[m].mean() / np.sqrt(tau); rc = Rg[m].mean() / np.sqrt(tau)
        ax2.text(zc, rc, f"{l}", ha="center", va="center", fontsize=9, color=fs.INK)
ax2.set_xlabel(r"$z/\sqrt{\tau}$")
ax2.set_ylabel(r"$r/\sqrt{\tau}$")
ax2.set_title(r"(b) annulus at $\tau = 2^{-20}$, dominant band $\ell$", fontsize=10)
fs.save(fig, "ch23-dyadic-bands.png")
print("saved")
