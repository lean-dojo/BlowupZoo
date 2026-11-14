"""Two pulses whose averaged momentum flux is the prescribed stress (NS paper, (7.23) to (7.29)).

Illustrative background from ch24_common (F0 = 1, g0 = (-3, 1), u* = 1, eps k^2 = 1, L_s = 60).
For sigma = +, - we solve the homogeneous pulse t^h_sigma of Lemma 7.4 and form
b_sigma = chi_g(xi_g) psi(v) t^h_sigma cos(k Phi_sigma) on two disjoint rectangles of a band
torus (half side r0 = 0.1, c_i = 2 r0 / L_s, as in (6.11)). The column H_sigma = C(b_sigma) is
computed twice: from the one dimensional formula (7.27), and by brute quadrature of the double
average <<w_r w_tan>_theta>_Y of (7.23) on a 1200 x 1200 torus grid and 16 angles. For a target
T in the cone (7.1) we solve y = H^(-1) T, set a_sigma = sqrt(y_sigma), and check
C(a_+ b_+ + a_- b_-) = T by the brute quadrature. Panel (a) shows where along the pulse the
column integrand of (7.27) sits, in the (N, K) frame; panel (b) the columns, the cone and the solve.
Lean: NavierStokes.SmoothCovariance.reconstruct_amplitudes, NavierStokes.PartitionedCovariance.Pulse.wave_covariance.
"""
import numpy as np
import figstyle as fs
import ch24_common as C

fs.setup()
C.larger_text()
bg = np.sqrt(2) - 1
vr = np.array([1.0, -bg])
vt = np.array([bg, 1.0])
det = abs(vr[0] * vt[1] - vr[1] * vt[0])
r0 = 0.1
ci = 2 * r0 / C.Ls
centers = {+1: np.array([0.27, 0.3]), -1: np.array([0.73, 0.68])}


def plateau(x):
    """Smooth cutoff: 1 for |x| <= 0.6, 0 for |x| >= 1."""
    x = np.abs(x)
    out = np.ones_like(x)
    m = (x > 0.6) & (x < 1)
    u = (x[m] - 0.6) / 0.4
    f = lambda z: np.where(z > 0, np.exp(-1 / np.maximum(z, 1e-300)), 0.0)
    out[m] = f(1 - u) / (f(1 - u) + f(u))
    out[x >= 1] = 0
    return out


vgrid = np.linspace(0, C.Ls, 3001)
pulses = {sg: C.pulse(sg, vgrid) for sg in (+1, -1)}
psi = lambda v: plateau((v - C.Ls / 2) / (C.Ls / 2))
chi = lambda xi: plateau(xi / r0)

# (7.27): H_sigma = |det|/2 (int chi^2 dxi) c_i int psi^2 x t_tan dv, with x = t_r
xi_line = np.linspace(-r0, r0, 4001)
chi2 = np.trapezoid(chi(xi_line) ** 2, xi_line)
H1 = np.zeros((2, 2))
h = {}
for j, sg in enumerate((+1, -1)):
    t = pulses[sg]
    w = psi(vgrid) ** 2 * t[:, 0]
    H1[:, j] = det / 2 * chi2 * ci * np.trapezoid(w[:, None] * t[:, 1:], vgrid, axis=0)
    h[sg] = det / 2 * chi2 * ci * np.trapezoid(w * t[:, 0], vgrid)

# brute quadrature of (7.23) on the band torus
n = 1200
g = (np.arange(n) + 0.5) / n
Y1, Y2 = np.meshgrid(g, g, indexing="ij")
Minv = np.linalg.inv(np.column_stack([vr, vt]))
thetas = 2 * np.pi * np.arange(16) / 16
kp = 3


def fields(sg):
    d = np.stack([Y1 - centers[sg][0], Y2 - centers[sg][1]], axis=-1)
    d -= np.round(d)
    xe = d @ Minv.T
    xi, eta = xe[..., 0], xe[..., 1]
    inside = (np.abs(xi) < r0) & (np.abs(eta) < r0)
    v = np.clip((eta + r0) / ci, 0, C.Ls)
    t = np.stack([np.interp(v, vgrid, pulses[sg][:, c]) for c in range(3)], axis=-1)
    amp = np.where(inside, chi(xi) * psi(v), 0.0)
    return amp[..., None] * t, 40.0 * v


def brute(a):
    acc = np.zeros(2)
    parts = [fields(sg) for sg in (+1, -1)]
    for th in thetas:
        w = sum(a[j] * parts[j][0] * np.cos(kp * th + parts[j][1])[..., None] for j in range(2))
        acc += np.mean(w[..., 0:1] * w[..., 1:], axis=(0, 1))
    return acc / len(thetas)


H2 = np.column_stack([brute([1.0, 0.0]), brute([0.0, 1.0])])
TN, TK = -1.0, 0.45
T = (TN * C.N + TK * C.Kt) * 1e-2
y = np.linalg.solve(H1, T)
a = np.sqrt(y)
CT = brute(a)
lead = {sg: h[sg] * (-C.Ac * C.N - sg * C.ustar * C.Kt) for sg in (+1, -1)}
print("H by (7.27):\n", H1, "\nH by brute quadrature:\n", H2)
print("relative column mismatch", np.linalg.norm(H1 - H2) / np.linalg.norm(H1))
print("leading-order columns (7.28):", lead[1], lead[-1])
print("y =", y, " a =", a)
print("target T =", T, " brute C(W) =", CT, " rel err", np.linalg.norm(CT - T) / np.linalg.norm(T))

to_NK = lambda w: np.array([w @ C.N, w @ C.Kt])
fig, (a1, a2) = fs.figure(4.4, ncols=2, gridspec_kw=dict(width_ratios=[1.25, 1]))
# The N parts of the two phases nearly coincide, so the sigma = + curve is drawn wide and the
# sigma = - curve narrow on top of it; both stay visible.
for sg, col, lab, lwN in ((+1, fs.BLUE, "+", 4.2), (-1, fs.ORANGE, "-", 1.6)):
    t = pulses[sg]
    w = psi(vgrid) ** 2 * t[:, 0]
    dens = w[:, None] * t[:, 1:]
    a1.plot(vgrid, dens @ C.N / h[sg] * det / 2 * chi2 * ci, color=col, lw=lwN,
            label=rf"$\sigma={lab}$, $N$ part")
    a1.plot(vgrid, dens @ C.Kt / h[sg] * det / 2 * chi2 * ci, color=col, lw=1.3, alpha=0.6,
            label=rf"$\sigma={lab}$, $K$ part")
a1.axhline(0, color=fs.MUTED, lw=0.8)
a1.set_xlabel(r"pulse coordinate $v$")
a1.set_title(r"(a) integrand $\psi^2 x\, t_{\tan}/h_\sigma$")
a1.set_xlim(10, 50)
a1.legend(loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=2, fontsize=11)

cols = {sg: to_NK(H1[:, j]) for j, sg in enumerate((+1, -1))}
sc = 1.2 / max(np.linalg.norm(c) for c in cols.values())
slope = C.ustar / C.Ac
xs = np.array([0, -1.6])
a2.fill_between(xs, slope * xs, -slope * xs, color=fs.GREEN, alpha=0.12, lw=0)
a2.plot(xs, slope * xs, color=fs.GREEN, lw=1.0)
a2.plot(xs, -slope * xs, color=fs.GREEN, lw=1.0)
a2.text(-1.55, -0.12, "cone", color=fs.GREEN, fontsize=11)
for sg, col in ((+1, fs.BLUE), (-1, fs.ORANGE)):
    c = cols[sg] * sc
    a2.annotate("", xy=c, xytext=(0, 0), arrowprops=dict(arrowstyle="-|>", color=col, lw=2))
    # label outside the cone, beside the middle of the arrow, clear of the edge and the solve lines
    nrm = np.array([-c[1], c[0]]) * sg / np.linalg.norm(c)
    a2.text(*(0.5 * c + 0.2 * nrm), rf"$H_{{{'+' if sg > 0 else '-'}}}$", color=col,
            fontsize=13, ha="center", va="center")
Tn = to_NK(T) / np.linalg.norm(T)
p1 = y[0] * to_NK(H1[:, 0]) / np.linalg.norm(T)
p2 = y[1] * to_NK(H1[:, 1]) / np.linalg.norm(T)
a2.plot([0, p1[0], Tn[0], p2[0], 0], [0, p1[1], Tn[1], p2[1], 0], color=fs.MUTED, lw=0.9)
a2.plot(*Tn, "s", color=fs.INK, ms=7, label=r"target $T$")
cn = to_NK(CT) / np.linalg.norm(T)
a2.plot(*cn, "o", mfc="none", mec=fs.VERMILION, ms=13, mew=1.6, label=r"quadrature of $C(W)$")
a2.set_xlim(-1.6, 0.2)
a2.set_ylim(-1.3, 1.3)
a2.set_aspect("equal")
a2.set_xlabel(r"$T\cdot N$")
a2.set_ylabel(r"$T\cdot K$")
a2.set_title("(b) columns, cone, target")
a2.legend(fontsize=11, loc="upper center", bbox_to_anchor=(0.5, -0.2), ncol=1)
fig.tight_layout()
fs.save(fig, "ch24-covariance.png")
