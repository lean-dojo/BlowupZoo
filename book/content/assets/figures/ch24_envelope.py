"""The pulse equation and its Gaussian envelope (NS paper, (7.10) to (7.16), (7.21), (7.22)).

Illustrative background from ch24_common (F0 = 1, g0 = (-3, 1), u* = 1, eps k^2 = 1, L_s = 60).
Panel (a): the reference growth lambda(v) = lambda0 / sqrt(1 + s^2) of (7.10), the reference
damping d_ref = eps k^2 B_s^2 (1 + s^2) of (7.11), and a_net = lambda - d_ref, which vanishes at
s = u*, that is at v = L_s/2. Panel (b): the envelope P(v) of (7.12), the three dimensional
homogeneous solution of t' = A_Phi t - d t (Lemma 7.4) solved numerically, and its radial
coordinate x. Panel (c): the ratio y/x of Lemma 7.4 against c0 sqrt(1 + s^2) of (7.21).
The Lean envelope is NavierStokes.GaussianEnvelope.envelope, the net rate
NavierStokes.PulseGrowth.netGrowth, and the bounds NavierStokes.GaussianEnvelope.reference_gaussian_bounds.
"""
import numpy as np
import figstyle as fs
import ch24_common as C

fs.setup()
C.larger_text()
v = np.linspace(0, C.Ls, 601)
lp = C.logP(v)
t = C.pulse(+1, v)
x = np.array([C.xy(t[i], v[i], +1)[0] for i in range(len(v))])
y = np.array([C.xy(t[i], v[i], +1)[1] for i in range(len(v))])
s = C.s_of(v, +1)

# energy identity (7.22): (1/2) d|t|^2/dv = -g . t_r (t_theta, t_z) - eps k^2 |n|^2 |t|^2
n2 = np.array([C.n_phi(w, +1) @ C.n_phi(w, +1) for w in v])
lhs = 0.5 * np.gradient(np.sum(t * t, axis=1), v)
rhs = -(t[:, 0] * (t[:, 1:] @ C.g0)) - C.epsk2 * n2 * np.sum(t * t, axis=1)
rel = np.max(np.abs(lhs - rhs)[5:-5] / np.max(np.abs(rhs)))

fig, (a1, a2, a3) = fs.figure(4.0, ncols=3)
a1.plot(v, C.lam(v), color=fs.BLUE, label=r"$\lambda$")
a1.plot(v, C.dref(v), color=fs.VERMILION, label=r"$d_{\mathrm{ref}}$")
a1.plot(v, C.lam(v) - C.dref(v), color=fs.INK, label=r"$a_{\mathrm{net}}$")
a1.axhline(0, color=fs.MUTED, lw=0.8)
a1.axvline(C.Ls / 2, color=fs.MUTED, lw=0.8)
a1.set_xlabel(r"pulse coordinate $v$")
a1.set_title("(a) growth and damping")
a1.legend(loc="lower left")

a2.semilogy(v, np.exp(lp), color=fs.INK, lw=2.4, label=r"$P(v)$")
a2.semilogy(v, np.abs(x), color=fs.ORANGE, lw=1.3, label=r"$x(v)$, solved")
a2.semilogy(v, np.linalg.norm(t, axis=1), color=fs.SKY, lw=1.0, label=r"$|t(v)|$, solved")
a2.set_xlabel(r"$v$")
a2.set_title(r"(b) envelope and pulse")
a2.legend(loc="lower center", borderaxespad=0.2)

a3.plot(v, y / x, color=fs.ORANGE, label=r"$y/x$, solved")
a3.plot(v, C.c0 * np.sqrt(1 + s ** 2), color=fs.INK, lw=1.0, label=r"$c_0\sqrt{1+s^2}$")
a3.set_xlabel(r"$v$")
a3.set_title(r"(c) the ratio $y/x$")
a3.legend(loc="upper right")
a2.set_xlabel(r"pulse coordinate $v$")
a3.set_xlabel(r"pulse coordinate $v$")
fig.tight_layout()
fs.save(fig, "ch24-envelope.png")
i = np.argmin(np.abs(v - C.Ls / 2))
print(f"lam0={C.lam0:.4f} c0={C.c0:.4f} Bs={C.Bs:.4f} Ac={C.Ac:.4f}")
print(f"P(0)={np.exp(lp[0]):.3e} P(Ls)={np.exp(lp[-1]):.3e} x(Ls/2)={x[i]:.4f} x(0)={x[0]:.3e} x(Ls)={x[-1]:.3e}")
print(f"max |x/P - 1| = {np.max(np.abs(x/np.exp(lp)-1)):.3f}; y/x at mid {y[i]/x[i]:.4f} vs {C.c0*np.sqrt(1+s[i]**2):.4f}")
print(f"energy identity relative error {rel:.2e}")
