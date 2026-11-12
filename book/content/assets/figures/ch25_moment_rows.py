"""The five row moment correction (NS paper, (8.24), (8.25), Lemma 8.7).

Illustrative patch from ch25_common: lambda = 0.3, a = 1, G = 0, V = x^(-1-2 lambda), three
geometric copies eta_j of one bump (a_j = e^(jd), d = 0.35). Panel (a): the bumps and the
background V. Panel (b): the increments (Delta v, gamma_d) that answer each unit target
P, J_theta, J_z. Panel (c): for a random target, the five integrals of (8.25) computed by
quadrature from the increments, against their required values.
Lean: NavierStokes.FiveRowRank.five_rows, NavierStokes.LocalizedMomentRepair.matrix_det_ne_zero
(Lean uses equal separated cells rather than the dilated copies drawn here).
"""
import numpy as np
import figstyle as fs
import ch25_common as C

fs.setup()
fig, (a1, a2, a3) = fs.figure(3.7, ncols=3)
for j, col in enumerate((fs.BLUE, fs.ORANGE, fs.GREEN)):
    a1.fill_between(C.x, 0, C.bumps[j] / C.bumps[j].max(), color=col, alpha=0.35, lw=0)
    a1.plot(C.x, C.bumps[j] / C.bumps[j].max(), color=col, lw=1.2, label=rf"$\eta_{j}$")
a1.plot(C.x, C.V, color=fs.INK, lw=1.4, label=r"$V=a\,x^{-1-2\lambda}$")
a1.set_xlim(0.95, 2.8)
a1.set_ylim(0, 1.6)
a1.set_xlabel(r"$x=r/\sqrt{q}$")
a1.set_ylabel("bumps scaled to height 1")
a1.set_title(r"(a) bumps on the patch, $\lambda=0.3$")
a1.legend(fontsize=8.5, loc="upper right", ncol=2)

# G = 0 splits the rows: P and J_z move only Delta v, J_theta moves only gamma_d
for tg, which, col, lab in (((1, 0, 0), 0, fs.BLUE, r"$\Delta v$ for $\mathcal{P}=1$"),
                            ((0, 0, 1), 0, fs.GREEN, r"$\Delta v$ for $\mathcal{J}_z=1$"),
                            ((0, 1, 0), 1, fs.ORANGE, r"$\gamma_d$ for $\mathcal{J}_\theta=1$")):
    prof = C.solve(*tg)
    assert np.max(np.abs(prof[1 - which])) < 1e-9
    a2.plot(C.x, prof[which], color=col, lw=1.6, label=lab)
a2.axhline(0, color=fs.MUTED, lw=0.7)
a2.set_xlim(0.95, 2.8)
a2.set_xlabel(r"$x$")
a2.set_ylabel("increment")
a2.set_title("(b) response to unit targets")
a2.legend(fontsize=8.5, loc="lower right")

rng = np.random.default_rng(3)
P, Jt, Jz = rng.normal(size=3)
dv, gd = C.solve(P, Jt, Jz)
got = C.five_rows(dv, gd)
want = np.array([0, 0, -P, -Jt, -Jz])
# rows of (8.25) with G = 0: M_theta, M_z, then the rows that answer P, J_theta, J_z
labels = [r"$M_\theta$", r"$M_z$", r"$\mathcal{P}$", r"$\mathcal{J}_\theta$", r"$\mathcal{J}_z$"]
pos = np.arange(5)
a3.bar(pos - 0.18, want, 0.36, color=fs.MUTED, label="required")
a3.bar(pos + 0.18, got, 0.36, color=fs.VERMILION, label="quadrature")
a3.set_xticks(pos, labels, fontsize=10)
a3.set_xlabel("row of (8.25)")
a3.axhline(0, color=fs.INK, lw=0.7)
a3.set_title("(c) the five rows of (8.25)")
a3.legend(fontsize=8.5, loc="upper left")
fig.tight_layout()
fs.save(fig, "ch25-moment-rows.png")
print("targets", P, Jt, Jz)
print("rows", got, "max err", np.max(np.abs(got - want)))
print("cond A_theta", np.linalg.cond(C.A_theta), "cond A_z", np.linalg.cond(C.A_z))
print("det of Vandermonde part", np.linalg.det(np.array([[np.exp(j * C.d * p) for j in range(3)] for p in (2, -2 - 2 * C.lam, -2 * C.lam)])))
