"""The compactly supported radial primitive (NS paper, (8.4) to (8.10), Lemma 8.2).

Panel (a), torus independent source (e = 0): I g is the radial primitive from 0, J g the full
integral, and I_c g = I g - chi_m J g. For a source with zero integral, J g = 0 and I_c g is
supported in the shell; for a source with nonzero integral the subtraction leaves the cutoff
remainder A g = (d_R chi_m) J g of (8.6), (8.7). Shell [1, 2] and chi_m are illustrative.
Panel (b), torus dependent source g(R, y) = a(R) cos(2 pi k . y) with zero torus mean: along
the phase shifted path of (8.5), J g(R, y) = e^{2 pi i k.y} int a(R') e^{2 pi i M (v_r . k)(R'^dr - R^dr)} dR',
so |J g| depends on M |v_r . k| only and decays faster than any power; this is the flat cutoff
remainder of (8.8). Near resonant k (convergents of b_g) need larger M, as (8.10) accounts for.
Lean: NavierStokes.TransportPrimitive.compactIntegral, transport_compactIntegral.
"""
import numpy as np
import figstyle as fs

fs.setup()
dr = 2 * ((1 + 1 / 200) * 0.56247137 - (1 / 200) * 1e-5)
bg = np.sqrt(2) - 1
vr = np.array([1.0, -bg])


def smooth_step(x):
    f = lambda z: np.where(z > 0, np.exp(-1 / np.maximum(z, 1e-300)), 0.0)
    return f(x) / (f(x) + f(1 - x))


def bump(x, a, b):
    u = (x - a) / (b - a)
    out = np.zeros_like(x)
    m = (u > 0) & (u < 1)
    out[m] = np.exp(-1 / (u[m] * (1 - u[m])))
    return out


R = np.linspace(0.6, 2.4, 2001)
chi_m = smooth_step((R - 1.3) / 0.4)
g_zero = np.sin(2 * np.pi * (R - 1)) * bump(R, 1.0, 2.0) * 60
g_zero -= bump(R, 1.0, 2.0) * np.trapezoid(g_zero, R) / np.trapezoid(bump(R, 1.0, 2.0), R)
g_mass = bump(R, 1.05, 1.6) * 60
cum = lambda g: np.concatenate([[0], np.cumsum(0.5 * (g[1:] + g[:-1]) * np.diff(R))])

fig, (a1, a2) = fs.figure(3.9, ncols=2)
for g, col, lab in ((g_zero, fs.BLUE, r"$\int g=0$"), (g_mass, fs.ORANGE, r"$\int g\neq 0$")):
    I = cum(g)
    J = I[-1]
    Ic = I - chi_m * J
    a1.plot(R, I, color=col, lw=1.0, ls=(0, (4, 3)), label=rf"$Ig$, {lab}")
    a1.plot(R, Ic, color=col, lw=2.0, label=rf"$I_cg$, {lab}")
    if abs(J) > 1e-9:
        Ae = np.gradient(chi_m, R) * J
        a1.fill_between(R, 0, Ae / 4, color=col, alpha=0.18, lw=0)
        a1.annotate("remainder $(\\partial_R\\chi_m)Jg$\n(drawn at 1/4 scale)", xy=(1.56, 0.16),
                    xytext=(1.78, 0.42), color=col, fontsize=9, ha="left",
                    arrowprops=dict(arrowstyle="-", color=col, lw=0.8))
a1.plot(R, chi_m, color=fs.MUTED, lw=1.0, label=r"$\chi_m$")
a1.axvspan(1.0, 2.0, color=fs.GREEN, alpha=0.06, lw=0)
a1.text(1.98, 0.62, "shell", color=fs.GREEN, fontsize=9, ha="right")
a1.set_xlabel(r"$R$")
a1.set_title("(a) primitive and its compact version")
a1.set_ylabel("value")
a1.legend(fontsize=8.5, loc="upper left", ncol=1)

# panel (b)
Rs = np.linspace(1.0, 2.0, 4001)
amp = bump(Rs, 1.0, 2.0)
Ms = np.logspace(-1, 3.3, 200)
for k, col in (((1, 0), fs.BLUE), ((1, 2), fs.GREEN), ((2, 5), fs.ORANGE), ((5, 12), fs.VERMILION)):
    w = vr @ np.array(k)
    vals = [abs(np.trapezoid(amp * np.exp(2j * np.pi * M * w * Rs ** dr), Rs)) for M in Ms]
    a2.loglog(Ms, np.maximum(vals, 1e-18), color=col, label=rf"$k={k}$:  {abs(w):.3f}")
guides = []
for p, ls in ((2, (0, (1, 2))), (6, (0, (4, 2)))):
    guides += a2.loglog(Ms, 0.05 * Ms ** (-p) * 10 ** p, color=fs.MUTED, lw=0.9, ls=ls,
                        label=rf"guide $M^{{-{p}}}$")
a2.set_ylim(1e-16, 1)
a2.set_xlabel(r"shift speed $M=\Lambda_g^{i_0}Q^{d_r/2}$")
a2.set_ylabel(r"$\max_y |Jg(R,y)|$")
a2.set_title("(b) full integral of a zero mean source")
curves = [l for l in a2.get_lines() if l not in guides]
leg = a2.legend(handles=curves, fontsize=8.5, loc="lower left",
                title=r"$k$:  $|v_r\cdot k|$", title_fontsize=8.5)
a2.add_artist(leg)
a2.legend(handles=guides, fontsize=8.5, loc="upper right")
fig.tight_layout()
fs.save(fig, "ch25-compact-primitive.png")
