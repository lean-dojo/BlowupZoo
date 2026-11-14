"""The moment correction repeated (NS paper, (8.12), (8.15), Lemma 8.7, Lemma 8.8, Section 8.7).

TOY MODEL: slow variables frozen at one (Z, T), b = beta = 0, G = 0, torus independent, fixed
wave covariance W. On the patch of ch25_common the defects are, from (8.3), (8.12), (8.15),
    g_r = (2 V v + v^2 + W_thth)/R,  P = int g_r,
    J_theta = int R^2 (V gamma + gamma v + W_zth),
    J_z = int R (gamma^2 + W_zz) - (1/2) int R^2 g_r.
Each step applies the linear map of Lemma 8.7 to (P, J_theta, J_z), updates (v, gamma), and
recomputes the defects from their definitions (the order of Section 8.7). The script checks that
the recomputed defects equal the product formulas (8.27) of Lemma 8.8, and that the constraints
M_theta = int R^2 v and M_z = int R gamma of (8.2) stay zero. The defects fall by a factor close
to the size of the current correction at each step, the gain of Lemma 8.8.
"""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.animation import FuncAnimation, PillowWriter
import figstyle as fs
import ch25_common as C

fs.setup()
x, V, mom = C.x, C.V, C.mom
R = x


def bump(x, a, b):
    u = (x - a) / (b - a)
    out = np.zeros_like(x)
    m = (u > 0) & (u < 1)
    out[m] = np.exp(-1 / (u[m] * (1 - u[m])))
    return out


delta = 2e-4
W_thth = delta * 60 * bump(x, 1.3, 2.3)
W_zth = -delta * 40 * bump(x, 1.5, 2.6)
W_zz = delta * 50 * bump(x, 1.2, 2.0)


def defects(v, g):
    gr = (2 * V * v + v ** 2 + W_thth) / R
    P = mom(gr)
    Jt = mom(R ** 2 * (V * g + g * v + W_zth))
    Jz = mom(R * (g ** 2 + W_zz)) - 0.5 * mom(R ** 2 * gr)
    return np.array([P, Jt, Jz])


v = np.zeros_like(x)
g = np.zeros_like(x)
states = [(v.copy(), g.copy())]
hist = [defects(v, g)]
cons = [(mom(R ** 2 * v), mom(R * g))]
for step in range(6):
    Pd, Jt, Jz = hist[-1]
    dv, dg = C.solve(Pd, Jt, Jz)
    Rg = (2 * v * dv + dv ** 2) / R
    pred = np.array([mom(Rg), mom(R ** 2 * (g * dv + v * dg + dg * dv)),
                     mom(R * (2 * g * dg + dg ** 2)) - 0.5 * mom(R ** 2 * Rg)])
    v, g = v + dv, g + dg
    new = defects(v, g)
    assert np.allclose(new, pred, rtol=1e-6, atol=1e-13), (new, pred)
    states.append((v.copy(), g.copy()))
    hist.append(new)
    cons.append((mom(R ** 2 * v), mom(R * g)))
hist = np.abs(np.array(hist))
cons = np.abs(np.array(cons))
for i, (h, c) in enumerate(zip(hist, cons)):
    print(i, " ".join(f"{t:.3e}" for t in h), " constraints", " ".join(f"{t:.1e}" for t in c))

FLOOR = 1e-21  # exact zeros of the constraints are drawn here
YMAX = max(np.abs(st).max() for pair in states for st in pair)
names = [r"$|\mathcal{P}|$", r"$|\mathcal{J}_\theta|$", r"$|\mathcal{J}_z|$"]
cols = [fs.BLUE, fs.ORANGE, fs.GREEN]
SUB = 9


def draw(fig, a1, a2, f):
    a1.clear()
    a2.clear()
    n, r = divmod(f, SUB)
    n = min(n, len(states) - 2)
    w = min(1.0, r / (SUB - 3)) if f < SUB * (len(states) - 1) else 1.0
    v = (1 - w) * states[n][0] + w * states[n + 1][0]
    g = (1 - w) * states[n][1] + w * states[n + 1][1]
    a1.plot(x, v, color=fs.BLUE, lw=1.8, label=r"$v$")
    a1.plot(x, g, color=fs.ORANGE, lw=1.8, label=r"$\gamma$")
    a1.plot(x, 10 * W_thth, color=fs.MUTED, lw=0.9, label=r"$10\,W_{\theta\theta}$ (fixed)")
    a1.axhline(0, color=fs.INK, lw=0.6)
    a1.set_ylim(-1.15 * YMAX, 1.15 * YMAX)
    a1.set_xlim(0.95, 2.8)
    a1.set_xlabel(r"$x$")
    a1.set_ylabel("mean correction")
    a1.set_title(f"toy mean correction, step {n + (1 if w >= 1 else 0)}", fontsize=10)
    a1.legend(fontsize=8.5, loc="lower right")
    k = n + (2 if w >= 1 else 1)
    steps = np.arange(k)
    for j in range(3):
        a2.semilogy(steps, np.maximum(hist[:k, j], FLOOR), "o-", color=cols[j], label=names[j])
    a2.semilogy(steps, np.maximum(cons[:k, 0], FLOOR), "s", mfc="none", color=fs.INK, ms=6,
                label=r"$|M_\theta|$, $|M_z|$")
    a2.semilogy(steps, np.maximum(cons[:k, 1], FLOOR), "s", mfc="none", color=fs.INK, ms=6)
    a2.set_xlim(-0.3, len(states) - 0.7)
    a2.set_ylim(3e-22, 3)
    a2.text(0.1, 3e-18, "moments at round off (zeros drawn at $10^{-21}$)", fontsize=8.5, color=fs.MUTED)
    a2.set_xlabel("correction step")
    a2.set_ylabel("size")
    a2.set_title("defects and preserved moments", fontsize=10)
    a2.legend(fontsize=8.5, loc="upper right")


fig, (a1, a2) = fs.figure(3.8, ncols=2)
draw(fig, a1, a2, SUB * (len(states) - 1))
fig.tight_layout()
fs.save(fig, "ch25-correction-cycle.png")

plt.rcParams["figure.dpi"] = 100
fig, (a1, a2) = plt.subplots(1, 2, figsize=(9, 3.8))
fig.subplots_adjust(left=0.11, right=0.985, bottom=0.14, top=0.92, wspace=0.28)
nf = SUB * (len(states) - 1) + 6
anim = FuncAnimation(fig, lambda f: draw(fig, a1, a2, f) or [], frames=nf)
fs.check_no_dashes(fig)
anim.save(fs.ASSETS / "ch25-correction-cycle.gif", writer=PillowWriter(fps=8), dpi=90)
