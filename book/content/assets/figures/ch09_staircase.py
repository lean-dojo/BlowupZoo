"""The staircase of stages at the gap law's equality case (chapter 09, figure ch09-staircase).

Data sources, transcribed from the Lean definitions and evaluated in mpmath at 50 digits, because
the flat values overflow a double by the third stage:

* `BoussinesqBlowup.Tower.Schedule.GapLaw`: frakA 0 >= 1e5, frakA n = frakA (n - 1) * rho n,
  rho 1 >= 2.8e23 (frakA 0 / 1e5)^2 and rho (n + 1) >= e^67 frakA n ^ (2.5 + 3.17 (n - 1)).
  The figure takes every inequality at equality, with frakA 0 = 1e5 (the normalisation
  kappa A0 = 1e5 of `Tower.TowerData.BaseOK`).
* `BoussinesqBlowup.Tower.Schedule.steerR` and `Tower.TowerData.varsigma`:
  varsigma k = 1.09 frakA (k - 1)^(-1/2) + 3.8 steerR (k + 1)^(-1) frakA k^(-1/6).
* `Tower.TowerData.State` fields `dur1` (t 1 - manStart 1 <= 3.8 / (psi0 1 sqrt(kappa A0))) and
  `lengths` (t (j + 1) - t j <= e^0.0022 varsigma j), and `Tower.Schedule.tail_time_le`
  (the stage lengths after the second sum to at most 0.06 when each is at most
  1.2 frakA (n - 1)^(-1/2)).

Every stage is drawn at the longest length these bounds allow, so the dots are upper bounds on
t k - manStart 1. The free growth window before manStart 1 has length L1free / sqrt(kappa A0),
which depends on the threshold N 1 and is not drawn.
"""

from __future__ import annotations

import sys
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

mp.mp.dps = 50
K = 6

A = {0: mp.mpf("1e5")}
rho = {1: mp.mpf("2.8e23") * (A[0] / mp.mpf("1e5")) ** 2}
A[1] = A[0] * rho[1]
for n in range(1, K + 1):
    rho[n + 1] = mp.e ** 67 * A[n] ** (mp.mpf("2.5") + mp.mpf("3.17") * (n - 1))
    A[n + 1] = A[n] * rho[n + 1]


def steer(m: int):
    if m <= 2:
        return mp.mpf("0.45") / mp.sqrt(2)
    return mp.mpf("55.2") * A[m - 1] ** (mp.mpf(1) / 3) * rho[m - 1] ** (-mp.mpf(1) / 2)


def psi0(m: int):
    return steer(m) * A[m - 1] ** (-mp.mpf(1) / 3)


def varsigma(k: int):
    return (mp.mpf("1.09") * A[k - 1] ** (-mp.mpf(1) / 2)
            + mp.mpf("3.8") / steer(k + 1) * A[k] ** (-mp.mpf(1) / 6))


dur1 = mp.mpf("3.8") / (psi0(1) * mp.sqrt(A[0]))
stage_len = {k: mp.e ** mp.mpf("0.0022") * varsigma(k) for k in range(1, K)}
t = {1: dur1}
for k in range(1, K):
    t[k + 1] = t[k] + stage_len[k]
tail = sum(stage_len[k] for k in range(2, K))
tail_hyp = sum(mp.mpf("1.2") * A[k - 1] ** (-mp.mpf(1) / 2) for k in range(2, K))

assert abs(dur1 - mp.mpf("1.75288")) < mp.mpf("1e-4")
assert abs(varsigma(1) - mp.mpf("0.0036636")) < mp.mpf("1e-6")
assert t[2] <= mp.mpf("1.757")
assert all(stage_len[k] <= mp.mpf("1.2") * A[k - 1] ** (-mp.mpf(1) / 2) for k in range(2, K))
assert tail <= mp.mpf("0.06")

for k in range(0, K):
    print(f"k={k}: log10 frakA={mp.nstr(mp.log10(A[k]), 8)}  loglog={mp.nstr(mp.log10(mp.log10(A[k])), 5)}")
for k in range(1, K):
    print(f"k={k}: psi0(k+1)={mp.nstr(psi0(k + 1), 6)}  varsigma={mp.nstr(varsigma(k), 6)}  "
          f"t_k - manStart_1 <= {mp.nstr(t[k], 12)}")
print("dur1 bound", mp.nstr(dur1, 8), " t2 bound", mp.nstr(t[2], 8), " tail", mp.nstr(tail, 6),
      " tail of 1.2 A^(-1/2)", mp.nstr(tail_hyp, 6))

# ------------------------------------------------------------------ figure

fs.setup()
fig, (ax, az) = fs.figure(3.9, ncols=2, gridspec_kw={"width_ratios": [1.2, 1.0]})

xs = [float(mp.log10(mp.log10(A[k]))) for k in range(1, K)]
ys = [float(t[k]) for k in range(1, K)]
t2 = float(t[2])
ax.axhspan(t2, t2 + 0.06, color=fs.SKY, alpha=0.18, zorder=0)
ax.axhline(t2 + 0.06, color=fs.BLUE, lw=1.0, ls="--")
ax.text(1.55, t2 + 0.043, "room allowed by tail_time_le: 0.06", fontsize=9, color=fs.BLUE)
ax.step(xs, ys, where="post", color=fs.INK, lw=1.2)
ax.plot(xs, ys, "o", color=fs.VERMILION, zorder=3)
for k, (x, y) in enumerate(zip(xs, ys), start=1):
    ax.annotate(f"$t_{k}$", (x, y), textcoords="offset points", xytext=(4, -14), fontsize=10)
ax.axhline(float(t[K]), color=fs.GREEN, lw=1.0, ls=":")
ax.text(4.25, float(t[K]) - 0.017, r"$T^*$ at these lengths", fontsize=9, color=fs.GREEN, ha="center")
ax.set_ylim(1.72, 1.83)
ax.set_xlim(1.3, 5.3)
ax.set_xlabel(r"$\log_{10}\log_{10}\mathfrak{A}_k$")
ax.set_ylabel("time after the first manoeuvre starts")
ax.set_title("Stage times at the gap law's equality case")

ks = list(range(1, K))
depth = [float(-mp.log10(stage_len[k])) for k in ks]
az.semilogy(ks, depth, "o-", color=fs.VERMILION, label=r"stage length bound $e^{0.0022}\varsigma_k$")
hyp = [float(-mp.log10(mp.mpf("1.2") * A[k - 1] ** (-mp.mpf(1) / 2))) for k in ks[1:]]
az.semilogy(ks[1:], hyp, "s--", color=fs.BLUE, mfc="white",
            label=r"hypothesis of tail_time_le, $1.2\,\mathfrak{A}_{k-1}^{-1/2}$")
for k, d in zip(ks, depth):
    az.annotate(f"$10^{{-{d:.1f}}}$", (k, d), textcoords="offset points", xytext=(6, -12), fontsize=9)
az.set_xticks(ks)
az.set_xlim(0.6, 5.9)
az.set_xlabel("stage k")
az.set_ylabel(r"$-\log_{10}$ of the length of stage k")
az.legend(loc="lower right")
az.set_title("Stage lengths lose digits faster and faster")

fig.tight_layout()
print(fs.save(fig, "ch09-staircase.png"))
