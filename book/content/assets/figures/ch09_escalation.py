"""The escalation rule for beta (chapter 09, figure ch09-escalation).

Data sources:

* `BoussinesqBlowup.SolutionConstruction.Escalation.HalvingRule`: beta 1 = beta 2 = 1/80, and for n >= 1,
  beta (n + 2) = beta (n + 1) / 2 when `Esc ... (n + 1) (beta (n + 1) / 2)` holds, else
  beta (n + 2) = beta (n + 1).
* `BoussinesqBlowup.Tower.theoremH`, hypothesis hbetafloor: 2^(-(k - 1)) / 80 <= betanext, the value
  used at stage k + 1. The fastest schedule allowed, halving at every stage from the third on,
  meets this floor with equality.
* `BoussinesqBlowup.SolutionConstruction.Escalation.m0` (floor(1 / (8 beta)) - 10, a natural number, so it is 0 at
  beta = 1/80), `qbeta` (beta / (m0 + beta)) and `Esc`, whose field a reads
  (5 n + 1) log frakA n + 4 |log kappa| + 104 <= qbeta beta * rho n^(1/2).
* `BoussinesqBlowup.Tower.Schedule.GapLaw` at equality with frakA 0 = 1e5 (as in ch09_staircase.py)
  for frakA n and rho n, and |log kappa| = 30, the largest value the tower allows (`klog`), so the
  constant part of the left side is 4 * 30 + 104 = 224.

The second field of Esc, log NStar beta <= 5.07 beta rho n^(1/2), cannot be evaluated: NStar is
chosen by Classical.choose. The dotted schedule in the left panel is therefore hand picked and
labelled as an illustration; the right panel shows only field a, along the fastest schedule.
"""

from __future__ import annotations

import sys
from math import floor
from pathlib import Path

import mpmath as mp

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402

mp.mp.dps = 50


def m0(beta: mp.mpf) -> int:
    return max(floor(1 / (8 * beta) + mp.mpf("1e-30")) - 10, 0)


def qbeta(beta: mp.mpf) -> mp.mpf:
    return beta / (m0(beta) + beta)


assert m0(mp.mpf(1) / 80) == 0 and m0(mp.mpf(1) / 160) == 10 and m0(mp.mpf(1) / 320) == 30
assert qbeta(mp.mpf(1) / 80) == 1

K = 7
A = {0: mp.mpf("1e5")}
rho = {1: mp.mpf("2.8e23")}
A[1] = A[0] * rho[1]
for n in range(1, K + 1):
    rho[n + 1] = mp.e ** 67 * A[n] ** (mp.mpf("2.5") + mp.mpf("3.17") * (n - 1))
    A[n + 1] = A[n] * rho[n + 1]

STAGES = list(range(1, 15))


def fastest(n: int) -> mp.mpf:
    return mp.mpf(1) / 80 if n <= 2 else mp.mpf(2) ** (-(n - 2)) / 80


def floor_bound(n: int) -> mp.mpf:            # theoremH at k = n - 1: 2^(-(k - 1)) / 80
    return mp.mpf(2) ** (-(n - 2)) / 80 if n >= 2 else mp.mpf(1) / 80


HAND = {4, 5, 8, 11, 12}                      # illustrative stages at which a halving happens


def hand(n: int) -> mp.mpf:
    return mp.mpf(1) / 80 / mp.mpf(2) ** sum(1 for j in HAND if j <= n)


for n in STAGES:
    assert fastest(n) >= floor_bound(n) and hand(n) >= floor_bound(n)
    if n >= 2:
        assert hand(n) in (hand(n - 1), hand(n - 1) / 2)

rows = []
for k in range(1, K):
    beta = fastest(k + 1)
    lhs = (5 * k + 1) * mp.log(A[k]) + 4 * 30 + 104
    rhs = qbeta(beta) * mp.sqrt(rho[k])
    assert lhs <= rhs
    rows.append((k, float(mp.log10(lhs)), float(mp.log10(rhs))))
    print(f"k={k}: beta_(k+1)=1/{int(1 / beta)} m0={m0(beta)} q={mp.nstr(qbeta(beta), 4)} "
          f"log10 lhs={mp.nstr(mp.log10(lhs), 5)} log10 rhs={mp.nstr(mp.log10(rhs), 8)}")

fs.setup()
fig, (ax, az) = fs.figure(3.9, ncols=2, gridspec_kw={"width_ratios": [1.25, 1.0]})

xs = STAGES
lg = lambda f: [float(mp.log(f(n), 2)) for n in xs]  # noqa: E731
ax.fill_between(xs, lg(floor_bound), -40, color=fs.VERMILION, alpha=0.10, step="post")
ax.step(xs, lg(floor_bound), where="post", color=fs.VERMILION, lw=1.0, ls="--",
        label=r"floor in Theorem H, $2^{-(k-1)}/80$ at stage $k+1$")
ax.plot(xs, lg(fastest), "o", color=fs.BLUE, ms=5, label="fastest schedule, halving from stage 3 on")
ax.step(xs, lg(hand), where="post", color=fs.GREEN, ls=":", lw=2.2,
        label="a hand picked schedule (illustration)")
ticks = list(range(0, -13, -2))
ax.set_yticks([t - float(mp.log(80, 2)) for t in ticks])
ax.set_yticklabels([r"$1/80$" if t == 0 else f"$2^{{{t}}}/80$" for t in ticks])
ax.set_ylim(-float(mp.log(80, 2)) - 12.6, -float(mp.log(80, 2)) + 0.8)
ax.set_xlim(1, 14)
ax.set_xticks(xs)
ax.set_xlabel("stage n")
ax.set_ylabel(r"$\beta_n$")
ax.legend(loc="lower left")
ax.set_title(r"$\beta$ halves only when the escalation test passes")
for n, label in [(3, r"$m_0 = 10$"), (4, r"$m_0 = 30$"), (5, r"$m_0 = 70$"), (6, r"$m_0 = 150$")]:
    ax.annotate(label, (n, float(mp.log(fastest(n), 2))), textcoords="offset points", xytext=(-6, -15),
                fontsize=9, color=fs.BLUE, ha="right")

ks = [r[0] for r in rows]
az.semilogy(ks, [r[2] for r in rows], "o-", color=fs.BLUE, label=r"right side, $q_\beta\,\rho_k^{1/2}$")
az.semilogy(ks, [r[1] for r in rows], "s--", color=fs.ORANGE, mfc="white",
            label=r"left side, $(5k+1)\log\mathfrak{A}_k + 224$")
az.set_xticks(ks)
az.set_xlabel("stage k")
az.set_ylabel(r"$\log_{10}$ of each side")
az.legend(loc="upper left")
az.set_title("Field a of the escalation test, at equality")

fig.tight_layout()
print(fs.save(fig, "ch09-escalation.png"))
