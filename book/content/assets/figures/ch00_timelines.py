"""Schematic timelines for the two blowup theorems.

Left, Navier-Stokes (NavierStokesR3.theorem_1_1 and theorem_1_1_with_initial_rest): the velocity
vanishes for |t| <= 3/8 (drawn for t >= 0), the singular time is t = 1, and on the core the paper's leading profile
has sup |u| comparable to tau^(-1/2-h) with tau = 1 - t and 0 < h < 1/100 (paper, Section 2.1).
We draw 0.05 tau^(-1/2-h) with h = 0.005, switched on by a smooth step on [3/8, 1/2]; the step and
the constant are illustrative. The force is smooth and compactly supported in t > 0.
Right, Euler (Euler.exists_compact_smooth_euler_singularity): stages j = 1, 2, ... end at times
t_j increasing to the lifespan T* <= 1, and the gradient at the origin at t_j grows without bound
(paper, (2.1)). We draw t_j = T*(1 - 2^(-j)) with T* = 0.9 and a gradient that doubles at every
stage; both sequences are illustrative, not the constants of the proof.
Output: content/assets/ch00-timelines.png.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import figstyle as fs  # noqa: E402


def smooth_step(s):
    s = np.clip(s, 0.0, 1.0)
    out = np.zeros_like(s)
    inside = (s > 0) & (s < 1)
    a = np.exp(-1 / s[inside])
    b = np.exp(-1 / (1 - s[inside]))
    out[inside] = a / (a + b)
    out[s >= 1] = 1.0
    return out


def main() -> None:
    fs.setup()
    fig, (left, right) = fs.figure(3.4, ncols=2)
    h = 0.005
    t = np.linspace(0.0, 0.9995, 3000)
    speed = 0.05 * (1 - t) ** (-0.5 - h) * smooth_step((t - 3 / 8) / (1 / 8))
    left.axvspan(0, 3 / 8, color=fs.SKY, alpha=0.18, lw=0)
    left.text(3 / 16, 1.7, "u = 0 for t ≤ 3/8", ha="center", fontsize=8.5, color=fs.BLUE)
    left.plot(t, speed, color=fs.VERMILION)
    left.axvline(1.0, color=fs.INK, lw=0.9, ls=(0, (3, 2)))
    left.text(0.985, 1.95, "t = 1", ha="right", fontsize=8.5)
    left.set_xlim(0, 1.05)
    left.set_ylim(0, 2.1)
    left.set_xlabel("time t")
    left.set_ylabel("sup |u(t)|  (schematic)")
    left.set_title("Navier Stokes on R³ with a smooth force")

    tstar = 0.9
    stages = np.arange(1, 12)
    tj = tstar * (1 - 2.0 ** (-stages))
    grad = 2.0 ** stages
    right.step(np.concatenate([[0.0], tj]), np.concatenate([[1.0], grad]), where="post",
               color=fs.BLUE)
    right.plot(tj, grad, "o", color=fs.BLUE, ms=3.5)
    right.axvline(tstar, color=fs.INK, lw=0.9, ls=(0, (3, 2)))
    right.text(tstar + 0.015, 1.2, "T*", ha="left", fontsize=9)
    right.set_yscale("log")
    right.set_xlim(0, 1.0)
    right.set_xlabel("time t")
    right.set_ylabel(r"$|\nabla u(t_j, 0)|$  (schematic)")
    right.set_title("Euler on R³ with no force")
    fig.tight_layout()
    fs.save(fig, "ch00-timelines.png")


if __name__ == "__main__":
    main()
