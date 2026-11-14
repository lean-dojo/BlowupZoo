"""Figure 5.3: the control of one stage, the over-tilt it produces and the torque under it.

Data: the Lean definitions of `BoussinesqBlowup.Reduced` (`flatStep`, `flatControl`, `overTilt`,
`torque`, `holdControl`, `coastSigma`, `bProfile`) and of `BoussinesqBlowup.ReducedSystem.Dressed.Manoeuvre`
(`u0`, `flatHump`, `flatBeta`, `flatOverTiltControl`), evaluated along the reduced ODE integrated in
ch05_common.py at the box point psi0 = 1/100, c0 = 0, w = 0 (the base stage). The phases are
the ones of `FlatManoeuvre.control`: the ramp p = flatStep s on [0, 1], the coast p = 1 up to the
crossing sv where the over-tilt reaches 1, the over-tilt window [sv, sv + D_land] where the
over-tilt equals flatBeta, and the hold p = holdControl psi0 C after it.
"""

from __future__ import annotations

import numpy as np

import figstyle as fsy
from ch05_common import (fs, flat_beta, flat_over_tilt_control, hold_control, hold_run,
                         over_tilt, stage, torque)

PSI, C0, W = 0.01, 0.0, 0.0
HOLD = 0.6


def main():
    fsy.setup()
    st = stage(PSI, C0, W, need_w5=False, need_w8=False)
    sv, D, sig = st["sv"], st["D_land"], st["sigma"]

    s1 = np.linspace(0, sv, 800)
    C1 = st["pre"].sol(s1)[0]
    p1 = np.array([fs(s) for s in s1])
    u2 = np.linspace(0, D, 800)
    C2 = st["ot"].sol(u2)[0]
    p2 = np.array([flat_over_tilt_control(PSI, sig, D, u, C) for u, C in zip(u2, C2)])
    b2 = np.array([flat_beta(PSI, sig, D, u, C) for u, C in zip(u2, C2)])
    h = hold_run(PSI, st["x_land"], HOLD)
    u3 = np.linspace(0, HOLD, 200)
    C3 = h.sol(u3)[0]
    p3 = hold_control(PSI, C3)

    s = np.concatenate([s1, sv + u2, sv + D + u3])
    C = np.concatenate([C1, C2, C3])
    p = np.concatenate([p1, p2, p3])
    ot = over_tilt(PSI, p, C)
    tq = torque(PSI, p, C)
    end = sv + D + HOLD

    fig, axes = fsy.figure(6.4, nrows=3, sharex=True)
    bands = [(0, 1, fsy.BLUE, "ramp"), (1, sv, fsy.SKY, "coast"),
             (sv, sv + D, fsy.ORANGE, "over-tilt window"), (sv + D, end, fsy.GREEN, "hold")]
    for ax in axes:
        for a, b, col, _ in bands:
            ax.axvspan(a, b, color=col, alpha=0.10, lw=0)
    for a, b, col, name in bands:
        axes[0].text((a + b) / 2, 1.04, name, ha="center", va="bottom", fontsize=9.5, color=fsy.INK)

    axes[0].plot(s, p, color=fsy.INK)
    axes[0].set_ylabel("control p")
    axes[0].set_ylim(0, 1.18)

    axes[1].plot(s, ot, color=fsy.INK)
    axes[1].plot(sv + u2, b2, color=fsy.ORANGE, ls="--", lw=1.4, label="flatBeta (equal to the over-tilt)")
    axes[1].axhline(1.0, color=fsy.MUTED, lw=1.0, ls=":")
    i = int(np.argmax(b2))
    axes[1].annotate(f"peak 1 + {b2[i] - 1:.3f}", (sv + u2[i], b2[i]), xytext=(sv + u2[i] + 0.45, b2[i] - 0.12),
                     fontsize=9, arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    axes[1].annotate(f"crossing sv = {sv:.4f}", (sv, 1.0), xytext=(sv - 1.75, 1.18), fontsize=9,
                     arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    axes[1].set_ylabel("over-tilt C tan(ψ₀p)/ψ₀")
    axes[1].set_ylim(0, 1.45)
    axes[1].legend(loc="lower right")

    axes[2].plot(s, tq, color=fsy.INK)
    axes[2].axhline(0.0, color=fsy.MUTED, lw=1.0, ls=":")
    axes[2].set_ylabel("torque")
    axes[2].set_xlabel("slow time s")
    axes[2].annotate(f"landing sv + D = {sv + D:.4f}", (sv + D, 0.0), xytext=(sv + D - 1.4, 0.45),
                     fontsize=9, arrowprops=dict(arrowstyle="->", color=fsy.MUTED, lw=0.8))
    axes[2].set_xlim(0, end)
    fig.suptitle(f"One stage at ψ₀ = {PSI}, c₀ = {C0:g}, w = {W:g}", fontsize=11)
    fig.tight_layout()
    fsy.save(fig, "ch05-controls.png")


if __name__ == "__main__":
    main()
