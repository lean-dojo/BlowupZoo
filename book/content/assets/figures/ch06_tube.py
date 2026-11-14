"""Figure 6.1: a certified tube and the trajectories inside it.

Data:

* The faces are the `PieceCert` literals of the sub-box SB0 (the cell 0 <= psi0 c0 <= 1/800 of
  the C0 axis), in BoussinesqBlowup/Original/Num/Cert/SubBox0/PreA_p*.lean (phase A, the state
  (C, Phi) on [0, 1/2]) and PreB_p*.lean (phase B, the state (C, Phi, r) from 1/2 on),
  certificates of the original planar proof of the Boussinesq theorem. They are decoded
  by ch06_certs.py from the 2^60 fixed-point integers, polynomial by polynomial, as `IPoly.evalR`
  reads them.
* The trajectories are the reduced ODE of chapter 05, integrated in ch05_common.py from the Lean
  definitions (`rsField` with `flatControl`, in the variables (C, Phi, r = V/Theta)), at four box
  points whose C0 = psi0 c0 lies in the SB0 cell.
* The arrows in the middle panel show the direction of the r row of the certificate field
  `preRhsB` (r' = cos(psi0 p) - C sin(psi0 p)/psi0 - r^2/(psi0^2 + C^2), p = flatStep u) at points
  of the two faces, evaluated at psi0 = 1/100 with C on the midline of its own tube. The checker
  proves the inward direction for every C, Phi in the tube and every psi0^2 in [0, 1/10000] at
  once. The arrows show it at one parameter.
"""

from __future__ import annotations

import numpy as np
from scipy.integrate import solve_ivp

import figstyle as fsy
from ch05_common import ATOL, RTOL, _pre_rhs, fs
from ch06_certs import cert_files, pieces, poly

PTS = [(0.01, 0.1, 0.0), (0.01, 0.125, 1.5), (0.005, 0.25, 0.75), (0.004, 0.0, 1.5)]


def face_curve(pcs, comp, n=40):
    us, lo, hi = [], [], []
    for pc in pcs:
        t = np.linspace(0, pc["len"], n)
        us.append(pc["u0"] + t)
        lo.append(poly(pc["lo"][comp], t))
        hi.append(poly(pc["hi"][comp], t))
    return np.concatenate(us), np.concatenate(lo), np.concatenate(hi)


def field_r(u, C, r, psi):
    p = fs(u)
    return np.cos(psi * p) - C * np.sin(psi * p) / psi - r * r / (psi * psi + C * C)


def main():
    fsy.setup()
    A = pieces(cert_files("SubBox0", "PreA_p*.lean"))
    B = pieces(cert_files("SubBox0", "PreB_p*.lean"))
    end = B[-1]["u0"] + B[-1]["len"]
    sims = []
    for psi, c0, w in PTS:
        sol = solve_ivp(_pre_rhs(psi), (0.0, end), [psi * c0, 0.0, psi * w, 0.0, 0.0], method="LSODA",
                        rtol=RTOL, atol=ATOL, dense_output=True)
        sims.append((psi, c0, w, sol))

    fig = fsy.plt.figure(figsize=(fsy.WIDTH, 7.2))
    gs = fig.add_gridspec(2, 2, height_ratios=[1.15, 1.0])
    a = fig.add_subplot(gs[0, :])
    b = fig.add_subplot(gs[1, 0])
    c = fig.add_subplot(gs[1, 1])

    u, lo, hi = face_curve(B, 2)
    a.fill_between(u, lo, hi, color=fsy.SKY, alpha=0.35, lw=0)
    a.plot(u, lo, color=fsy.BLUE, lw=1.0)
    a.plot(u, hi, color=fsy.BLUE, lw=1.0)
    for pc in B[::8 if len(B) > 40 else 1]:
        a.axvline(pc["u0"], color=fsy.LINE, lw=0.6, zorder=0)
    cols = [fsy.INK, fsy.ORANGE, fsy.GREEN, fsy.VERMILION]
    for (psi, c0, w, sol), col in zip(sims, cols):
        uu = np.linspace(0.5, end, 1200)
        a.plot(uu, sol.sol(uu)[2], color=col, lw=1.1, label=f"ψ₀ = {psi}, c₀ = {c0}, w = {w}")
    a.set_xlim(0.49, end + 0.01)
    a.set_xlabel("slow time u")
    a.set_ylabel("r = V/Θ")
    a.set_title(f"the r tube of sub-box SB0, phase B: {len(B)} pieces from u = 1/2 to {end:.2f}")
    a.legend(loc="lower right", fontsize=8.5)

    zoom = [pc for pc in B if pc["u0"] < 0.5301]
    u, lo, hi = face_curve(zoom, 2)
    b.fill_between(u, lo, hi, color=fsy.SKY, alpha=0.35, lw=0)
    b.plot(u, lo, color=fsy.BLUE, lw=1.2)
    b.plot(u, hi, color=fsy.BLUE, lw=1.2)
    for pc in zoom:
        b.axvline(pc["u0"], color=fsy.LINE, lw=0.8, zorder=0)
    _, clo, chi = face_curve(zoom, 0)
    cmid = 0.5 * (clo + chi)
    psi = 0.01
    x0, x1 = 0.4985, zoom[-1]["u0"] + zoom[-1]["len"] + 0.0015
    y0, y1 = -0.004, 0.078
    for face, sign in ((lo, 1), (hi, -1)):
        for i in range(10, len(u), 24):
            F = field_r(u[i], cmid[i], face[i], psi)
            dx, dy = 1.0 / (x1 - x0), F / (y1 - y0)
            nrm = np.hypot(dx, dy)
            L = 0.07
            ex = u[i] + L * dx / nrm * (x1 - x0)
            ey = face[i] + L * dy / nrm * (y1 - y0)
            b.annotate("", (ex, ey), (u[i], face[i]),
                       arrowprops=dict(arrowstyle="->", color=fsy.VERMILION, lw=1.0))
    for (psi_, c0, w, sol), col in zip(sims, cols):
        uu = np.linspace(0.5, x1, 400)
        b.plot(uu, sol.sol(uu)[2], color=col, lw=1.0)
    b.set_xlim(x0, x1)
    b.set_ylim(y0, y1)
    b.set_xlabel("slow time u")
    b.set_ylabel("r = V/Θ")
    b.set_title(f"the first {len(zoom)} pieces: the field points inward")

    for comp, name, col in ((0, "C", fsy.BLUE), (1, "Φ", fsy.ORANGE), (2, "r", fsy.GREEN)):
        seq = A + B if comp < 2 else B
        u, lo, hi = face_curve(seq, comp)
        wdt = hi - lo
        m = wdt > 0
        c.semilogy(u[m], wdt[m], color=col, lw=1.1, label=f"width of the {name} tube")
    c.axvline(0.5, color=fsy.MUTED, lw=0.8, ls=":")
    c.text(0.25, 3e-1, "phase A", ha="center", fontsize=9)
    c.text(1.2, 3e-1, "phase B", ha="center", fontsize=9)
    c.set_xlabel("slow time u")
    c.set_ylabel("hi − lo".replace("−", "-"))
    c.set_title("tube widths across both phases")
    c.set_ylim(1e-11, 1.0)
    c.legend(loc="lower right", fontsize=8.5)
    fig.tight_layout()
    fsy.save(fig, "ch06-tube.png")

    # A check that the four trajectories stay inside every face of phase B.
    worst = np.inf
    for psi_, c0, w, sol in sims:
        for pc in B:
            t = np.linspace(0, pc["len"], 30)
            y = sol.sol(pc["u0"] + t)
            for k in range(3):
                worst = min(worst, (y[k] - poly(pc["lo"][k], t)).min(), (poly(pc["hi"][k], t) - y[k]).min())
    print("pieces", len(A), len(B), "end", end, "smallest margin inside the faces", worst)


if __name__ == "__main__":
    main()
