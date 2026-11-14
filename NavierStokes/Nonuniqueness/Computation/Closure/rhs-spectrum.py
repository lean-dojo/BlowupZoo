#!/usr/bin/env python3
"""Spectral tails of the finite-rank right-hand sides Q psi_j (float64, untrusted).

The fields phi_j live in the source basis with 300 radial modes (frequencies up to
600 in beta) and 150 angular modes (degrees up to 300 in theta).  The right-hand
side Q psi_j (weighted by tan(beta)/cos(beta), zero for beta > beta*) contains
angular degrees up to about 400 and has a kink at r = 32.  This script measures,
per component, the fraction of the L2 mass (d beta d theta) of the weighted
right-hand side outside the angular and radial ranges of the phi basis, which is
a floor for the relative residual of any solve in that basis.

Usage: rhs-spectrum.py DATA_DIR OUT_JSON
"""

import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import closure_fields as cf  # noqa: E402

# angular families of the even sector: u_r ~ cos((2k-2) th), u_th ~ sin(2k th), u_ph ~ sin((2k-1) th)
FAMILY = ("11", "00", "01")


def captured_fraction(f, x, wq, fam, kcuts):
    """Fraction of the mass of f (rows: other variable) outside the first k members of the
    orthogonal family on [0, pi/2]; the trapezoid rule on the uniform grid x is exact for
    the products used here (degrees far below the grid size)."""
    total = float(((f ** 2) * wq[None, :]).sum(1).sum())
    out = []
    for k in kcuts:
        basis = cf.trig_i(k, x, fam)                      # (nx, k)
        norms = (wq[:, None] * basis ** 2).sum(0)
        coef = (f * wq[None, :]) @ basis / norms[None, :]
        cap = float(((coef ** 2) * norms[None, :]).sum())
        out.append(max(total - cap, 0.0))
    return total, out


def main():
    data = Path(sys.argv[1])
    lam, V = cf.load_eig(str(data / "eig.mat"))["even"]
    basis = cf.BallBasis(str(data / "bessel_zeros.mat"), "even")
    Q = cf.load_Q(str(data / "approx_Q.mat"))
    bi, wbi = cf.gauss(900, 0.0, cf.BETA_STAR)
    th = np.linspace(0, np.pi / 2, 3201)
    wq = np.full(len(th), np.pi / 2 / (len(th) - 1))
    wq[[0, -1]] /= 2
    rho = cf.SCALE * np.tan(bi) / cf.R_BALL
    Psi = basis.combine(rho, th, V)
    QP = cf.apply_Q(cf.eval_Q(Q, rho, th), Psi)
    wgt = (np.tan(bi) / np.cos(bi))[:, None]
    out = {"angular_tail_fraction_beyond_150_modes": [], "angular_tail_fraction_beyond_200_modes": [],
           "angular_tail_fraction_beyond_300_modes": [], "angular_tail_by_component_150": []}
    sw = np.sqrt(wbi)[:, None]
    for j in range(len(lam)):
        tot = 0.0
        tails = np.zeros(3)
        comp = []
        for c in range(3):
            f = QP[c][:, :, j] * wgt * sw
            extra = 1 if c == 0 else 0
            t, tl = captured_fraction(f, th, wq, FAMILY[c], [150 + extra, 200 + extra, 300 + extra])
            tot += t
            tails += np.array(tl)
            comp.append(tl[0])
        out["angular_tail_fraction_beyond_150_modes"].append(float(np.sqrt(tails[0] / tot)))
        out["angular_tail_fraction_beyond_200_modes"].append(float(np.sqrt(tails[1] / tot)))
        out["angular_tail_fraction_beyond_300_modes"].append(float(np.sqrt(tails[2] / tot)))
        out["angular_tail_by_component_150"].append([float(np.sqrt(x / tot)) for x in comp])
    # radial tail in the sin(2k beta) family on [0, pi/2] (the rhs vanishes for beta > beta*)
    nb = 4000
    b = np.linspace(0, np.pi / 2, nb + 1)
    inner = (b < cf.BETA_STAR) & (b > 0)
    rho2 = cf.SCALE * np.tan(b[inner]) / cf.R_BALL
    tg = np.linspace(0, np.pi / 2, 401)
    Psi2 = basis.combine(rho2, tg, V)
    QP2 = cf.apply_Q(cf.eval_Q(Q, rho2, tg), Psi2)
    wb = np.full(nb + 1, np.pi / 2 / nb)
    wb[[0, -1]] /= 2
    wt = np.full(len(tg), np.pi / 2 / (len(tg) - 1))
    wt[[0, -1]] /= 2
    rad_tail = []
    for j in range(len(lam)):
        tot = tail = 0.0
        for c in range(3):
            f = np.zeros((nb + 1, len(tg)))
            f[inner, :] = QP2[c][:, :, j] * (np.tan(b[inner]) / np.cos(b[inner]))[:, None]
            g = (f * np.sqrt(wt)[None, :]).T                 # rows theta, columns beta
            t, tl = captured_fraction(g, b, wb, "00", [300])
            tot += t
            tail += tl[0]
        rad_tail.append(float(np.sqrt(tail / tot)))
    out["radial_tail_fraction_beyond_300_modes"] = rad_tail
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
