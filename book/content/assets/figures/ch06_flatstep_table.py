"""Figure 6.2: the table of 128 cells that bounds the smooth step and its first two derivatives.

Data: the `HCell` literals of `hTabA` (cells 0 to 63), in
BoussinesqBlowup/Num/FlatStepTableData/LowerSegments.lean, and `hTabB` (cells 64 to 127), in
BoussinesqBlowup/Num/FlatStepTableData.lean. Cell k covers [k/128, (k+1)/128] and carries
three polynomials p0, p1, p2 with coefficients over 2^60 in powers of y - k/128 (`toQ`, `pevalM`)
and three error radii e0, e1, e2 over 2^60 (`erat`). `CellOK` in
`BoussinesqBlowup.Num.FlatStepTable` says that on the cell flatStep, its derivative and its second
derivative lie within e0, e1, e2 of p0, p1, p2, and `hTab_sound` proves this for all 128 cells.

Top: the three table polynomials, drawn cell by cell, with the exact curves from ch05_common.py
(the Lean integral by quadrature) underneath. Bottom: the radii e0, e1, e2 per cell. The radii
are far too small to see as boxes around the curves, so they are drawn on their own axis.
"""

from __future__ import annotations

import re

import numpy as np

import figstyle as fsy
from ch05_common import flat_step, flat_step_d1, flat_step_d2
from ch06_certs import SCALE, source

CELL = re.compile(r"⟨\[([^\]]*)\],\s*\[([^\]]*)\],\s*\[([^\]]*)\],\s*(\d+),\s*(\d+),\s*(\d+)⟩")


def table():
    files = {
        "hTabA": source("Num/FlatStepTableData/LowerSegments.lean"),
        "hTabB": source("Num/FlatStepTableData.lean"),
    }
    out = []
    for name, path in files.items():
        text = path.read_text()
        start = text.index(f"def {name} : List HCell :=")
        ends = [text.find(mark, start + 10) for mark in ("\ndef ", "\nend ")]
        end = min([i for i in ends if i >= 0] + [len(text)])
        for m in CELL.finditer(text[start:end]):
            p = [[int(x) for x in re.findall(r"-?\d+", g)] for g in m.groups()[:3]]
            e = [int(x) / SCALE for x in m.groups()[3:]]
            out.append((p, e))
    assert len(out) == 128, len(out)
    return out


def peval(coeffs, t):
    acc = 0.0 * t
    for c in reversed(coeffs):
        acc = acc * t + c / SCALE
    return acc


def main():
    fsy.setup()
    tab = table()
    fig, (a, b) = fsy.figure(6.2, nrows=2, sharex=True, gridspec_kw=dict(height_ratios=[1.3, 1.0]))
    y = np.linspace(0, 1, 2001)
    exact = [flat_step(y), flat_step_d1(y), flat_step_d2(y)]
    cols = [fsy.BLUE, fsy.ORANGE, fsy.GREEN]
    names = ["flatStep", "flatStep′ / 3", "flatStep″ / 12"]
    scale = [1.0, 1 / 3, 1 / 12]
    worst = [0.0, 0.0, 0.0]
    for j in range(3):
        a.plot(y, exact[j] * scale[j], color=fsy.LINE, lw=4.0, solid_capstyle="butt")
    for k, (p, e) in enumerate(tab):
        t = np.linspace(0, 1 / 128, 12)
        yy = k / 128 + t
        for j in range(3):
            v = peval(p[j], t)
            a.plot(yy, v * scale[j], color=cols[j], lw=1.0)
            ex = [flat_step(yy), flat_step_d1(yy), flat_step_d2(yy)][j]
            worst[j] = max(worst[j], float(np.max(np.abs(ex - v))) / max(e[j], 1e-300))
    for j in range(3):
        a.plot([], [], color=cols[j], lw=1.4, label=names[j].replace("′", "'").replace("″", "''"))
    a.plot([], [], color=fsy.LINE, lw=4.0, label="exact (quadrature of the Lean integral)")
    a.axhline(0, color=fsy.MUTED, lw=0.6)
    a.set_ylabel("table polynomial, cell by cell")
    a.legend(loc="lower left", fontsize=8.5)
    a.set_title("the 128 cells of the table")

    ks = (np.arange(128) + 0.5) / 128
    for j, lab in enumerate(["e0 (value)", "e1 (first derivative)", "e2 (second derivative)"]):
        b.semilogy(ks, [e[j] for _, e in tab], "o", ms=2.6, color=cols[j], label=lab)
    b.set_xlabel("y (cell k covers [k/128, (k+1)/128])")
    b.set_ylabel("error radius")
    b.legend(loc="lower center", fontsize=8.5, ncol=3, bbox_to_anchor=(0.5, -0.02))
    b.set_xlim(0, 1)
    fig.tight_layout()
    fsy.save(fig, "ch06-flatstep-table.png")
    e = np.array([e for _, e in tab])
    print("cells", len(tab), "max radii", e.max(axis=0), "min radii", e.min(axis=0))
    print("largest |exact - poly| / radius over sampled points (quadrature error included):", worst)


if __name__ == "__main__":
    main()
