#!/usr/bin/env python3
"""Design the cover of the fluid compensation inequality and generate its Lean modules.

The certificate of `frozen_fluid_compensation` (HWY (4.45), `η₁ = 199/1000`) bounds the smallest
eigenvalue of `S + Q` from below, `S` the symmetric part of the frame matrix of the velocity
derivative of the frozen candidate and `Q` the published compensation, on

  * the inner region `r ≤ 32`: the `64 × 64` blocks of the compensation lower bound in
    `(t, θ)`, `t = π r / 64`, radial nodes `t = i π / 4096` (`tan β = i / 1408`);
  * the outer region `r ≥ 32`: `22 × 64` blocks in `(u, θ)`, `u = 22 / r = cot β`, radial nodes
    `u = k / 1024`;

with the angular nodes `θ = (κ - 1) π / 4096` of the lower bound. Every block has a vertex cover
(`2 ^ a` radial, `2 ^ c` angular cells), a threshold `τ` (the test of
`22 · 2 ^ 96 (S + Q + τ 2 ^ (-24) I)` at every vertex) and the radial exponent `A` of its band;
the budget `τ 2 ^ (-24) + 3 ε + F ≤ 199/1000` with the cell remainders `F` from the moment
bounds of the gradient tables and the block bounds of the lower bound is the one
`fluidInnerBudgetCheck` / `fluidOuterBudgetCheck` evaluate. This script

  * evaluates `S` (the pipeline of `FluidCompensationNode` in floating point) and `Q` (the
    lower-bound generator's evaluation) on the nodes, and chooses the covers;
  * writes the block table `Profile/Data/Compensation/fluid-cover.json` and the mechanical Lean
    modules:

  Profile/FluidCompensationData.lean          radial and swirl numerators in literals of 30 rows
  Profile/FluidCompensationTheta.lean         angles by rounded powers and the trigonometric rows
  Profile/FluidCompensationConversion.lean    rounded conversion tables
  Profile/Certificates/FluidRadialRows{0,1,2}.lean, FluidSwirlRows{0,1,2}.lean   data checks
  Profile/Certificates/FluidThetaRows.lean    the stored angles
  Profile/Certificates/FluidTrigRows{0,1,2}.lean   the stored trigonometric rows
  Profile/Certificates/FluidConversionTables{0,…,14}.lean   the stored conversion tables
  Profile/Certificates/FluidCompensationBudget{Inner,Outer}.lean   the budgets of all blocks
  Profile/Certificates/FluidInnerNodes{s}.lean, FluidOuterNodes{s}.lean   the node checks,
      nine inner nodes `i = 2 m` or twelve outer nodes `k = 4 m` per module
  Profile/FluidCompensationCertificates.lean  the facts of the tables and all node checks

Generation establishes no mathematical claim; the `cega` checks in the generated modules do.

Usage, from the repository root (about three minutes with four BLAS threads):
  python3 -B NavierStokes/Nonuniqueness/Computation/Compensation/generate-fluid-compensation-modules.py
      regenerates the table and every module in memory and compares them byte for byte with the
      tracked files (the default, --check); exit status 1 on a difference.
  ... --write   writes them.   ... --summary   prints the design figures.
"""

import argparse
import importlib.util
import json
import math
import sys
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True

import numpy as np  # noqa: E402

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
HWY = ROOT / "NavierStokes/Nonuniqueness"
PROFILE = HWY / "Profile"
COMP = HWY / "Computation"
M, L, E = 1200, 150, 136
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
CERT = "NavierStokes.Nonuniqueness.Profile.Certificates."
PROF = "NavierStokes.Nonuniqueness.Profile."
# Upper bounds of the coefficient moments of the gradient tables (i, j): sum |c| (k = 0, as a
# multiple of 1/1000), sum |c| K (k = 1), sum |c| K^2 (k = 2), sum |c| T^2 (k = 3), the moments of
# the gradient tables (orders (0,0), (1,0), (2,0), (0,2)) times 1.001, rounded up.
MOMENTS = {(0, 0): [11732, 250, 11806, 3740], (0, 1): [23755, 296, 10570, 11690],
           (0, 2): [2441, 18, 379, 152], (1, 0): [9945, 317, 18840, 2606],
           (1, 1): [12429, 242, 11584, 3859], (1, 2): [2361, 21, 596, 24],
           (2, 0): [4143, 56, 1970, 722], (2, 1): [10155, 89, 1991, 4570],
           (2, 2): [4560, 35, 811, 414]}
SIX = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
WEIGHTS = (1, 2, 2, 1, 2, 1)
EV_INNER = 51 * 2 ** 45      # (35 + 16) / 2^28 in units 2^-73
EV_OUTER = 16 * 2 ** 45      # 16 / 2^28
PI2 = 98697                  # pi^2 <= 98697 / 10000
INNER_NODES_PER_MODULE = 9
OUTER_NODES_PER_MODULE = 12
INNER_A = 4                  # radial nodes i = 2 m, m <= 1024 (tan beta = i / 1408)
OUTER_A = 3                  # radial nodes k = 4 m, m <= 176 (u = k / 1024)
INNER_NODES = 1025
OUTER_NODES = 177


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def moment_sum(e, k):
    i, j = SIX[e]
    return MOMENTS[i, j][k] + MOMENTS[j, i][k]


# ----------------------------------------------------------------------------------------------
# Data

def words(name):
    s = (COMP / "RefinedProfile/Data" / name).read_text().strip()
    return [int(s[16 * i:16 * i + 16], 16) for i in range(len(s) // 16)]


def grid_numerator(w):
    sign, e, f = w >> 63, (w >> 52) & 2047, w & ((1 << 52) - 1)
    mant, ex = (f, -1074) if e == 0 else (f + (1 << 52), e - 1075)
    sh = ex + E
    assert e != 2047 and (sh >= 0 or mant % (1 << -sh) == 0)
    v = mant << sh if sh >= 0 else mant >> -sh
    return -v if sign else v


def arrays():
    u1, u3 = words("u1.hex"), words("u3.hex")
    a = [[grid_numerator(u1[L * m + l]) for l in range(L)] for m in range(M)]
    s = [[grid_numerator(u3[L * m + l]) for l in range(L)] for m in range(M)]
    assert max(abs(v) for r in a + s for v in r) < 2 ** 140

    def x(m, l):
        return a[m][l] if 0 <= m < M else 0
    D = [[3 * x(m, l) + (m * x(m - 1, l) if m else 0) - (m + 1) * x(m + 1, l) for l in range(L)]
         for m in range(M + 1)]
    return a, s, D


def conversion_numerator(l, j):
    n = l + 1
    if j > n:
        return 0
    return (1 if j == 0 else 2) * comb(2 * (n + j), n + j) * comb(2 * (n - j), n - j) * \
        2 ** (600 - 4 * n)


# ----------------------------------------------------------------------------------------------
# Floating-point evaluation and design

def float_tables(a, s, D):
    fa = np.array(a, dtype=float) / 2.0 ** E
    fs = np.array(s, dtype=float) / 2.0 ** E
    fD = np.array(D, dtype=float) / 2.0 ** E
    conv = np.array([[conversion_numerator(l, j) / 2.0 ** 600 for j in range(L + 1)]
                     for l in range(L)])
    mu = np.array([(2 * l + 2) * (2 * l + 3) for l in range(L)], dtype=float)
    return fa, fs, fD, conv, mu


def node_values(beta, theta, tables):
    """The six entries of the symmetric gradient at radius beta and the angles theta."""
    fa, fs, fD, conv, mu = tables
    c = np.cos(2 * np.arange(1203) * beta)
    Z = (c[1:1203] + 2 * c[0:1202] + c[np.abs(np.arange(1202) - 1)]) / 4
    m = np.arange(1201)
    R00 = (m + 1) * Z[1:1202] + m * Z[0:1201]
    RQ = Z[0] + 2 * np.concatenate([[0], np.cumsum(Z[1:1201])])
    RD = R00 - RQ
    H = [R00[:M] @ fa, RQ[:M] @ fa, RD @ fD, RQ @ fD, RD[:M] @ fs, RQ[:M] @ fs]
    J = np.arange(L + 1)
    C2, S2 = np.cos(2 * np.outer(J, theta)), np.sin(2 * np.outer(J, theta))
    lo = np.arange(L)
    Codd, Sodd = np.cos(np.outer(2 * lo + 1, theta)), np.sin(np.outer(2 * lo + 1, theta))
    T = np.cumsum((2 * J * conv)[:, ::-1], axis=1)[:, ::-1]
    Tk = np.concatenate([T, np.zeros((L, 1))], axis=1)
    CP = -((J >= 1) * Tk[:, :L + 1] + Tk[:, 1:L + 2]) / (2 * mu[:, None])
    SwD = np.array([[(((2 * l + 1) if k == l else 0) - (k <= l) - (k < l)) / 2 for k in range(L)]
                    for l in range(L)])
    out = np.zeros((6, len(theta)))
    out[0] = (H[0] @ conv) @ C2
    out[1] = (H[1] @ (-J * conv) + H[2] @ (-J * conv / (2 * mu[:, None]))) @ S2
    out[2] = (H[4] / 2) @ Sodd
    out[3] = (H[3] @ (-2 * J * J * conv / mu[:, None]) + H[1] @ conv) @ C2
    out[4] = (H[5] @ SwD) @ Codd
    out[5] = (H[1] @ conv + H[3] @ CP) @ C2
    return out / 22


def lambda_min(e):
    m = np.stack([np.stack([e[0], e[1], e[2]], -1), np.stack([e[1], e[3], e[4]], -1),
                  np.stack([e[2], e[4], e[5]], -1)], -2)
    return np.linalg.eigvalsh(m)[..., 0]


def fields(qmin):
    a, s, D = arrays()
    tables = float_tables(a, s, D)
    theta = np.arange(2049) * np.pi / 4096
    S = np.zeros((6, 2049, 2049))
    for i in range(2049):
        S[:, i, :] = node_values(math.atan(i / 1408), theta, tables)
    nums = [qmin.numerators(e) for e in qmin.ENTRIES]
    Q = qmin.entry_values(nums)[:, 2:2051, 1:2050]
    lin = np.zeros((2049, 2049))
    for a0 in range(0, 2049, 128):
        lin[a0:a0 + 128] = lambda_min(Q[:, a0:a0 + 128] + S[:, a0:a0 + 128])
    So = np.zeros((6, 705, 2049))
    for k in range(705):
        So[:, k, :] = node_values(math.pi / 2 - math.atan(k / 1024), theta, tables)
    return lin, lambda_min(So), qmin.moment_constants(nums)


def cdiv(x, y):
    return -((-x) // y)


def gradient_error_inner(p, a, c, e):
    st = cdiv(2 ** (65 - 2 * a) * (44 * moment_sum(e, 2) + 2 * moment_sum(e, 1) * (p + 1)) * 85184,
              121 * (1936 + p * p) ** 2)
    sth = cdiv(2 ** (55 - 2 * c) * PI2 * moment_sum(e, 3), 10000)
    return st + sth


def gradient_error_outer(p, a, c, e):
    su = cdiv(2 ** (59 - 2 * a) * (32 * moment_sum(e, 2) + 2 * moment_sum(e, 1) * (p + 1)) * 32768,
              (1024 + p * p) ** 2)
    sth = cdiv(2 ** (55 - 2 * c) * PI2 * moment_sum(e, 3), 10000)
    return su + sth


def budget_holds(tau, ev, errs):
    r = 199 * 2 ** 73 - 1000 * (tau * 2 ** 49 + 3 * ev)
    return r > 0 and 10 ** 6 * sum(WEIGHTS[e] * errs[e] ** 2 for e in range(6)) <= r * r


def design_part(lmin, nbands, err, ev, A):
    """The cheapest admissible cover of every block with radial exponent at most `A`."""
    blocks = {}
    for p in range(nbands):
        for q in range(64):
            out = []
            for a in range(A + 1):
                for c in range(6):
                    ii = np.arange(32 * p, 32 * p + 33, 2 ** (5 - a))
                    jj = np.arange(32 * q, 32 * q + 33, 2 ** (5 - c))
                    lm = float(lmin[np.ix_(ii, jj)].min())
                    tau = max(0, math.ceil(2 ** 24 * (-lm + 1e-6)))
                    if budget_holds(tau, ev, err(p, q, a, c)):
                        out.append(((2 ** a + 1) * (2 ** c + 1), a, c, tau))
            if not out:
                sys.exit(f"block ({p}, {q}) has no admissible cover")
            best = min(out)
            blocks[p, q] = (best[1], best[2], best[3], A)
    return blocks


def design(qmin):
    lin, lout, consts = fields(qmin)
    qf = [int(x) for x in json.loads(
        (PROFILE / "Data/Compensation/minimum-cover.json").read_text())["fields"]]

    def qfield(p, q, f):
        return qf[(64 * p + q) * 16 + f] if q < 64 else 0

    def inner_err(p, q, a, c):
        out = []
        for e in range(6):
            bt = max(qfield(p, q, 3 + e), qfield(p, q + 1, 3 + e))
            bh = max(qfield(p, q, 9 + e), qfield(p, q + 1, 9 + e))
            out.append(qmin.entry_error(bt, bh, a, c, consts[e]["Kt"], consts[e]["Kh"]) +
                       gradient_error_inner(p, a, c, e))
        return out

    inner = design_part(lin, 64, inner_err, EV_INNER, INNER_A)
    outer = design_part(lout, 22, lambda p, q, a, c: [gradient_error_outer(p, a, c, e)
                                                       for e in range(6)], EV_OUTER, OUTER_A)
    return inner, outer


def cover_json(inner, outer):
    out = {}
    for key, blocks, nb in (("inner", inner, 64), ("outer", outer, 22)):
        out[key] = [str(x) for p in range(nb) for q in range(64) for x in blocks[p, q]]
    return json.dumps(out) + "\n"


# ----------------------------------------------------------------------------------------------
# Lean text helpers

def cond_tree(var, items, indent):
    """A balanced `cond` tree over `var` selecting items[k] for `var = k`."""
    def rec(lo, hi, ind):
        pad = " " * ind
        if hi - lo == 1:
            return pad + items[lo]
        mid = (lo + hi) // 2

        def sub(x, y):
            body = rec(x, y, ind + 2)
            return " " * (ind + 2) + ("(" + body.lstrip() + ")" if y - x > 1 else body.lstrip())
        return pad + f"cond (Nat.blt {var} {mid})\n" + sub(lo, mid) + "\n" + sub(mid, hi)
    return rec(0, len(items), indent)


def import_line(module, prefix="public import"):
    line = f"{prefix} {module}"
    return line if len(line) <= 100 else f"{prefix}\n  {module}"



# ----------------------------------------------------------------------------------------------
# Table modules

ROWS = 5


def data_module():
    out = [HEADER]
    out.append("""public import NavierStokes.Nonuniqueness.Profile.RefinedDataRadial
public import NavierStokes.Nonuniqueness.Profile.RefinedDataSwirl
public import CAS.Numerics.Binary64Grid
public import CAS.Numerics.PackedLinearAlgebra
public meta import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.Profile.RefinedDataRadial
meta import NavierStokes.Nonuniqueness.Profile.RefinedDataSwirl
meta import CAS.Numerics.Binary64Grid
meta import CAS.Numerics.PackedSlots

/-!
# Radial and swirl numerators of the refined candidate for the gradient

Every radial and swirl word of the refined candidate is a multiple of `2 ^ (-136)` below `16` in
absolute value. The gradient certificate combines the coefficient rows with the radial modes in
biased slots of `232` bits, so the numerators on the grid with `136` fractional bits are stored at
that width: `fluidGridRow` turns a row of `150` words into its row of biased numerators
(`biasedGridWord`), and the rows are stored in literals of `30` rows, computed during elaboration
from the word rows of `RefinedDataRadial` and `RefinedDataSwirl`. `fluidRadialRowAt m` and
`fluidSwirlRowAt m` read radial row `m` through a balanced `cond` tree and one shift; the
certificates `Certificates.FluidRadialRows*` and `Certificates.FluidSwirlRows*` compare every
stored numerator with the shift decoding of its word (`gridRowCheck`).

`fluidDivergenceRow m` is the row of `3 x m + m x (m - 1) - (m + 1) x (m + 1)` of the radial
numerators `x` (zero outside `m < 1200`), `-2 μ_l` times the polar coefficient after the
overwrite.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The biased numerators on the grid `2 ^ (-136)` of a row of `150` words, in slots of
`232` bits. -/
def fluidGridRow (row : ℕ) : ℕ :=
  packSlots 232 150 fun l ↦ biasedGridWord 232 136 (CAS.Numerics.slot 64 l row)

""")
    for name, src in (("Radial", "refinedRadialWordRows"), ("Swirl", "refinedSwirlWordRows")):
        for b in range(40):
            out.append(f"""/-- {name} rows `{30*b}` to `{30*b+29}` of the refined candidate, grid `2 ^ (-136)`. -/
def fluid{name}Block_{b} : ℕ :=
  nat_literal% (packSlots (232 * 150) 30 fun r ↦
    fluidGridRow ({src}.getNat ({30*b} + r)))

""")
        out.append(f"""/-- Stored block `b` of the {name.lower()} rows, selected by a balanced `cond` tree. -/
def fluid{name}Block (b : ℕ) : ℕ :=
""" + cond_tree("b", [f"fluid{name}Block_{b}" for b in range(40)], 2) + "\n\n")
        out.append(f"""/-- {name} row `m` on the grid `2 ^ (-136)`, from its stored block. -/
def fluid{name}RowAt (m : ℕ) : ℕ :=
  CAS.Numerics.slot (232 * 150) (m % 30) (fluid{name}Block (m / 30))

""")
    out.append("""/-- The row of `3 x m + m x (m - 1) - (m + 1) x (m + 1)` of the radial numerators `x`, in
biased slots of `232` bits; rows past the last radial index are zero. -/
def fluidDivergenceRow (m : ℕ) : ℕ :=
  packedRowCombination 232 150 3 (2 ^ 12)
    (fun j ↦ cond (Nat.beq j 0) (2 ^ 12 + 3)
      (cond (Nat.beq j 1) (2 ^ 12 + m) (2 ^ 12 - (m + 1))))
    (fun j ↦ cond (Nat.beq j 0) (cond (Nat.blt m 1200) (fluidRadialRowAt m) (biasRow 232 150))
      (cond (Nat.beq j 1)
        (cond (Nat.beq m 0) (biasRow 232 150) (fluidRadialRowAt (m - 1)))
        (cond (Nat.blt (m + 1) 1200) (fluidRadialRowAt (m + 1)) (biasRow 232 150))))

end NavierStokes.SpectralProfile
""")
    return ''.join(out)


def theta_module():
    out = [HEADER, """public import CAS.Numerics.RotationIteration
public import CAS.Numerics.TrigTable
public meta import CAS.Numerics.NatLiteral
meta import CAS.Numerics.RotationIteration
meta import CAS.Numerics.TrigTable

/-!
# The angular trigonometric rows of the gradient certificate

The angular nodes are those of the compensation lower bound, `θ = (κ - 1) π / 4096`,
`κ ≤ 2050`. The cosines and sines of `k π / 4096`, `k < 8192`, come from the rounded powers of the
rotation by `π / 4096` (`rotationRows`), with the base `trigPi 2048 48 1`; they are within
`4 k` of `2 ^ 48` times their values and carry the bias `2 ^ 50` (`fluidThetaCos`,
`fluidThetaSin`, slots of `52` bits). The row `fluidTrigCosRow k` holds `cos (k θ)` at the `2051`
angular nodes, rebiased to slots of `128` bits, and likewise `fluidTrigSinRow k`; the rows are
stored in literals of five rows, and the certificates `Certificates.FluidTrigRows*` compare every
stored row with its definition.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The biased base `(2 ^ 50 + c, 2 ^ 50 + s)` of the rotation by `π / 4096`, from
`trigPi 2048 48 1`. -/
def fluidThetaBase : ℕ × ℕ :=
  (2 ^ 50 + (trigPi 2048 48 1).1.toNat, 2 ^ 50 + (trigPi 2048 48 1).2.toNat)

/-- The biased cosines of `k π / 4096`, `k < 8192`, in slots of `52` bits. -/
def fluidThetaCos : ℕ :=
  nat_literal% (rotationRows 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 52 8192).1

/-- The biased sines of `k π / 4096`, `k < 8192`, in slots of `52` bits. -/
def fluidThetaSin : ℕ :=
  nat_literal% (rotationRows 48 (2 ^ 50) fluidThetaBase.1 fluidThetaBase.2 52 8192).2

/-- The row of `cos (k θ)` at the angular nodes `θ = (κ - 1) π / 4096`, `κ < 2051`: the stored
cosine of index `k (κ - 1)` modulo `8192`, rebiased to slots of `128` bits. -/
def fluidTrigCosRow (k : ℕ) : ℕ :=
  packSlots 128 2051 fun κ ↦
    Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add κ 8191)) 8192) fluidThetaCos)
      (2 ^ 127)) (2 ^ 50)

/-- The row of `sin (k θ)` at the angular nodes, as `fluidTrigCosRow`. -/
def fluidTrigSinRow (k : ℕ) : ℕ :=
  packSlots 128 2051 fun κ ↦
    Nat.sub (Nat.add (slot 52 (Nat.mod (Nat.mul k (Nat.add κ 8191)) 8192) fluidThetaSin)
      (2 ^ 127)) (2 ^ 50)

"""]
    for kind, n in (("Cos", 303), ("Sin", 302)):
        nb = (n + ROWS - 1) // ROWS
        for b in range(nb):
            cnt = min(ROWS, n - ROWS * b)
            out.append(f"""/-- The stored rows `fluidTrig{kind}Row k`, `{ROWS*b} ≤ k < {ROWS*b+cnt}`. -/
def fluidTrig{kind}Block_{b} : ℕ :=
  nat_literal% (packSlots (128 * 2051) {cnt} fun r ↦ fluidTrig{kind}Row ({ROWS*b} + r))

""")
        out.append(f"""/-- Stored block `b` of the rows `fluidTrig{kind}Row`. -/
def fluidTrig{kind}Block (b : ℕ) : ℕ :=
""" + cond_tree("b", [f"fluidTrig{kind}Block_{b}" for b in range(nb)], 2) + "\n\n")
        out.append(f"""/-- The stored row `fluidTrig{kind}Row k`. -/
def fluidTrig{kind}RowAt (k : ℕ) : ℕ :=
  slot (128 * 2051) (k % {ROWS}) (fluidTrig{kind}Block (k / {ROWS}))

""")
    out.append("end NavierStokes.SpectralProfile\n")
    return ''.join(out)


def conv_module():
    out = [HEADER, """public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows
public meta import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.Profile.AngularConversionRows

/-!
# Rounded conversion tables of the gradient certificate

The angular sums of the gradient tables are combinations of `cos (2 j θ)`, `sin (2 j θ)` and
`cos ((2 k + 1) θ)` with the conversion numerators
`conv l j = conversionNumerator 150 l j / 2 ^ 600` and simple factors. The gradient certificate
converts the angular coefficients of a node to these modes with the tables below, each entry
rounded to the nearest multiple of `2 ^ (-80)` and stored
in a biased slot of `160` bits (`fluidConvEntry`):

* `fluidConvYRow l`, `conv l j`: the radial angular sum `P_{2 l + 2} (cos θ)`;
* `fluidConvDYRow l`, `-j conv l j`: half its derivative;
* `fluidConvPolRow l`, `-j conv l j / (2 μ_l)`: the polar angular sum with `-1 / (4 μ_l)`;
* `fluidConvDPolRow l`, `-2 j ^ 2 conv l j / μ_l`: its derivative with `-1 / (2 μ_l)`;
* `fluidConvCPolSRow l`, `-([1 ≤ k] T l k + T l (k + 1)) / (2 μ_l)` with
  `T l k = ∑_{j ≥ k} 2 j conv l j`: the polar sum of `cos θ sin (2 j θ) / sin θ` in the modes
  `cos (2 k θ)`, with `-1 / (2 μ_l)`;
* `fluidConvSwDRow l`, `((2 l + 1) [k = l] - [k ≤ l] - [k < l]) / 2`: half of
  `∂_θ sin ((2 l + 1) θ) - cos θ sin ((2 l + 1) θ) / sin θ` in the modes `cos ((2 k + 1) θ)`,
  exact.

Here `μ_l = (2 l + 2) (2 l + 3)`. The certificate `Certificates.FluidConversionTables` compares
every stored entry with its rational value.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The nearest integer to `2 ^ 80 num / den`, added to (`neg = false`) or subtracted from
(`neg = true`) the bias `2 ^ 159`. -/
def fluidConvEntry (neg : Bool) (num den : ℕ) : ℕ :=
  cond neg (Nat.sub (2 ^ 159) (Nat.div (Nat.add (Nat.shiftLeft num 81) den) (Nat.mul 2 den)))
    (Nat.add (2 ^ 159) (Nat.div (Nat.add (Nat.shiftLeft num 81) den) (Nat.mul 2 den)))

/-- `μ_l = (2 l + 2) (2 l + 3)`. -/
def fluidMu (l : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 2 l) 2) (Nat.add (Nat.mul 2 l) 3)

/-- The conversion numerator `conversionNumerator 150 l j`, read from the central binomials. -/
def fluidCn (l j : ℕ) : ℕ := conversionNumeratorFast 150 l j

/-- `T l k = ∑_{k ≤ j ≤ 150} 2 j conversionNumerator 150 l j`. -/
def fluidCnTail (l k : ℕ) : ℕ :=
  natSum (Nat.sub 151 k) fun i ↦ Nat.mul (Nat.mul 2 (Nat.add k i)) (fluidCn l (Nat.add k i))

/-- Row `l` of `conv l j`, `j ≤ 150`. -/
def fluidConvYRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦ fluidConvEntry false (fluidCn l j) (2 ^ 600)

/-- Row `l` of `-j conv l j`, `j ≤ 150`. -/
def fluidConvDYRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦ fluidConvEntry true (Nat.mul j (fluidCn l j)) (2 ^ 600)

/-- Row `l` of `-j conv l j / (2 μ_l)`, `j ≤ 150`. -/
def fluidConvPolRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦
    fluidConvEntry true (Nat.mul j (fluidCn l j)) (Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600))

/-- Row `l` of `-2 j ^ 2 conv l j / μ_l`, `j ≤ 150`. -/
def fluidConvDPolRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun j ↦
    fluidConvEntry true (Nat.mul (Nat.mul 2 (Nat.mul j j)) (fluidCn l j))
      (Nat.mul (fluidMu l) (2 ^ 600))

/-- Row `l` of `-([1 ≤ k] T l k + T l (k + 1)) / (2 μ_l)`, `k ≤ 150`. -/
def fluidConvCPolSRow (l : ℕ) : ℕ :=
  packSlots 160 151 fun k ↦
    fluidConvEntry true
      (Nat.add (cond (Nat.beq k 0) 0 (fluidCnTail l k)) (fluidCnTail l (Nat.add k 1)))
      (Nat.mul (Nat.mul 2 (fluidMu l)) (2 ^ 600))

/-- Row `l` of `((2 l + 1) [k = l] - [k ≤ l] - [k < l]) / 2`, `k < 150`, exact. -/
def fluidConvSwDRow (l : ℕ) : ℕ :=
  packSlots 160 150 fun k ↦
    Nat.sub (Nat.add (2 ^ 159) (cond (Nat.beq k l) (Nat.mul (Nat.add (Nat.mul 2 l) 1) (2 ^ 79)) 0))
      (Nat.add (cond (Nat.ble k l) (2 ^ 79) 0) (cond (Nat.blt k l) (2 ^ 79) 0))

"""]
    for name, width in (("Y", 151), ("DY", 151), ("Pol", 151), ("DPol", 151), ("CPolS", 151),
                        ("SwD", 150)):
        out.append(f"""/-- The stored rows `fluidConv{name}Row l`, `l < 150`. -/
def fluidConv{name} : ℕ := nat_literal% (packSlots (160 * {width}) 150 fluidConv{name}Row)

/-- The stored row `fluidConv{name}Row l`. -/
def fluidConv{name}RowAt (l : ℕ) : ℕ := slot (160 * {width}) l fluidConv{name}

""")
    out.append("end NavierStokes.SpectralProfile\n")
    return ''.join(out)


# ----------------------------------------------------------------------------------------------
# Certificate modules

CERTS = PROFILE / "Certificates"
RADIAL_ROWS_PER_MODULE = 400
TRIG_ROWS_PER_MODULE = 101
CONV_ROWS_PER_MODULE = 10


def cert_module(doc, module, body):
    return (HEADER + import_line(PROF + module) + "\n" + import_line(
        "CAS.Numerics.Tactic") + "\n" + import_line(PROF + module, "meta import") +
        "\n\n/-!\n" + doc + "-/\n\n@[expose] public section\n\nnamespace NavierStokes.SpectralProfile"
        "\n\nopen CAS.Numerics\n\n" + body + "\nend NavierStokes.SpectralProfile\n")


def data_cert(name, b):
    lo = RADIAL_ROWS_PER_MODULE * b
    hi = lo + RADIAL_ROWS_PER_MODULE - 1
    kind = name.lower()
    doc = (f"# {name} data rows {lo} to {hi} of the gradient certificate\n\n"
           f"Every stored {kind} row holds the grid numerators of the words of its refined\n"
           f"coefficients, each at most `2 ^ 140` (`fluidDataRowCheck`), checked with `cega [fast]`.\n")
    body = (f"""/-- Refined {kind} rows `{lo} ≤ m ≤ {hi}` agree exactly with their stored grid numerators
at scale `2^136`. Each row has `150` signed `232`-bit slots satisfying the `141`-bit guard,
so every numerator has absolute value at most `2^140`. The binder is relative to row `{lo}`. -/
"""
            f"theorem fluid{name}RowCheck_range{b} : ∀ m : Fin {RADIAL_ROWS_PER_MODULE},\n"
            f"    fluidDataRowCheck (fluid{name}RowAt ({RADIAL_ROWS_PER_MODULE} * {b} + m.val))\n"
            f"      (refined{name}WordRows.getNat ({RADIAL_ROWS_PER_MODULE} * {b} + m.val)) = true := by\n"
            f"  cega [fast, batch := 50]\n")
    return cert_module(doc, "FluidCompensationTables", body)


def theta_cert():
    doc = ("# The stored angles of the gradient certificate\n\n"
           "The stored cosines and sines of `k π / 4096` are the rounded powers of the rotation by\n"
           "`π / 4096` (`fluidThetaCheck`), checked with `cega [fast]`.\n")
    body = ("""/-- The stored cosine and sine arrays equal the `8192` rounded rotation powers from
`fluidThetaBase`, computed at scale `2^48` with bias `2^50` in `52`-bit slots. The base
approximates rotation by `π / 4096`; the `Fin 1` binder carries no table index. -/
"""
            "theorem fluidThetaCheck_eq_true : ∀ _b : Fin 1, fluidThetaCheck = true := by\n"
            "  cega [fast, batch := 1]\n")
    return cert_module(doc, "FluidCompensationAngles", body)


def trig_cert(b):
    lo, n = TRIG_ROWS_PER_MODULE * b, TRIG_ROWS_PER_MODULE
    doc = (f"# Trigonometric rows {lo} to {lo + n - 1} of the gradient certificate\n\n"
           "The stored rows of the cosines and sines of the angular nodes are their definitions\n"
           "(`fluidTrigRowsCheck`), checked with `cega [fast]`.\n")
    body = (f"""/-- Cosine rows `{lo} ≤ k < {lo + n}` and sine rows `{lo} ≤ k < {min(lo + n, 302)}` equal
their packed definitions. Each has `2051` biased `128`-bit slots at scale `2^48`, selecting
rotation index `k (κ - 1) mod 8192` at angular node `(κ - 1) π / 4096`. The sine equality
is omitted at `k = 302`; the binder is relative to frequency `{lo}`. -/
"""
            f"theorem fluidTrigRowsCheck_range{b} : ∀ k : Fin {n},\n"
            f"    fluidTrigRowsCheck ({lo} + k.val) = true := by\n  cega [fast, batch := 8]\n")
    return cert_module(doc, "FluidCompensationAngles", body)


def conv_cert(b):
    lo, n = CONV_ROWS_PER_MODULE * b, CONV_ROWS_PER_MODULE
    doc = (f"# Rows {lo} to {lo + n - 1} of the stored conversion tables of the gradient certificate\n\n"
           "The six stored conversion tables are their definitions and every entry is at most\n"
           "`2 ^ 89` (`fluidConversionCheck`), checked with `cega [fast]`.\n")
    body = (f"""/-- For angular indices `{lo} ≤ l < {lo + n}`, all six stored conversion rows equal their
definitions at scale `2^80` in `160`-bit slots, with absolute entries at most `2^89`.
The `Y`, `DY`, `Pol`, `DPol` and `CPolS` rows have `151` slots; `SwD` has `150`.
The binder is relative to angular index `{lo}`. -/
"""
            f"theorem fluidConversionCheck_range{b} : ∀ l : Fin {n},\n"
            f"    fluidConversionCheck ({lo} + l.val) = true := by\n"
            "  cega [fast, batch := 5]\n")
    return cert_module(doc, "FluidCompensationTables", body)


def budget_cert(kind, nb):
    doc = (f"# The budgets of the {kind.lower()} blocks of the fluid compensation inequality\n\n"
           f"Every {kind.lower()} block passes `fluid{kind}BudgetCheck`: its exponents, and the threshold, the\n"
           "value error and the Frobenius norm of the cell remainders add up to at most\n"
           "`199 / 1000`. Checked with `cega [fast]`.\n")
    body = (f"""/-- All `{nb} × 64` {kind.lower()} blocks have radial exponents `a ≤ A ≤ {4 if kind == "Inner" else 3}`,
angular exponent `c ≤ 5`, and a band-constant `A`. Their margin
`R = 199 * 2^73 - 1000 (τ * 2^49 + 3 ε)` is positive and satisfies
`10^6 * ∑ e, w_e E_e^2 ≤ R^2`, with weights `1, 2, 2, 1, 2, 1`, error units `2^-73`, and
`ε = {51 if kind == "Inner" else 16} * 2^45`. The flattened block index is `b = 64 p + q`. -/
"""
            f"theorem fluid{kind}BudgetCheck_all : ∀ b : Fin {64 * nb},\n"
            f"    fluid{kind}BudgetCheck (b.val / 64) (b.val % 64) = true := by\n"
            "  cega [fast, batch := 256]\n")
    return cert_module(doc, "FluidCompensationCheck", body)


def node_shards(kind):
    total, per = (INNER_NODES, INNER_NODES_PER_MODULE) if kind == "Inner" else (
        OUTER_NODES, OUTER_NODES_PER_MODULE)
    return [(s, min(per, total - per * s)) for s in range((total + per - 1) // per)]


def node_cert(kind, s, n):
    per, stride = (INNER_NODES_PER_MODULE, 2) if kind == "Inner" else (OUTER_NODES_PER_MODULE, 4)
    lo = stride * per * s
    hi = stride * (per * s + n - 1)
    var = "i" if kind == "Inner" else "k"
    doc = (f"# {kind} radial nodes {var} = {lo} to {hi} of the fluid compensation inequality\n\n"
           f"Every {kind.lower()} radial node `{var} = {stride} ({per} · {s} + n)`, `n < {n}`, passes its guard and the\n"
           "vertex tests of the blocks that contain it (`fluid" + kind + "NodeCheck`), checked with\n"
           "`cega [fast]`.\n")
    body = (f"""/-- At {kind.lower()} radial nodes `{var} = {stride} ({per} * {s} + n)`, `n < {n}` (indices
`{lo}` through `{hi}`, step `{stride}`), the node has `{"tan β = i / 1408" if kind == "Inner" else "cot β = k / 1024"}`.
Its scaled `H` entries are within `2^61` of biases `2^93` (`2^92` for swirl row `4`), and its
scaled `Y` entries are within `2^60` of `2^79`. At the selected angular vertices of all
containing bands, Sylvester's test checks `{"22 Q + G" if kind == "Inner" else "G"}` with diagonal shift
`22 τ * 2^72`, using `128`-bit gradient rows{" and `116`-bit compensation rows" if kind == "Inner" else ""}.
Positive band-boundary nodes check the preceding band. -/
"""
            f"theorem fluid{kind}NodeCheck_range{s} : ∀ n : Fin {n},\n"
            f"    fluid{kind}NodeCheck ({stride} * ({per} * {s} + n.val)) = true := by\n"
            f"  cega [fast, batch := {n}]\n")
    return cert_module(doc, "FluidCompensationCheck", body)


def conv_facts_proof():
    per, nb = CONV_ROWS_PER_MODULE, 150 // CONV_ROWS_PER_MODULE
    lines = [f"    have key : ∀ b < {nb}, ∀ n < {per}, fluidConversionCheck ({per} * b + n) = true := by",
             "      intro b hb n hn", "      interval_cases b"]
    for b in range(nb):
        lines += [f"      · have := fluidConversionCheck_range{b} ⟨n, hn⟩",
                  f"        rwa [show {per * b} + n = {per} * {b} + n by norm_num] at this"]
    lines += [f"    have h := key (l / {per}) (by omega) (l % {per}) (Nat.mod_lt _ (by norm_num))",
              "    rwa [Nat.div_add_mod] at h"]
    return "\n".join(lines)


def certificates_module():
    out = [HEADER]
    mods = [f"FluidRadialRows{b}" for b in range(3)] + [f"FluidSwirlRows{b}" for b in range(3)]
    mods += ["FluidThetaRows", "FluidTrigRows0", "FluidTrigRows1", "FluidTrigRows2"]
    mods += [f"FluidConversionTables{b}" for b in range(150 // CONV_ROWS_PER_MODULE)]
    mods += ["FluidCompensationBudgetInner", "FluidCompensationBudgetOuter"]
    mods += [f"FluidInnerNodes{s}" for s, _ in node_shards("Inner")]
    mods += [f"FluidOuterNodes{s}" for s, _ in node_shards("Outer")]
    imports = [PROF + "Certificates.AngularConversionRows", PROF + "FluidCompensationValues"]
    imports += [CERT + m for m in mods]
    out.append("\n".join(import_line(m) for m in sorted(imports)) + "\n")
    out.append("""
/-!
# The certificates of the fluid compensation inequality

The finite facts of the stored tables (`fluidTableFacts`), the budgets of all blocks and the node
checks of all radial nodes, `i = 2 m`, `m ≤ 1024`, inside (`fluidInnerNodeCheck_all`) and
`k = 4 m`, `m ≤ 176`, outside (`fluidOuterNodeCheck_all`), assembled from the certificate modules.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The finite facts of the stored tables. -/
theorem fluidTableFacts : FluidTableFacts where
  radial m hm := by
    rcases (show m < 400 ∨ (400 ≤ m ∧ m < 800) ∨ 800 ≤ m by omega) with h | ⟨h1, h2⟩ | h
    · have := fluidRadialRowCheck_range0 ⟨m, h⟩
      rwa [show 400 * 0 + m = m by omega] at this
    · have := fluidRadialRowCheck_range1 ⟨m - 400, by omega⟩
      rwa [show 400 * 1 + (m - 400) = m by omega] at this
    · have := fluidRadialRowCheck_range2 ⟨m - 800, by omega⟩
      rwa [show 400 * 2 + (m - 800) = m by omega] at this
  swirl m hm := by
    rcases (show m < 400 ∨ (400 ≤ m ∧ m < 800) ∨ 800 ≤ m by omega) with h | ⟨h1, h2⟩ | h
    · have := fluidSwirlRowCheck_range0 ⟨m, h⟩
      rwa [show 400 * 0 + m = m by omega] at this
    · have := fluidSwirlRowCheck_range1 ⟨m - 400, by omega⟩
      rwa [show 400 * 1 + (m - 400) = m by omega] at this
    · have := fluidSwirlRowCheck_range2 ⟨m - 800, by omega⟩
      rwa [show 400 * 2 + (m - 800) = m by omega] at this
  theta := fluidThetaCheck_eq_true 0
  trig k hk := by
    rcases (show k < 101 ∨ (101 ≤ k ∧ k < 202) ∨ 202 ≤ k by omega) with h | ⟨h1, h2⟩ | h
    · have := fluidTrigRowsCheck_range0 ⟨k, h⟩
      rwa [show 0 + k = k by omega] at this
    · have := fluidTrigRowsCheck_range1 ⟨k - 101, by omega⟩
      rwa [show 101 + (k - 101) = k by omega] at this
    · have := fluidTrigRowsCheck_range2 ⟨k - 202, by omega⟩
      rwa [show 202 + (k - 202) = k by omega] at this
  conv l hl := by
%CONV%
  binom n hn := centralBinomLiteral_check ⟨n, hn⟩

""".replace("%CONV%", conv_facts_proof()))
    for kind, stride, per, last in (("Inner", 2, INNER_NODES_PER_MODULE, INNER_NODES - 1),
                                    ("Outer", 4, OUTER_NODES_PER_MODULE, OUTER_NODES - 1)):
        shards = node_shards(kind)
        var = "i" if kind == "Inner" else "k"
        out.append(f"""/-- Every {kind.lower()} radial node `{var} = {stride} m`, `m ≤ {last}`, passes its checks. -/
theorem fluid{kind}NodeCheck_all {{m : ℕ}} (hm : m ≤ {last}) :
    fluid{kind}NodeCheck ({stride} * m) = true := by
  have key : ∀ s < {len(shards)}, ∀ n < {per}, {per} * s + n ≤ {last} →
      fluid{kind}NodeCheck ({stride} * ({per} * s + n)) = true := by
    intro s hs n hn hsn
    interval_cases s
""")
        for sh, cnt in shards:
            bound = "hn" if cnt == per else "(by omega)"
            out.append(f"    · exact fluid{kind}NodeCheck_range{sh} ⟨n, {bound}⟩\n")
        out.append(f"""  have h := key (m / {per}) (by omega) (m % {per}) (Nat.mod_lt _ (by norm_num)) (by omega)
  rwa [Nat.div_add_mod] at h

""")
    out.append("end NavierStokes.SpectralProfile\n")
    return "".join(out)


def certificate_outputs():
    out = {}
    for name in ("Radial", "Swirl"):
        for b in range(3):
            out[CERTS / f"Fluid{name}Rows{b}.lean"] = data_cert(name, b)
    out[CERTS / "FluidThetaRows.lean"] = theta_cert()
    for b in range(3):
        out[CERTS / f"FluidTrigRows{b}.lean"] = trig_cert(b)
    for b in range(150 // CONV_ROWS_PER_MODULE):
        out[CERTS / f"FluidConversionTables{b}.lean"] = conv_cert(b)
    out[CERTS / "FluidCompensationBudgetInner.lean"] = budget_cert("Inner", 64)
    out[CERTS / "FluidCompensationBudgetOuter.lean"] = budget_cert("Outer", 22)
    for kind in ("Inner", "Outer"):
        for sh, cnt in node_shards(kind):
            out[CERTS / f"Fluid{kind}Nodes{sh}.lean"] = node_cert(kind, sh, cnt)
    out[PROFILE / "FluidCompensationCertificates.lean"] = certificates_module()
    return out


# ----------------------------------------------------------------------------------------------
# Main

def outputs(with_design=True):
    out = {
        PROFILE / "FluidCompensationData.lean": data_module(),
        PROFILE / "FluidCompensationTheta.lean": theta_module(),
        PROFILE / "FluidCompensationConversion.lean": conv_module(),
    }
    out.update(certificate_outputs())
    if with_design:
        qmin = load("qmin", COMP / "Compensation/generate-compensation-minimum-modules.py")
        inner, outer = design(qmin)
        out[PROFILE / "Data/Compensation/fluid-cover.json"] = cover_json(inner, outer)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--write", action="store_true", help="write the files")
    parser.add_argument("--summary", action="store_true", help="print the design figures")
    args = parser.parse_args()
    files = outputs()
    bad = 0
    for path, text in files.items():
        if args.write:
            path.write_text(text)
        elif not path.is_file() or path.read_text() != text:
            print(f"differs: {path.relative_to(ROOT)}")
            bad += 1
    if args.summary:
        cover = json.loads(files[PROFILE / "Data/Compensation/fluid-cover.json"])
        for key, nb in (("inner", 64), ("outer", 22)):
            f = [int(x) for x in cover[key]]
            blocks = [f[4 * b:4 * b + 4] for b in range(nb * 64)]
            nodes = sum(2 ** blocks[64 * p][3] for p in range(nb)) + 1
            tests = sum((2 ** b[0] + 1) * (2 ** b[1] + 1) for b in blocks)
            print(f"{key}: {nb} bands, {nodes} radial nodes, {tests} vertex tests")
    if not args.write:
        print("all generated files equal the tracked ones" if bad == 0 else f"{bad} differ")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
