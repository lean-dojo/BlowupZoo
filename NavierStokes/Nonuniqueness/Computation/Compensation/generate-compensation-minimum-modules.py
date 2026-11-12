#!/usr/bin/env python3
"""Design the cover of the compensation lower bound and generate its Lean modules.

The certificate of `publishedCompensation_quadForm_ge` (the lower bound `Q ⪰ -δ_Q I` with
`δ_Q = 1 / 5000`) evaluates the six compensation entries at the nodes
`(t, θ) = ((ι - 2) π / 4096, (κ - 1) π / 4096)` of the fine grid on `[0, π / 2] ^ 2`, extended by
two radial and one angular node beyond each side. The square is divided into `64 × 64` blocks of
`32 × 32` fine cells. Every block `(p, q)` has its own vertex cover, `2 ^ a` radial and `2 ^ c`
angular cells, a vertex threshold `(τ - 2 ^ 22) / 2 ^ 24`, and bounds `b` of the radial and the
angular second differences of each entry, in units of `2 ^ 72` of the packed values. This script

  * evaluates the entries in floating point (the design is a proposal; the Lean checks decide),
  * chooses for every block the bounds of the second differences on its samples, the threshold
    from the smallest eigenvalue on its fine nodes, and the smallest vertex cover whose exact
    integer budget (the one `compensationMinimumBudgetCheck` computes) closes,
  * writes the block table `Profile/Data/Compensation/minimum-cover.json` and the mechanical
    Lean modules:

  Profile/CompensationMinimumTrig.lean                  cosine table and angular row definition
  Profile/CompensationMinimumAngular{Cos,EvenSin,OddSin}.lean   stored angular rows
  Profile/CompensationMinimumCoefficients.lean          coefficients on the grid 2 ^ (-40)
  Profile/CompensationMinimumCoefficientBounds.lean     their bounds, block by block
  Profile/CompensationMinimumCover.lean                 the block table and the moment constants
  Profile/Certificates/CompensationMinimumTrig{0,1}.lean          checks of the cosine table
  Profile/Certificates/CompensationMinimumAngularRows{0,1,2}.lean checks of the angular rows
  Profile/Certificates/CompensationMinimumCoefficientRows{0,1}.lean checks of the coefficients
  Profile/Certificates/CompensationMinimumMoment.lean   the angular fourth moment
  Profile/Certificates/CompensationMinimumBudget.lean   the budget of every block
  Profile/Certificates/CompensationMinimumRows{k}.lean  the checks of the half bands
  Profile/CompensationMinimumRows.lean                  all half bands

Generation establishes no mathematical claim; the `cega [fast]` checks in the generated modules do.

Usage, from the repository root (about ten seconds with two BLAS threads):
  python3 -B NavierStokes/Nonuniqueness/Computation/Compensation/generate-compensation-minimum-modules.py
      regenerates the table and every module in memory and compares them byte for byte with the
      tracked files (the default, --check); it exits with status 1 on a difference.
  ... --write   writes them.
"""

import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
PROFILE = ROOT / "NavierStokes/Nonuniqueness/Profile"
ENTRIES = ("A11", "A12", "A13", "A22", "A23", "A33")
RADIAL_SINE = (0, 0, 1, 0, 1, 1)
ANGULAR_SINE = (0, 1, 1, 0, 1, 0)
ANGULAR = (("Cos", "even cosines `cos (2 l θ)`"), ("EvenSin", "even sines `sin ((2 l + 2) θ)`"),
           ("OddSin", "odd sines `sin ((2 l + 1) θ)`"))
G = 2048            # fine cells on [0, π / 2]
NB = 64             # blocks per side
BS = G // NB        # fine cells per block
EV = Fraction(35, 2 ** 28)   # bound of the value error, `compensationMinimumValues_approx`
ROWS_PER_BLOCK = 5  # angular rows per stored literal
CHECK_BUDGET_S = 30.0  # estimated kernel seconds per module of half-band checks
COEFF_BLOCKS = 10
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
CERT = "NavierStokes.Nonuniqueness.Profile.Certificates."
PROF = "NavierStokes.Nonuniqueness.Profile."


# ----------------------------------------------------------------------------------------------
# Data and design

def numerators(entry):
    rows = []
    for b in range(COEFF_BLOCKS):
        d = json.loads((PROFILE / f"Data/Compensation/Grid/{entry}_{b}.json").read_text())
        rows += [int(x) for x in d["numerators"]]
    return [rows[150 * m:150 * m + 150] for m in range(300)]


def radial_frequency(s):
    return [2 * m + 1 + RADIAL_SINE[s] for m in range(300)]


def angular_frequency(s):
    return [[2 * l, 2 * l + 2, 2 * l + 1, 2 * l, 2 * l + 2, 2 * l][s] for l in range(150)]


def moment_constants(nums):
    """Integer bounds `Kt ≥ (11/12) M4 + M2A2 / 8` and `Kh ≥ (11/48) A4 + M2A2 / 2`, with the
    angular fourth moment bounded through the grid coefficients `⌊n / 2 ^ 88⌋`."""
    out = []
    for s in range(6):
        n, fr, fa = nums[s], radial_frequency(s), angular_frequency(s)
        m4 = Fraction(sum(abs(n[m][l]) * fr[m] ** 4 for m in range(300) for l in range(150)),
                      2 ** 128)
        m2a2 = Fraction(sum(abs(n[m][l]) * fr[m] ** 2 * fa[l] ** 2
                            for m in range(300) for l in range(150)), 2 ** 128)
        n4 = sum(abs(n[m][l] >> 88) * fa[l] ** 4 for m in range(300) for l in range(150))
        s4 = 300 * sum(fa[l] ** 4 for l in range(150))
        a4 = Fraction(n4 + s4, 2 ** 40)
        out.append({"Kt": math.ceil(Fraction(11, 12) * m4 + m2a2 / 8),
                    "Kh": math.ceil(Fraction(11, 48) * a4 + m2a2 / 2), "N4": n4})
    return out


def entry_values(nums):
    """Float values of the entries at `i = -2, …, 2050` (rows) and `j = -1, …, 2049` (columns)."""
    i = np.arange(-2, G + 3)
    j = np.arange(-1, G + 2)
    t = i * np.pi / 4096
    th = j * np.pi / 4096
    out = np.zeros((6, len(i), len(j)))
    for s in range(6):
        c = np.array([[float(Fraction(x, 2 ** 128)) for x in row] for row in nums[s]])
        x = np.outer(t, radial_frequency(s))
        r = np.sin(x) if RADIAL_SINE[s] else np.cos(x)
        y = np.outer(th, angular_frequency(s))
        a = np.sin(y) if ANGULAR_SINE[s] else np.cos(y)
        out[s] = (r @ c) @ a.T
    return out


def entry_error(bt, bh, a, c, kt, kh):
    """The scaled cell remainder of one entry, `compensationMinimumEntryError`."""
    return (32 * (4 * bt + 35) * 2 ** (47 - 2 * a) + 128 * (4 * bh + 35) * 2 ** (47 - 2 * c) +
            6235 * (kt * 2 ** (26 - 2 * a) + kh * 2 ** (26 - 2 * c)))


def budget_ok(bt, bh, a, c, tau, consts):
    """`compensationMinimumBudgetCheck`: `5000 ^ 2 ∑ w E ^ 2 ≤ R ^ 2` with `R > 0`."""
    weights = (1, 2, 2, 1, 2, 1)
    total = sum(weights[s] * entry_error(bt[s], bh[s], a, c, consts[s]["Kt"], consts[s]["Kh"]) ** 2
                for s in range(6))
    r = 2 ** 73 + 5000 * 2 ** 71 - 5000 * tau * 2 ** 49 - 5000 * 105 * 2 ** 45
    return r > 0 and 5000 ** 2 * total <= r * r


def design(nums, consts):
    v = entry_values(nums)
    ev = float(EV)
    even = np.arange(0, G + 1, 2)
    fdt = (v[:, even + 4, :] - 2 * v[:, even + 2, :] + v[:, even, :])[:, :, 1:G + 2]
    vc = v[:, even + 2, :]
    fdh = vc[:, :, 2:G + 3] - 2 * vc[:, :, 1:G + 2] + vc[:, :, 0:G + 1]
    lmin = np.zeros((G + 1, G + 1))
    for a in range(0, G + 1, 128):
        rows = slice(a + 2, min(a + 128, G + 1) + 2)
        e = v[:, rows, 1:G + 2]
        m = np.stack([np.stack([e[0], e[1], e[2]], -1), np.stack([e[1], e[3], e[4]], -1),
                      np.stack([e[2], e[4], e[5]], -1)], -2)
        lmin[a:min(a + 128, G + 1)] = np.linalg.eigvalsh(m)[..., 0]
    bt = np.zeros((NB, NB, 6), dtype=np.int64)
    bh = np.zeros_like(bt)
    tau = np.zeros((NB, NB), dtype=np.int64)
    for p in range(NB):
        r0, r1 = BS // 2 * p, BS // 2 * p + BS // 2 + 1
        for q in range(NB):
            c0, c1 = BS * q, BS * q + BS + (1 if q == NB - 1 else 0)
            for s in range(6):
                bt[p, q, s] = math.ceil(2 ** 24 * (np.abs(fdt[s, r0:r1, c0:c1]).max() + 4 * ev) *
                                        (1 + 1e-9)) + 1
                bh[p, q, s] = math.ceil(2 ** 24 * (np.abs(fdh[s, r0:r1, c0:c1]).max() + 4 * ev) *
                                        (1 + 1e-9)) + 1
            lm = lmin[BS * p:BS * p + BS + 1, BS * q:BS * q + BS + 1].min()
            tau[p, q] = 2 ** 22 + math.ceil(2 ** 24 * (-lm + 3 * ev + 1e-9)) + 1
    blocks = []
    for p in range(NB):
        for q in range(NB):
            nbt = [int(max(bt[p, q, s], bt[p, q + 1, s] if q < NB - 1 else 0)) for s in range(6)]
            nbh = [int(max(bh[p, q, s], bh[p, q + 1, s] if q < NB - 1 else 0)) for s in range(6)]
            best = None
            for a in range(6):
                for c in range(6):
                    if budget_ok(nbt, nbh, a, c, int(tau[p, q]), consts):
                        cost = (2 ** a + 1) * (2 ** c + 1)
                        if best is None or cost < best[0]:
                            best = (cost, a, c)
                        break
            if best is None:
                sys.exit(f"block ({p}, {q}) has no admissible cover")
            blocks.append({"a": best[1], "c": best[2], "tau": int(tau[p, q]),
                           "bt": [int(x) for x in bt[p, q]], "bh": [int(x) for x in bh[p, q]]})
    for p in range(NB):
        odd = int(any(blocks[NB * p + q]["a"] == 5 for q in range(NB)))
        for q in range(NB):
            blocks[NB * p + q]["odd"] = odd
    return blocks


def cover_json(blocks):
    fields = []
    for b in blocks:
        fields += [b["a"], b["c"], b["tau"]] + b["bt"] + b["bh"] + [b["odd"]]
    return json.dumps({"fields": [str(x) for x in fields]}) + "\n"


def half_costs(blocks):
    """Estimated kernel cost in seconds of each half band: node evaluations and vertex tests."""
    out = []
    for p in range(NB):
        row = blocks[NB * p:NB * p + NB]
        nodes = 11 + (8 if row[0]["odd"] else 0)
        vertices = sum((2 ** b["a"] + 1) * (2 ** b["c"] + 1) for b in row) / 2
        out += [0.25 * nodes + 0.00035 * vertices] * 2
    return out


def row_modules(blocks, budget_s=CHECK_BUDGET_S):
    """Consecutive ranges of half bands, each within the kernel budget of one module."""
    costs = half_costs(blocks)
    ranges, start, acc = [], 0, 0.0
    for h in range(2 * NB):
        if h > start and acc + costs[h] > budget_s:
            ranges.append((start, h - start))
            start, acc = h, 0.0
        acc += costs[h]
    ranges.append((start, 2 * NB - start))
    return ranges


# ----------------------------------------------------------------------------------------------
# Lean text helpers

def cond_tree_lines(var, items, indent):
    """A balanced `cond` tree selecting items[k] for var = k, the last item for larger values."""
    def wrap(lines):
        if len(lines) == 1:
            s = lines[0]
            k = len(s) - len(s.lstrip())
            return [" " * k + "(" + s.lstrip() + ")"] if " " in s.strip() else lines
        k = len(lines[0]) - len(lines[0].lstrip())
        out = [" " * k + "(" + lines[0].lstrip()] + lines[1:]
        out[-1] = out[-1] + ")"
        return out

    def rec(lo, hi, ind):
        if hi - lo == 1:
            return [" " * ind + items[lo]]
        mid = (lo + hi) // 2
        return ([" " * ind + f"cond (Nat.blt {var} {mid})"] + wrap(rec(lo, mid, ind + 2)) +
                wrap(rec(mid, hi, ind + 2)))
    return rec(0, len(items), indent)


def import_line(module, prefix="public import"):
    line = f"{prefix} {module}"
    return line if len(line) <= 100 else f"{prefix}\n  {module}"


def shard_width(entry, block):
    path = PROFILE / "Data/Compensation/Grid" / f"{entry}_{block}.json"
    snapshot = json.loads(path.read_text())
    largest = max(abs(int(x)) for x in snapshot["numerators"])
    return largest.bit_length() + 1


def vec(xs):
    return "![" + ", ".join(str(x) for x in xs) + "]"


# ----------------------------------------------------------------------------------------------
# Modules

def trig_module():
    return HEADER + """public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.TrigTable
public meta import CAS.Numerics.NatLiteral
meta import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData
meta import CAS.Numerics.PackedSlots
meta import CAS.Numerics.TrigTable

/-!
# The cosine table of the compensation lower bound

The lower bound of the compensation matrix evaluates its entries on the fine grid of spacing
`π / 4096`. Every radial and angular basis function takes its value at a node from one table:
`compensationMinimumCosTable` holds `trigPi 2048 28`, the integers within `1` of
`2 ^ 28 cos (k π / 4096)`, for `k < 8192` in biased `32`-bit slots, and the sine of `k π / 4096`
is the cosine at the index `k + 6144` (`compensationMinimumTrigWord`).

`compensationMinimumAngularRow slot l` packs the values of angular basis function `l` of an entry
at the `2051` angular nodes `θ = (κ - 1) π / 4096`, `κ ≤ 2050`, into biased `116`-bit slots, the
width of the packed values. The node `κ = 0` lies one step below `0` and `κ = 2050` one step above
`π / 2`, for the second differences at the ends. The table is computed during elaboration from its
definition; `Certificates.CompensationMinimumTrig0` and `1` check every entry against
`trigPi 2048 28`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Slot `k` of the table: the cosine of `trigPi 2048 28` at entry `k`, biased in `32` bits. -/
def compensationMinimumCosWord (k : ℕ) : ℕ := encodeSlot 32 (trigPi 2048 28 k).1

/-- The cosines of `trigPi 2048 28` at the entries `k < 8192` in biased `32`-bit slots. -/
def compensationMinimumCosTable : ℕ :=
  nat_literal% (packSlots 32 8192 compensationMinimumCosWord)

/-- The biased `32`-bit value of `cos (k π / 4096)` (`sine = 0`) or `sin (k π / 4096)`
(`sine = 1`): the sine is the cosine a quarter period earlier, at the index `k + 6144`. -/
def compensationMinimumTrigWord (sine k : ℕ) : ℕ :=
  slot 32 (Nat.mod (Nat.add k (Nat.mul 6144 sine)) 8192) compensationMinimumCosTable

/-- Whether the angular basis of an entry is a sine (`1`) or a cosine (`0`). -/
def compensationMinimumAngularSine : Fin 6 → ℕ := ![0, 1, 1, 0, 1, 0]

/-- The values of angular basis function `l` of an entry at the nodes `θ = (κ - 1) π / 4096`,
`κ ≤ 2050`, read from the table and biased in `116`-bit slots. The phase index
`f (κ + 8191)` is `f (κ - 1)` modulo `8192`. -/
def compensationMinimumAngularRow (slot : Fin 6) (l : ℕ) : ℕ :=
  packSlots 116 2051 fun κ ↦
    Nat.add
      (compensationMinimumTrigWord (compensationMinimumAngularSine slot)
        (Nat.mul (compensationAngularFrequencyNat slot l) (Nat.add κ 8191)))
      (Nat.sub (slotBias 116) (slotBias 32))

end NavierStokes.SpectralProfile
"""


def angular_module(t):
    name, desc = ANGULAR[t]
    nblocks = 150 // ROWS_PER_BLOCK
    s = HEADER + f"""public import {PROF}CompensationMinimumTrig
public meta import CAS.Numerics.NatLiteral
meta import {PROF}CompensationMinimumTrig

/-!
# Stored angular rows of the compensation lower bound: {name}

The `150` rows `compensationMinimumAngularRow {t} l` of the {desc},
stored in literals of `{ROWS_PER_BLOCK}` rows computed during elaboration;
`compensationMinimumAngularBlock{name} b` selects literal `b` by a balanced `cond` tree.
`Certificates.CompensationMinimumAngularRows{t}` checks every stored row against its definition.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

"""
    for b in range(nblocks):
        lo = ROWS_PER_BLOCK * b
        s += (f"/-- Angular rows `{lo}` to `{lo + ROWS_PER_BLOCK - 1}` of the {desc}. -/\n"
              f"def compensationMinimumAngularBlock{name}_{b} : ℕ :=\n"
              f"  nat_literal% (packSlots (116 * 2051) {ROWS_PER_BLOCK} fun r ↦\n"
              f"    compensationMinimumAngularRow {t} ({lo} + r))\n\n")
    s += f"/-- Stored literal `b` of the {desc}, selected by a balanced `cond` tree. -/\n"
    s += f"def compensationMinimumAngularBlock{name} (b : ℕ) : ℕ :=\n"
    s += "\n".join(cond_tree_lines(
        "b", [f"compensationMinimumAngularBlock{name}_{k}" for k in range(nblocks)], 2)) + "\n\n"
    s += "end NavierStokes.SpectralProfile\n"
    return s


COEFFICIENTS_DOC = (
    '/-!\n'
    '# Compensation coefficients on the grid of the lower bound\n'
    '\n'
    'The values of the compensation lower bound are evaluated from the coefficients rounded down to\n'
    'the grid `2 ^ (-40)`. Each published coefficient is the grid value `n / 2 ^ 128` of the\n'
    'numerator `n` of its grid shard (`Certificates.CompensationGrid*`), stored as the signed slot\n'
    "`n + 2 ^ (w - 1)` of the shard's width `w`. Shifting that slot right by `88` bits gives\n"
    '`⌊n / 2 ^ 88⌋ + 2 ^ (w - 89)`, so `compensationMinimumCoefficientRow w row` holds `⌊n / 2 ^ 88⌋`\n'
    'for every column of a shard row in biased `80`-bit slots, the width of the first packed\n'
    'combination.\n'
    '\n'
    'The rows of each shard are stored as one literal of `30` rows, computed during elaboration from\n'
    'the shard; `compensationMinimumCoefficientRowAt s m` reads radial row `m` of entry `s` through a\n'
    'balanced `cond` tree and one shift. `Certificates.CompensationMinimumCoefficientRows0` (A11,\n'
    'A12, A13) and `Certificates.CompensationMinimumCoefficientRows1` (A22, A23, A33) check every\n'
    'stored row against the shard row it comes from.\n'
    '-/\n'
    '\n'
    '@[expose] public section\n'
    '\n'
    'namespace NavierStokes.SpectralProfile\n'
    '\n'
    'open CAS.Numerics\n'
    '\n'
    '/-- The `150` numerators of a shard row of width `w`, divided by `2 ^ 88` and rounded down,\n'
    'in biased `80`-bit slots. -/\n'
    'def compensationMinimumCoefficientRow (w row : ℕ) : ℕ :=\n'
    '  packSlots 80 150 fun l ↦\n'
    '    Nat.add (Nat.shiftRight (CAS.Numerics.slot w l row) 88)\n'
    '      (Nat.sub (slotBias 80) (slotBias (Nat.sub w 88)))\n'
    '\n'
)


def coefficients_module(width):
    s = HEADER
    for e in ENTRIES:
        for b in range(COEFF_BLOCKS):
            s += import_line(f"{CERT}CompensationGrid{e}Block{b}") + "\n"
    s += "public import CAS.Numerics.PackedSlots\n"
    s += "public meta import CAS.Numerics.NatLiteral\n"
    for e in ENTRIES:
        for b in range(COEFF_BLOCKS):
            s += import_line(f"{CERT}CompensationGrid{e}Block{b}", "meta import") + "\n"
    s += "meta import CAS.Numerics.PackedSlots\n\n"
    s += COEFFICIENTS_DOC.rstrip("\n") + "\n"
    for e in ENTRIES:
        for b in range(COEFF_BLOCKS):
            s += f"""
/-- Radial rows `{30 * b}` to `{30 * b + 29}` of {e} on the coefficient grid. -/
def compensationMinimumCoefficientBlock{e}_{b} : ℕ :=
  nat_literal% (packSlots (80 * 150) 30 fun r ↦
    compensationMinimumCoefficientRow {width[(e, b)]} (gridLeaf{e}Block{b}.getNat r))
"""
        s += "\n"
    s += "\n"
    for e in ENTRIES:
        s += f"/-- Stored block `b` of {e}, selected by a balanced `cond` tree. -/\n"
        s += f"def compensationMinimumCoefficientBlock{e} (b : ℕ) : ℕ :=\n"
        s += "\n".join(cond_tree_lines(
            "b", [f"compensationMinimumCoefficientBlock{e}_{k}" for k in range(COEFF_BLOCKS)],
            2)) + "\n\n"
    s += "/-- Stored block `b` of entry `s` in source order. -/\n"
    s += "def compensationMinimumCoefficientBlock (s b : ℕ) : ℕ :=\n"
    s += "\n".join(cond_tree_lines(
        "s", [f"compensationMinimumCoefficientBlock{e} b" for e in ENTRIES], 2)) + "\n\n"
    s += """/-- Radial row `m` of entry `s` on the coefficient grid, from its stored block. -/
def compensationMinimumCoefficientRowAt (s m : ℕ) : ℕ :=
  CAS.Numerics.slot (80 * 150) (m % 30)
    (compensationMinimumCoefficientBlock s (m / 30))

end NavierStokes.SpectralProfile
"""
    return s


def coefficient_rows_module(entries, title, width):
    s = HEADER
    s += f"public import {PROF}CompensationMinimumCoefficients\n"
    s += "public import CAS.Numerics.Tactic\n"
    s += f"meta import {PROF}CompensationMinimumCoefficients\n"
    s += f"""
/-!
# Stored coefficient rows of the compensation lower bound: {title}

Every stored row equals the row computed from its grid shard, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics
"""
    for e in entries:
        for b in range(COEFF_BLOCKS):
            s += f"""
/-- For entry `{e}`, stored radial rows `{30 * b} ≤ m < {30 * b + 30}` agree with grid
shard `{e}_{b}`, whose signed slots have width `{width[(e, b)]}`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^88` and stored in a
biased `80`-bit slot, at coefficient scale `2^40`. The binder `r < 30` is relative to
radial row `{30 * b}`. -/
theorem compensationMinimumCoefficientBlock{e}_{b}_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlock{e}_{b} =
      compensationMinimumCoefficientRow {width[(e, b)]} (gridLeaf{e}Block{b}.getNat r.val) := by
  cega [fast, batch := 30]
"""
    s += "\nend NavierStokes.SpectralProfile\n"
    return s


BOUNDS_FIXED = r'''/-!
# Grid coefficients of the compensation lower bound

Every stored coefficient of the lower bound is an integer within `1` of `2 ^ 40` times the
published coefficient, of absolute value at most `2 ^ 40`
(`compensationMinimumCoefficient_approx`). The bound combines the checked stored blocks
(`Certificates.CompensationMinimumCoefficientRows0`, `1`), the replays of the grid shards, which
give each published coefficient as `n / 2 ^ 128`, and the rounding of `n / 2 ^ 88`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- A row of `compensationMinimumCoefficientRow` holds integers within `1` of `2 ^ 40` times
the grid values `n / 2 ^ 128` of the shard numerators, of absolute value at most `2 ^ 40`. -/
theorem compensationMinimumCoefficientRow_approx {w row l : ℕ} (hw : 89 ≤ w) (hw' : w ≤ 129)
    (hl : l < 150) :
    |(signedSlot 80 l (compensationMinimumCoefficientRow w row) : ℝ) -
        2 ^ 40 * ((signedSlot w l row : ℝ) / 2 ^ 128)| ≤ 1 ∧
      (signedSlot 80 l (compensationMinimumCoefficientRow w row)).natAbs ≤ 2 ^ 40 := by
  set u := CAS.Numerics.slot w l row with hu
  have hu_lt : u < 2 ^ w := slot_lt w l row
  set U := u / 2 ^ 88 with hU
  have hbw : slotBias (w - 88) = 2 ^ (w - 89) := by
    rw [show w - 88 = (w - 89) + 1 by omega, slotBias_succ]
  have hb80 : slotBias 80 = 2 ^ 79 := slotBias_succ 79
  have hbww : slotBias w = 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, slotBias_succ]; simp
  have hpow : (2 : ℕ) ^ (w - 89) ≤ 2 ^ 79 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUlt : U < 2 ^ (w - 88) := by
    rw [hU, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show w - 88 + 88 = w by omega]
    exact hu_lt
  have hg : ∀ k < 150, Nat.add (Nat.shiftRight (CAS.Numerics.slot w k row) 88)
      (Nat.sub (slotBias 80) (slotBias (Nat.sub w 88))) < 2 ^ 80 := by
    intro k _
    have hk := slot_lt w k row
    have : CAS.Numerics.slot w k row / 2 ^ 88 < 2 ^ 41 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))
    change CAS.Numerics.slot w k row >>> 88 + (slotBias 80 - slotBias (w - 88)) < _
    rw [Nat.shiftRight_eq_div_pow, hb80, hbw]
    have : (2 : ℕ) ^ 41 + 2 ^ 79 ≤ 2 ^ 80 := by norm_num
    omega
  have hslot : CAS.Numerics.slot 80 l (compensationMinimumCoefficientRow w row) =
      U + (2 ^ 79 - 2 ^ (w - 89)) := by
    unfold compensationMinimumCoefficientRow
    rw [slot_packed_eq hg]
    simp only [hl, ↓reduceIte]
    change u >>> 88 + (slotBias 80 - slotBias (w - 88)) = _
    rw [Nat.shiftRight_eq_div_pow, hb80, hbw]
  have hC : (signedSlot 80 l (compensationMinimumCoefficientRow w row) : ℤ) =
      (U : ℤ) - 2 ^ (w - 89) := by
    rw [signedSlot, hslot, hb80, Nat.cast_add, Nat.cast_sub hpow]
    push_cast
    ring
  have hn : (signedSlot w l row : ℤ) = (u : ℤ) - 2 ^ (w - 1) := by
    rw [signedSlot, hbww]; push_cast; ring
  have hUle : (U : ℝ) * 2 ^ 88 ≤ u := by exact_mod_cast Nat.div_mul_le_self u (2 ^ 88)
  have hUgt : (u : ℝ) < (U + 1) * 2 ^ 88 := by
    have h := Nat.lt_div_mul_add (a := u) (show 0 < 2 ^ 88 by positivity)
    have h' : u < (U + 1) * 2 ^ 88 := by rw [hU]; linarith
    exact_mod_cast h'
  have hpw : (2 : ℝ) ^ (w - 1) = 2 ^ 88 * 2 ^ (w - 89) := by
    rw [← pow_add, show 88 + (w - 89) = w - 1 by omega]
  constructor
  · rw [show ((signedSlot 80 l (compensationMinimumCoefficientRow w row) : ℤ) : ℝ) =
        (U : ℝ) - 2 ^ (w - 89) by exact_mod_cast hC,
      show ((signedSlot w l row : ℤ) : ℝ) = (u : ℝ) - 2 ^ (w - 1) by exact_mod_cast hn, hpw]
    rw [abs_le]
    have h88 : (0 : ℝ) < 2 ^ 88 := by positivity
    constructor
    · have : (u : ℝ) / 2 ^ 88 < U + 1 := by rw [div_lt_iff₀ h88]; linarith
      have e : (2 : ℝ) ^ 40 * (((u : ℝ) - 2 ^ 88 * 2 ^ (w - 89)) / 2 ^ 128) =
          (u : ℝ) / 2 ^ 88 - 2 ^ (w - 89) := by field_simp
      rw [e]; linarith
    · have : (U : ℝ) ≤ (u : ℝ) / 2 ^ 88 := by rw [le_div_iff₀ h88]; linarith
      have e : (2 : ℝ) ^ 40 * (((u : ℝ) - 2 ^ 88 * 2 ^ (w - 89)) / 2 ^ 128) =
          (u : ℝ) / 2 ^ 88 - 2 ^ (w - 89) := by field_simp
      rw [e]; linarith
  · rw [hC]
    have h1 : (2 : ℤ) ^ (w - 89) ≤ 2 ^ 40 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (U : ℤ) < 2 ^ (w - 88) := by exact_mod_cast hUlt
    have h3 : (2 : ℤ) ^ (w - 88) = 2 * 2 ^ (w - 89) := by
      rw [show w - 88 = (w - 89) + 1 by omega, pow_succ]; ring
    have h0 : (0 : ℤ) ≤ U := by positivity
    have : |(U : ℤ) - 2 ^ (w - 89)| ≤ 2 ^ 40 := by rw [abs_le]; constructor <;> linarith
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
'''


def coefficient_bounds_module(width):
    s = HEADER + """public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficientBounds
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumCoefficientRows0
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationMinimumCoefficientRows1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

"""
    s += BOUNDS_FIXED
    for si, e in enumerate(ENTRIES):
        for b in range(COEFF_BLOCKS):
            w, off = width[(e, b)], 30 * b
            s += f"""
/-- In compensation entry `{e}` (slot `{si}`), rows `{off} ≤ m < {off + 30}` and all
angular indices `l < 150` have stored `80`-bit signed numerators within `1` of `2^40` times
the published real coefficient. Their absolute values are at most `2^40`; `r < 30` is relative
to row `{off}`. -/
theorem compensationMinimumCoefficient_approx_{e}Block{b} (r : Fin 30) (l : Fin 150) :
    |(signedSlot 80 l.val (compensationMinimumCoefficientRowAt {si} ({off} + r.val)) : ℝ) -
        2 ^ 40 * publishedCompensation.coefficient {si} ⟨{off} + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 80 l.val (compensationMinimumCoefficientRowAt {si} ({off} + r.val))).natAbs ≤
        2 ^ 40 := by
  have hrow : compensationMinimumCoefficientRowAt {si} ({off} + r.val) =
      CAS.Numerics.slot (80 * 150) r.val compensationMinimumCoefficientBlock{e}_{b} := by
    unfold compensationMinimumCoefficientRowAt
    rw [show ({off} + r.val) % 30 = r.val by omega, show ({off} + r.val) / 30 = {b} by omega]
    rfl
  have hc : publishedCompensation.coefficient {si} ⟨{off} + r.val, by omega⟩ l =
      (signedSlot {w} l.val (gridLeaf{e}Block{b}.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient {si} ⟨{off} + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_{e}Block{b} r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationMinimumCoefficientBlock{e}_{b}_eq r, hc]
  exact compensationMinimumCoefficientRow_approx (by norm_num) (by norm_num) l.isLt
"""
        s += f"""
/-- For all `300` radial and `150` angular indices of compensation entry `{e}` (slot `{si}`),
the stored `80`-bit signed numerator differs from `2^40` times the published real coefficient
by at most `1` and has absolute value at most `2^40`. -/
theorem compensationMinimumCoefficient_approx_{e} (m : Fin 300) (l : Fin 150) :
    |(signedSlot 80 l.val (compensationMinimumCoefficientRowAt {si} m.val) : ℝ) -
        2 ^ 40 * publishedCompensation.coefficient {si} m l| ≤ 1 ∧
      (signedSlot 80 l.val (compensationMinimumCoefficientRowAt {si} m.val)).natAbs ≤
        2 ^ 40 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
"""
        for b in range(COEFF_BLOCKS):
            s += f"  · exact compensationMinimumCoefficient_approx_{e}Block{b} ⟨r, hr⟩ l\n"
    s += """
/-- **Grid coefficients.** Every stored coefficient of the lower bound is within `1` of `2 ^ 40`
times the published coefficient and has absolute value at most `2 ^ 40`. -/
theorem compensationMinimumCoefficient_approx (slot : Fin 6) (m : Fin 300) (l : Fin 150) :
    |(signedSlot 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val) : ℝ) -
        2 ^ 40 * publishedCompensation.coefficient slot m l| ≤ 1 ∧
      (signedSlot 80 l.val (compensationMinimumCoefficientRowAt slot.val m.val)).natAbs ≤
        2 ^ 40 := by
  fin_cases slot
"""
    for e in ENTRIES:
        s += f"  · exact compensationMinimumCoefficient_approx_{e} m l\n"
    s += "\nend NavierStokes.SpectralProfile\n"
    return s


def cover_module(consts):
    def tree(xs):
        return "\n".join(cond_tree_lines("s", [str(x) for x in xs], 2))
    kt = [c["Kt"] for c in consts]
    kh = [c["Kh"] for c in consts]
    n4 = [c["N4"] for c in consts]
    return HEADER + f"""public import CAS.Numerics.Binary64
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.VectorLookup
public meta import CAS.Numerics.PackedJson

/-!
# The block table of the compensation lower bound

The spectral square `[0, π / 2] ^ 2` is divided into `64 × 64` blocks of `32 × 32` cells of the
fine grid of spacing `π / 4096`. `compensationMinimumField p q f` is field `f` of block `(p, q)`,
read from `Data/Compensation/minimum-cover.json` (row `p` holds the `16` fields of each of the `64`
blocks of radial band `p` in `24`-bit slots):

* `0` and `1`: the exponents `a` and `c` of the vertex cover of the block, `2 ^ a` radial and
  `2 ^ c` angular cells;
* `2`: the vertex threshold `τ`, the test of `V + (τ - 2 ^ 22) 2 ^ (-24) I` at every vertex;
* `3` to `8` and `9` to `14`: the bounds `b` of the radial and the angular second differences of
  the six entries on the samples of the block, in units of `2 ^ 72` of the packed values;
* `15`: whether the band has a block with `32` radial cells, whose vertices include odd nodes.

The table is a proposal of the design script; the certificates check every claim it enters.
`compensationMinimumKt` and `compensationMinimumKh` are integer bounds of the moment terms of the
cell remainders, and `compensationMinimumAngularFourthMoment` the integer moments of the grid
coefficients that bound the angular fourth moment.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- The `64` rows of the block table, `1024` fields in biased `24`-bit slots each. -/
def compensationMinimumCoverRows : Binary64WordTree 64 :=
  packed_int_rows% 24 1024 (include_str "Data/Compensation/minimum-cover.json") "fields"

/-- Field `f` of block `(p, q)`. -/
def compensationMinimumField (p q f : ℕ) : ℕ :=
  Nat.sub (slot 24 (Nat.add (Nat.mul 16 q) f) (compensationMinimumCoverRows.getNat p))
    (slotBias 24)

/-- Integer bounds of `(11 / 12) M₄ + M₂₂ / 8` of the six entries (index `s`), with the radial
fourth moment `M₄` and the mixed moment `M₂₂` of the coefficients. -/
def compensationMinimumKt (s : ℕ) : ℕ :=
{tree(kt)}

/-- Integer bounds of `(11 / 48) A₄ + M₂₂ / 2` of the six entries, with the angular fourth
moment `A₄`. -/
def compensationMinimumKh (s : ℕ) : ℕ :=
{tree(kh)}

/-- The sums `∑ m, ∑ l, |c m l| k l ^ 4` of the grid coefficients `c` of the six entries, with the
angular frequencies `k`. -/
def compensationMinimumAngularFourthMoment (s : ℕ) : ℕ :=
{tree(n4)}

end NavierStokes.SpectralProfile
"""


def trig_cert_module(k):
    lo, n = 4096 * k, 4096
    return HEADER + f"""public import {PROF}CompensationMinimumTrig
public import CAS.Numerics.Tactic
meta import {PROF}CompensationMinimumTrig

/-!
# The cosine table of the compensation lower bound, entries {lo} to {lo + n - 1}

Every stored entry equals the cosine of `trigPi 2048 28`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Cosine-table entries `{lo} ≤ j < {lo + n}` decode from signed `32`-bit slots to
`(trigPi 2048 28 j).1`, the integer cosine approximation at scale `2^28` and phase `j π / 4096`.
The binder `k < {n}` is relative to table index `{lo}`. -/
theorem compensationMinimumCosTable_eq{k} : ∀ k : Fin {n},
    signedSlot 32 ({lo} + k.val) compensationMinimumCosTable =
      (trigPi 2048 28 ({lo} + k.val)).1 := by
  cega [fast, batch := 128]

end NavierStokes.SpectralProfile
"""


def angular_cert_module(t):
    name, desc = ANGULAR[t]
    return HEADER + f"""public import {PROF}CompensationMinimumCheck
public import CAS.Numerics.Tactic
meta import {PROF}CompensationMinimumCheck

/-!
# Stored angular rows of the compensation lower bound: {name}

Every stored row of the {desc} equals
`compensationMinimumAngularRow`, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `150` stored angular rows of the {desc}
agree with their packed definitions. Each has `2051` biased `116`-bit slots at scale `2^28`,
on the nodes `θ = (κ - 1) π / 4096`, `κ < 2051`. These include one node beyond either endpoint. -/
theorem compensationMinimumAngularRows_eq{t} : ∀ l : Fin 150,
    compensationMinimumAngularRowAt {t} l.val = compensationMinimumAngularRow {t} l.val := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
"""


def moment_cert_module():
    return HEADER + f"""public import {PROF}CompensationMinimumCheck
public import CAS.Numerics.Tactic
meta import {PROF}CompensationMinimumCheck

/-!
# The angular fourth moment of the grid coefficients

For each entry, `∑ m, ∑ l, |c m l| k l ^ 4` of the stored grid coefficients `c` equals
`compensationMinimumAngularFourthMoment`, checked with `cega [fast]` on the packed rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- For each of the six entries, the stored fourth moment equals
`∑ m < 300, ∑ l < 150, |c_ml| (2l + o)^4`, using the signed `80`-bit coefficient numerators
at scale `2^40` and offsets `o = 0, 2, 1, 0, 2, 0` in source order. -/
theorem compensationMinimumAngularFourthMoment_eq : ∀ s : Fin 6,
    compensationMinimumGridFourthMoment s = compensationMinimumAngularFourthMoment s.val := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
"""


def budget_cert_module():
    return HEADER + f"""public import {PROF}CompensationMinimumCheck
public import CAS.Numerics.Tactic
meta import {PROF}CompensationMinimumCheck

/-!
# The budget of every block of the compensation lower bound

Every block of the table passes `compensationMinimumBudgetCheck`: its exponents are at most `5`,
its band is marked when it needs odd radial nodes, and the vertex threshold, the value error and
the Frobenius norm of the cell remainders add up to at most `1 / 5000`. Checked with
`cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- All `64 × 64` blocks have cover exponents at most `5`, and a band is marked for odd
radial nodes whenever a block uses radial exponent `5`. The margin `R` from
`compensationMinimumMargin` is positive and bounds the six scaled cell errors by
`5000^2 * ∑ e, w_e E_e^2 ≤ R^2`, with weights `1, 2, 2, 1, 2, 1` and error units `2^-73`.
The flattened block index is `b = 64 p + q`, with `p, q < 64`. -/
theorem compensationMinimumBudgetCheck_all : ∀ b : Fin 4096,
    compensationMinimumBudgetCheck (b.val / 64) (b.val % 64) = true := by
  cega [fast, batch := 256]

end NavierStokes.SpectralProfile
"""


def rows_cert_module(k, start, count):
    first, last = start, start + count - 1
    return HEADER + f"""public import {PROF}CompensationMinimumCheck
public import CAS.Numerics.Tactic
meta import {PROF}CompensationMinimumCheck

/-!
# Checks of the compensation lower bound, half bands {first} to {last}

Every block of these half bands (half `h % 2` of radial band `h / 2`) passes its vertex tests
and the bounds of its second differences, checked with `cega [fast]`, one half band per kernel
declaration.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Half bands `{start} ≤ h < {start + count}` check half `h % 2` of radial band `h / 2`.
For `p = h / 2`, `s = h % 2`, the even nodes `32p + 16s + 2j`, `j ≤ 8`, satisfy the six
entries' radial-step-`2` and angular-step-`1` second-difference bounds and the selected vertex
tests of all `64` angular blocks. Marked bands also test odd nodes `32p + 16s + 2j + 1`, `j < 8`.
The local binder is relative to half band `{start}`. -/
theorem compensationMinimumRowCheck_range{k} : ∀ h : Fin {count},
    compensationMinimumRowCheck ({start} + h.val) = true := by
  cega [fast, batch := 1]

end NavierStokes.SpectralProfile
"""


def rows_module(ranges):
    s = HEADER
    for k in range(len(ranges)):
        s += import_line(f"{CERT}CompensationMinimumRows{k}") + "\n"
    s += f"""
/-!
# All half-band checks of the compensation lower bound

The certificates `Certificates.CompensationMinimumRows0` to `{len(ranges) - 1}` check consecutive ranges of
the `128` half bands; `compensationMinimumRowCheck_all` joins them.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

/-- Every half band passes its checks. -/
theorem compensationMinimumRowCheck_all {{h : ℕ}} (hh : h < 128) :
    compensationMinimumRowCheck h = true := by
"""
    for k, (start, count) in enumerate(ranges):
        cond = f"h < {start + count}"
        if k < len(ranges) - 1:
            s += f"  by_cases h{k} : {cond}\n"
            s += f"  · rw [show h = {start} + (h - {start}) by omega]\n"
            s += f"    exact compensationMinimumRowCheck_range{k} ⟨h - {start}, by omega⟩\n"
        else:
            s += f"  rw [show h = {start} + (h - {start}) by omega]\n"
            s += f"  exact compensationMinimumRowCheck_range{k} ⟨h - {start}, by omega⟩\n"
    s += "\nend NavierStokes.SpectralProfile\n"
    return s


def outputs():
    nums = [numerators(e) for e in ENTRIES]
    consts = moment_constants(nums)
    blocks = design(nums, consts)
    width = {(e, b): shard_width(e, b) for e in ENTRIES for b in range(COEFF_BLOCKS)}
    out = {
        "Data/Compensation/minimum-cover.json": cover_json(blocks),
        "CompensationMinimumTrig.lean": trig_module(),
        "CompensationMinimumCoefficients.lean": coefficients_module(width),
        "CompensationMinimumCoefficientBounds.lean": coefficient_bounds_module(width),
        "CompensationMinimumCover.lean": cover_module(consts),
        "Certificates/CompensationMinimumCoefficientRows0.lean":
            coefficient_rows_module(ENTRIES[:3], "A11, A12, A13", width),
        "Certificates/CompensationMinimumCoefficientRows1.lean":
            coefficient_rows_module(ENTRIES[3:], "A22, A23, A33", width),
        "Certificates/CompensationMinimumMoment.lean": moment_cert_module(),
        "Certificates/CompensationMinimumBudget.lean": budget_cert_module(),
    }
    for t, (name, _) in enumerate(ANGULAR):
        out[f"CompensationMinimumAngular{name}.lean"] = angular_module(t)
        out[f"Certificates/CompensationMinimumAngularRows{t}.lean"] = angular_cert_module(t)
    for k in range(2):
        out[f"Certificates/CompensationMinimumTrig{k}.lean"] = trig_cert_module(k)
    ranges = row_modules(blocks)
    for k, (start, count) in enumerate(ranges):
        out[f"Certificates/CompensationMinimumRows{k}.lean"] = rows_cert_module(k, start, count)
    out["CompensationMinimumRows.lean"] = rows_module(ranges)
    return out, blocks


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="write the table and the modules")
    parser.add_argument("--summary", action="store_true", help="print the cover statistics")
    args = parser.parse_args()
    files, blocks = outputs()
    if args.summary:
        vertices = sum((2 ** b["a"] + 1) * (2 ** b["c"] + 1) for b in blocks)
        odd = sum(blocks[NB * p]["odd"] for p in range(NB))
        print(f"vertices {vertices}, bands with odd nodes {odd}, row modules "
              f"{row_modules(blocks)}")
    differ = []
    for name, text in files.items():
        path = PROFILE / name
        if args.write:
            path.write_text(text)
        elif not path.is_file() or path.read_text() != text:
            differ.append(name)
    if differ:
        print("differs: " + ", ".join(differ))
        sys.exit(1)
    print("written" if args.write else "all files reproduce byte for byte")


if __name__ == "__main__":
    main()
