#!/usr/bin/env python3
"""Generate the Lean modules of the compensation vertex cover.

The certificate of `publishedCompensation_quadForm_le` (Hou, Wang and Yang, (4.46)) evaluates
the six compensation entries at the `513 x 1025` vertices `(i / 512, (pi / 2) (j / 1024))`.
This script writes the mechanical parts of that certificate:

  Profile/CompensationVertexTables.lean               angular row blocks and their dispatch
  Profile/CompensationVertexCoefficients.lean         coefficient blocks from the grid shards
  Profile/CompensationVertexCoefficientBounds.lean    the block-by-block coefficient bounds
  Profile/Certificates/CompensationVertexCoefficientRows{0,1}.lean   checks of the blocks
  Profile/Certificates/CompensationVertexNodes{0..12}.lean           vertex checks, 40 nodes each

The slot width of each grid shard is read from its snapshot in Data/Compensation/Grid, as in
the `binary_grid_shard` command. The tables themselves are computed during elaboration from
their Lean definitions (`nat_literal%`), so no data file is written. Generation establishes no
mathematical claim; the `cega [fast]` checks in the generated modules do.

Usage, from the repository root:
  python3 -B NavierStokes/Nonuniqueness/Computation/Compensation/generate-compensation-vertex-modules.py
      regenerates every module in memory and compares it byte for byte with the tracked file
      (the default, --check); it exits with status 1 on a difference.
  ... --write   writes the modules.
"""

import argparse
import json
import sys
from pathlib import Path

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "lakefile.lean").is_file())
PROFILE = ROOT / "NavierStokes/Nonuniqueness/Profile"
ENTRIES = ("A11", "A12", "A13", "A22", "A23", "A33")
BLOCKS = 10
NODES = 513
NODES_PER_MODULE = 40
ANGULAR = (("EvenCos", "even cosines `cos (2 l θ)`", "even cosines"),
           ("EvenSin", "even sines `sin ((2 l + 2) θ)`", "even sines"),
           ("OddSin", "odd sines `sin ((2 l + 1) θ)`", "odd sines"))
HEADER = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

"""
CERT_PREFIX = "NavierStokes.Nonuniqueness.Profile.Certificates."

TABLES_PREFIX = (
    '/-\n'
    'Copyright (c) 2026 LeanPDE Team. All rights reserved.\n'
    'Released under Apache 2.0 license as described in the file LICENSE.\n'
    'Authors: LeanPDE Team\n'
    '-/\n'
    '\n'
    'module\n'
    '\n'
    'public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData\n'
    'public import CAS.Numerics.PackedSlots\n'
    'public import CAS.Numerics.TrigTable\n'
    'public meta import CAS.Numerics.NatLiteral\n'
    'meta import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData\n'
    'meta import CAS.Numerics.PackedSlots\n'
    'meta import CAS.Numerics.TrigTable\n'
    '\n'
    '/-!\n'
    '# Trigonometric tables of the compensation vertex cover\n'
    '\n'
    'The vertex cover of the compensation matrix has the radial nodes `ρ = i / 512` and the angular\n'
    'nodes `θ = (π / 2) (j / 1024)`, `i ≤ 512`, `j ≤ 1024`. Every radial and angular basis function\n'
    'of the six entries takes its value at a node from one table: the radial phase `f (π / 2) ρ` is\n'
    '`2 f i π / 2048` and the angular phase `f θ` is `f j π / 2048`, so both are entries of\n'
    '`trigPi 1024 24`, whose entry `k` approximates `2 ^ 24 cos (k π / 2048)` and\n'
    '`2 ^ 24 sin (k π / 2048)` to within `1`.\n'
    '\n'
    '`compensationVertexTrigTable` holds the `4096` entries in biased `32`-bit slots, the cosine of\n'
    'entry `k` in slot `2 k` and its sine in slot `2 k + 1`. `compensationVertexAngularRow slot l`\n'
    'packs the values of angular basis function `l` of an entry at the `1025` angular nodes into\n'
    'biased `98`-bit slots, the width of the packed vertex values. The three angular bases (even\n'
    'cosines, even sines and odd sines) are stored in blocks of `15` rows, one literal each;\n'
    '`compensationVertexAngularRowAt τ l` selects the block by a balanced `cond` tree and the row by\n'
    'one shift of its literal. Both tables are computed during elaboration from these definitions; the\n'
    'certificates `Certificates.CompensationVertexTrig` and\n'
    '`Certificates.CompensationVertexAngularRows0` to `2` check every stored entry against them.\n'
    '-/\n'
    '\n'
    '@[expose] public section\n'
    '\n'
    'namespace NavierStokes.SpectralProfile\n'
    '\n'
    'open CAS.Numerics\n'
    '\n'
    '/-- Slot `i` of the stored table: the cosine (`i` even) or sine (`i` odd) of `trigPi 1024 24`\n'
    'at entry `i / 2`, biased in `32` bits. -/\n'
    'def compensationVertexTrigWord (i : ℕ) : ℕ :=\n'
    '  encodeSlot 32 (if i % 2 = 0 then (trigPi 1024 24 (i / 2)).1 else (trigPi 1024 24 (i / 2)).2)\n'
    '\n'
    '/-- The `4096` entries of `trigPi 1024 24` in `8192` biased `32`-bit slots. -/\n'
    'def compensationVertexTrigTable : ℕ :=\n'
    '  nat_literal% (packSlots 32 8192 compensationVertexTrigWord)\n'
    '\n'
    '/-- Whether the angular basis of an entry is a sine (`1`) or a cosine (`0`). -/\n'
    'def compensationVertexAngularSine : Fin 6 → ℕ := ![0, 1, 1, 0, 1, 0]\n'
    '\n'
    '/-- The values of angular basis function `l` of an entry at the nodes `θ = j π / 2048`,\n'
    '`j ≤ 1024`, read from the stored table and biased in `98`-bit slots. -/\n'
    'def compensationVertexAngularRow (slot : Fin 6) (l : ℕ) : ℕ :=\n'
    '  packSlots 98 1025 fun j ↦\n'
    '    Nat.add\n'
    '      (CAS.Numerics.slot 32\n'
    '        (2 * (compensationAngularFrequencyNat slot l * j % 4096) +\n'
    '          compensationVertexAngularSine slot) compensationVertexTrigTable)\n'
    '      (Nat.sub (slotBias 98) (slotBias 32))\n'
    '\n'
    '/-- The angular basis of each entry: even cosines (`A11, A22, A33`), even sines\n'
    '(`A12, A23`) and odd sines (`A13`). -/\n'
    'def compensationVertexAngularType : Fin 6 → ℕ := ![0, 1, 2, 0, 1, 0]\n'
    '\n'
)

COEFFICIENTS_DOC = (
    '/-!\n'
    '# Compensation coefficients on the grid of the vertex cover\n'
    '\n'
    'The vertex values of the compensation matrix are evaluated from the coefficients rounded down\n'
    'to the grid `2 ^ (-32)`. Each published coefficient is the grid value `n / 2 ^ 128` of the\n'
    'numerator `n` of its grid shard (`Certificates.CompensationGrid*`), stored as the signed slot\n'
    "`n + 2 ^ (w - 1)` of the shard's width `w`. Shifting that slot right by `96` bits gives\n"
    '`⌊n / 2 ^ 96⌋ + 2 ^ (w - 97)`, so `compensationVertexCoefficientRow w row` holds\n'
    '`⌊n / 2 ^ 96⌋` for every column of a shard row in biased `66`-bit slots.\n'
    '\n'
    'The rows of each shard are stored as one literal of `30` rows, computed during elaboration from\n'
    'the shard. `compensationVertexCoefficientRowAt s m` reads radial row `m` of entry `s`: a\n'
    'balanced `cond` tree on natural numbers selects the block and one shift of its literal the row,\n'
    'so a kernel lookup takes a few steps. The certificates\n'
    '`Certificates.CompensationVertexCoefficientRows0` (A11, A12, A13) and\n'
    '`Certificates.CompensationVertexCoefficientRows1` (A22, A23, A33) check every stored row\n'
    'against the shard row it comes from.\n'
    '-/\n'
    '\n'
    '@[expose] public section\n'
    '\n'
    'namespace NavierStokes.SpectralProfile\n'
    '\n'
    'open CAS.Numerics\n'
    '\n'
    '/-- The `150` numerators of a shard row of width `w`, divided by `2 ^ 96` and rounded down,\n'
    'in biased `66`-bit slots. -/\n'
    'def compensationVertexCoefficientRow (w row : ℕ) : ℕ :=\n'
    '  packSlots 66 150 fun l ↦\n'
    '    Nat.add (Nat.shiftRight (CAS.Numerics.slot w l row) 96)\n'
    '      (Nat.sub (slotBias 66) (slotBias (Nat.sub w 96)))\n'
    '\n'
)

BOUNDS_FIXED = (
    '/-!\n'
    '# Grid coefficients of the compensation vertex cover\n'
    '\n'
    'Every stored coefficient of the vertex cover is an integer within `1` of `2 ^ 32` times the\n'
    'published coefficient, of absolute value at most `2 ^ 32`\n'
    '(`compensationVertexCoefficient_approx`). The bound combines the checked stored blocks\n'
    '(`Certificates.CompensationVertexCoefficientRows0`, `1`), the replays of the grid shards, which\n'
    'give each published coefficient as `n / 2 ^ 128`, and the rounding of `n / 2 ^ 96`.\n'
    '-/\n'
    '\n'
    '@[expose] public section\n'
    '\n'
    'namespace NavierStokes.SpectralProfile\n'
    '\n'
    'open CAS.Numerics\n'
    '\n'
    '/-- A row of `compensationVertexCoefficientRow` holds integers within `1` of `2 ^ 32` times\n'
    'the grid values `n / 2 ^ 128` of the shard numerators, of absolute value at most `2 ^ 32`. -/\n'
    "theorem compensationVertexCoefficientRow_approx {w row l : ℕ} (hw : 97 ≤ w) (hw' : w ≤ 129)\n"
    '    (hl : l < 150) :\n'
    '    |(signedSlot 66 l (compensationVertexCoefficientRow w row) : ℝ) -\n'
    '        2 ^ 32 * ((signedSlot w l row : ℝ) / 2 ^ 128)| ≤ 1 ∧\n'
    '      (signedSlot 66 l (compensationVertexCoefficientRow w row)).natAbs ≤ 2 ^ 32 := by\n'
    '  set u := CAS.Numerics.slot w l row with hu\n'
    '  have hu_lt : u < 2 ^ w := slot_lt w l row\n'
    '  set U := u / 2 ^ 96 with hU\n'
    '  have hbw : slotBias (w - 96) = 2 ^ (w - 97) := by\n'
    '    rw [show w - 96 = (w - 97) + 1 by omega, slotBias_succ]\n'
    '  have hb66 : slotBias 66 = 2 ^ 65 := slotBias_succ 65\n'
    '  have hbww : slotBias w = 2 ^ (w - 1) := by\n'
    '    rw [show w = (w - 1) + 1 by omega, slotBias_succ]; simp\n'
    '  have hpow : (2 : ℕ) ^ (w - 97) ≤ 2 ^ 65 := Nat.pow_le_pow_right (by norm_num) (by omega)\n'
    '  have hUlt : U < 2 ^ (w - 96) := by\n'
    '    rw [hU, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show w - 96 + 96 = w by omega]\n'
    '    exact hu_lt\n'
    '  have hU33 : U < 2 ^ 33 := lt_of_lt_of_le hUlt (Nat.pow_le_pow_right (by norm_num) (by omega))\n'
    '  have hg : ∀ k < 150, Nat.add (Nat.shiftRight (CAS.Numerics.slot w k row) 96)\n'
    '      (Nat.sub (slotBias 66) (slotBias (Nat.sub w 96))) < 2 ^ 66 := by\n'
    '    intro k _\n'
    '    have hk := slot_lt w k row\n'
    '    have : CAS.Numerics.slot w k row / 2 ^ 96 < 2 ^ 33 := by\n'
    '      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]\n'
    '      exact lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) (by omega))\n'
    '    change CAS.Numerics.slot w k row >>> 96 + (slotBias 66 - slotBias (w - 96)) < _\n'
    '    rw [Nat.shiftRight_eq_div_pow, hb66, hbw]\n'
    '    have : (2 : ℕ) ^ 33 + 2 ^ 65 ≤ 2 ^ 66 := by norm_num\n'
    '    omega\n'
    '  have hslot : CAS.Numerics.slot 66 l (compensationVertexCoefficientRow w row) =\n'
    '      U + (2 ^ 65 - 2 ^ (w - 97)) := by\n'
    '    unfold compensationVertexCoefficientRow\n'
    '    rw [slot_packed_eq hg]\n'
    '    simp only [hl, ↓reduceIte]\n'
    '    change u >>> 96 + (slotBias 66 - slotBias (w - 96)) = _\n'
    '    rw [Nat.shiftRight_eq_div_pow, hb66, hbw]\n'
    '  have hC : (signedSlot 66 l (compensationVertexCoefficientRow w row) : ℤ) =\n'
    '      (U : ℤ) - 2 ^ (w - 97) := by\n'
    '    rw [signedSlot, hslot, hb66, Nat.cast_add, Nat.cast_sub hpow]\n'
    '    push_cast\n'
    '    ring\n'
    '  have hn : (signedSlot w l row : ℤ) = (u : ℤ) - 2 ^ (w - 1) := by\n'
    '    rw [signedSlot, hbww]; push_cast; ring\n'
    '  have hUle : (U : ℝ) * 2 ^ 96 ≤ u := by exact_mod_cast Nat.div_mul_le_self u (2 ^ 96)\n'
    '  have hUgt : (u : ℝ) < (U + 1) * 2 ^ 96 := by\n'
    '    have h := Nat.lt_div_mul_add (a := u) (show 0 < 2 ^ 96 by positivity)\n'
    "    have h' : u < (U + 1) * 2 ^ 96 := by rw [hU]; linarith\n"
    "    exact_mod_cast h'\n"
    '  have hpw : (2 : ℝ) ^ (w - 1) = 2 ^ 96 * 2 ^ (w - 97) := by\n'
    '    rw [← pow_add, show 96 + (w - 97) = w - 1 by omega]\n'
    '  constructor\n'
    '  · rw [show ((signedSlot 66 l (compensationVertexCoefficientRow w row) : ℤ) : ℝ) =\n'
    '        (U : ℝ) - 2 ^ (w - 97) by exact_mod_cast hC,\n'
    '      show ((signedSlot w l row : ℤ) : ℝ) = (u : ℝ) - 2 ^ (w - 1) by exact_mod_cast hn, hpw]\n'
    '    rw [abs_le]\n'
    '    have h96 : (0 : ℝ) < 2 ^ 96 := by positivity\n'
    '    constructor\n'
    '    · have : (u : ℝ) / 2 ^ 96 < U + 1 := by rw [div_lt_iff₀ h96]; linarith\n'
    '      have e : (2 : ℝ) ^ 32 * (((u : ℝ) - 2 ^ 96 * 2 ^ (w - 97)) / 2 ^ 128) =\n'
    '          (u : ℝ) / 2 ^ 96 - 2 ^ (w - 97) := by field_simp\n'
    '      rw [e]; linarith\n'
    '    · have : (U : ℝ) ≤ (u : ℝ) / 2 ^ 96 := by rw [le_div_iff₀ h96]; linarith\n'
    '      have e : (2 : ℝ) ^ 32 * (((u : ℝ) - 2 ^ 96 * 2 ^ (w - 97)) / 2 ^ 128) =\n'
    '          (u : ℝ) / 2 ^ 96 - 2 ^ (w - 97) := by field_simp\n'
    '      rw [e]; linarith\n'
    '  · rw [hC]\n'
    '    have h1 : (2 : ℤ) ^ (w - 97) ≤ 2 ^ 32 := pow_le_pow_right₀ (by norm_num) (by omega)\n'
    '    have h2 : (U : ℤ) < 2 ^ (w - 96) := by exact_mod_cast hUlt\n'
    '    have h3 : (2 : ℤ) ^ (w - 96) = 2 * 2 ^ (w - 97) := by\n'
    '      rw [show w - 96 = (w - 97) + 1 by omega, pow_succ]; ring\n'
    '    have h0 : (0 : ℤ) ≤ U := by positivity\n'
    '    have : |(U : ℤ) - 2 ^ (w - 97)| ≤ 2 ^ 32 := by rw [abs_le]; constructor <;> linarith\n'
    '    rw [Int.abs_eq_natAbs] at this\n'
    '    exact_mod_cast this\n'
    '\n'
    '\n'
    '/-- The real value of a shard numerator on the `128`-bit grid. -/\n'
    'theorem compensationVertex_toRat_eq (n : ℤ) :\n'
    '    ((FloatLib.Numerics.Interval.BinaryGrid.toRat 128 n : ℚ) : ℝ) = (n : ℝ) / 2 ^ 128 := by\n'
    '  rw [FloatLib.Numerics.Interval.BinaryGrid.cast_toRat, FloatLib.Numerics.Interval.BinaryGrid.value,\n'
    '    FloatLib.Numerics.Interval.BinaryGrid.scale_eq_pow]\n'
    '  push_cast\n'
    '  norm_num\n'
)


def shard_width(entry, block):
    """The smallest biased slot width of a shard snapshot, as `BinaryGridSnapshot.slotWidth`."""
    path = PROFILE / "Data/Compensation/Grid" / f"{entry}_{block}.json"
    snapshot = json.loads(path.read_text())
    largest = max(abs(int(x)) for x in snapshot["numerators"])
    return largest.bit_length() + 1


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


def vector_lines(names, per_line=2):
    rows = [", ".join(names[k:k + per_line]) for k in range(0, len(names), per_line)]
    return "![" + ",\n    ".join(rows) + "]"


def import_line(module, prefix="public import"):
    line = f"{prefix} {module}"
    return line if len(line) <= 100 else f"{prefix}\n  {module}"


def tables_module():
    s = TABLES_PREFIX
    for t, (name, desc, _) in enumerate(ANGULAR):
        for b in range(BLOCKS):
            s += (f"/-- Angular rows `{15 * b}` to `{15 * b + 14}` of the {desc}. -/\n"
                  f"def compensationVertexAngularBlock{name}_{b} : ℕ :=\n"
                  f"  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ "
                  f"compensationVertexAngularRow {t} ({15 * b} + r))\n\n")
    for name, _, short in ANGULAR:
        s += f"/-- Stored block `b` of the {short}, selected by a balanced `cond` tree. -/\n"
        s += f"def compensationVertexAngularBlock{name} (b : ℕ) : ℕ :=\n"
        s += "\n".join(cond_tree_lines(
            "b", [f"compensationVertexAngularBlock{name}_{k}" for k in range(BLOCKS)], 2)) + "\n\n"
    s += "/-- Stored block `b` of basis `τ` (even cosines, even sines, odd sines). -/\n"
    s += "def compensationVertexAngularBlock (τ b : ℕ) : ℕ :=\n"
    s += "\n".join(cond_tree_lines(
        "τ", [f"compensationVertexAngularBlock{name} b" for name, _, _ in ANGULAR], 2)) + "\n\n"
    s += """/-- Stored angular row `l` of basis `τ`, from its block of `15` rows. -/
def compensationVertexAngularRowAt (τ l : ℕ) : ℕ :=
  CAS.Numerics.slot (98 * 1025) (l % 15)
    (compensationVertexAngularBlock τ (l / 15))

end NavierStokes.SpectralProfile
"""
    return s


def coefficients_module(width):
    s = HEADER
    for e in ENTRIES:
        for b in range(BLOCKS):
            s += import_line(f"{CERT_PREFIX}CompensationGrid{e}Block{b}") + "\n"
    s += "public import CAS.Numerics.PackedSlots\n"
    s += "public meta import CAS.Numerics.NatLiteral\n"
    for e in ENTRIES:
        for b in range(BLOCKS):
            s += import_line(f"{CERT_PREFIX}CompensationGrid{e}Block{b}", "meta import") + "\n"
    s += "meta import CAS.Numerics.PackedSlots\n\n"
    s += COEFFICIENTS_DOC.rstrip("\n") + "\n"
    for e in ENTRIES:
        for b in range(BLOCKS):
            s += f"""
/-- Radial rows `{30 * b}` to `{30 * b + 29}` of {e} on the coefficient grid. -/
def compensationVertexCoefficientBlock{e}_{b} : ℕ :=
  nat_literal% (packSlots (66 * 150) 30 fun r ↦
    compensationVertexCoefficientRow {width[(e, b)]} (gridLeaf{e}Block{b}.getNat r))
"""
        s += "\n"
    s += "\n"
    for e in ENTRIES:
        s += f"/-- Stored block `b` of {e}, selected by a balanced `cond` tree. -/\n"
        s += f"def compensationVertexCoefficientBlock{e} (b : ℕ) : ℕ :=\n"
        s += "\n".join(cond_tree_lines(
            "b", [f"compensationVertexCoefficientBlock{e}_{k}" for k in range(BLOCKS)], 2)) + "\n\n"
    s += "/-- Stored block `b` of entry `s` in source order. -/\n"
    s += "def compensationVertexCoefficientBlock (s b : ℕ) : ℕ :=\n"
    s += "\n".join(cond_tree_lines(
        "s", [f"compensationVertexCoefficientBlock{e} b" for e in ENTRIES], 2)) + "\n\n"
    s += """/-- Radial row `m` of entry `s` on the coefficient grid, from its stored block. -/
def compensationVertexCoefficientRowAt (s m : ℕ) : ℕ :=
  CAS.Numerics.slot (66 * 150) (m % 30)
    (compensationVertexCoefficientBlock s (m / 30))

end NavierStokes.SpectralProfile
"""
    return s


def coefficient_rows_module(entries, title, width):
    s = HEADER
    s += "public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficients\n"
    s += "public import CAS.Numerics.Tactic\n"
    s += "meta import NavierStokes.Nonuniqueness.Profile.CompensationVertexCoefficients\n"
    s += f"""
/-!
# Stored coefficient rows of the compensation vertex cover: {title}

Every stored row equals the row computed from its grid shard, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics
"""
    for e in entries:
        for b in range(BLOCKS):
            s += f"""
/-- For entry `{e}`, stored radial rows `{30 * b} ≤ m < {30 * b + 30}` agree with grid
shard `{e}_{b}`, whose signed slots have width `{width[(e, b)]}`. Each of the `150` coefficients
is rounded down after division of its `2^128`-grid numerator by `2^96` and stored in a
biased `66`-bit slot, at coefficient scale `2^32`. The binder `r < 30` is relative to
radial row `{30 * b}`. -/
theorem compensationVertexCoefficientBlock{e}_{b}_eq : ∀ r : Fin 30,
    CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlock{e}_{b} =
      compensationVertexCoefficientRow {width[(e, b)]} (gridLeaf{e}Block{b}.getNat r.val) := by
  cega [fast, batch := 30]
"""
    s += "\nend NavierStokes.SpectralProfile\n"
    return s


def node_ranges():
    return [(start, min(NODES_PER_MODULE, NODES - start))
            for start in range(0, NODES, NODES_PER_MODULE)]


def nodes_module(k, start, count):
    return HEADER + f"""public import NavierStokes.Nonuniqueness.Profile.CompensationVertexCheck
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.Profile.CompensationVertexCheck

/-!
# Vertex checks of the compensation matrix, radial nodes {start} to {start + count - 1}

At every vertex of these radial nodes the matrix `(287 / 64) 2 ^ 80 I - V` of the packed vertex
values is positive definite, checked with `cega [fast]`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- At radial nodes `{start} ≤ i < {start + count}`, `ρ = i / 512`, all `1056` tested
`98`-bit slots pass Sylvester's test of `(287 / 64) * 2^80 I - V` for the six packed entries.
These include every angular vertex `θ = j π / 2048`, `j ≤ 1024`; the `1056` tested slots
come from `33` chunks of `32`. The binder `i : Fin {count}` is relative to node `{start}`. -/
theorem compensationVertexNodeCheck_range{k} : ∀ i : Fin {count},
    compensationVertexNodeCheck ({start} + i.val) = true := by
  cega [fast, batch := 2]

end NavierStokes.SpectralProfile
"""


def coefficient_bounds_module(width):
    s = HEADER + """public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexCoefficientRows0
public import
  NavierStokes.Nonuniqueness.Profile.Certificates.CompensationVertexCoefficientRows1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

"""
    s += BOUNDS_FIXED
    for si, e in enumerate(ENTRIES):
        for b in range(BLOCKS):
            w, off = width[(e, b)], 30 * b
            s += f"""
/-- In compensation entry `{e}` (slot `{si}`), rows `{off} ≤ m < {off + 30}` and all
angular indices `l < 150` have stored `66`-bit signed numerators within `1` of `2^32` times
the published real coefficient. Their absolute values are at most `2^32`; `r < 30` is relative
to row `{off}`. -/
theorem compensationVertexCoefficient_approx_{e}Block{b} (r : Fin 30) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt {si} ({off} + r.val)) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient {si} ⟨{off} + r.val, by omega⟩ l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt {si} ({off} + r.val))).natAbs ≤
        2 ^ 32 := by
  have hrow : compensationVertexCoefficientRowAt {si} ({off} + r.val) =
      CAS.Numerics.slot (66 * 150) r.val compensationVertexCoefficientBlock{e}_{b} := by
    unfold compensationVertexCoefficientRowAt
    rw [show ({off} + r.val) % 30 = r.val by omega, show ({off} + r.val) / 30 = {b} by omega]
    rfl
  have hc : publishedCompensation.coefficient {si} ⟨{off} + r.val, by omega⟩ l =
      (signedSlot {w} l.val (gridLeaf{e}Block{b}.getNat r.val) : ℝ) / 2 ^ 128 := by
    change ((publishedCompensationCoefficient {si} ⟨{off} + r.val, by omega⟩ l : ℚ) : ℝ) = _
    rw [publishedCompensation_grid_coefficient_{e}Block{b} r l, compensationVertex_toRat_eq,
      Binary64WordTree.getNat_eq_get]
    rfl
  rw [hrow, compensationVertexCoefficientBlock{e}_{b}_eq r, hc]
  exact compensationVertexCoefficientRow_approx (by norm_num) (by norm_num) l.isLt
"""
        s += f"""
/-- For all `300` radial and `150` angular indices of compensation entry `{e}` (slot `{si}`),
the stored `66`-bit signed numerator differs from `2^32` times the published real coefficient
by at most `1` and has absolute value at most `2^32`. -/
theorem compensationVertexCoefficient_approx_{e} (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt {si} m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient {si} m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt {si} m.val)).natAbs ≤ 2 ^ 32 := by
  obtain ⟨m, hm⟩ := m
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 30 ∧ m = 30 * b + r :=
    ⟨m / 30, m % 30, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 30).symm⟩
  have hb : b < 10 := by omega
  interval_cases b
"""
        for b in range(BLOCKS):
            s += f"  · exact compensationVertexCoefficient_approx_{e}Block{b} ⟨r, hr⟩ l\n"
    s += """
/-- **Grid coefficients.** Every stored coefficient of the vertex cover is within `1` of
`2 ^ 32` times the published coefficient and has absolute value at most `2 ^ 32`. -/
theorem compensationVertexCoefficient_approx (slot : Fin 6) (m : Fin 300) (l : Fin 150) :
    |(signedSlot 66 l.val (compensationVertexCoefficientRowAt slot.val m.val) : ℝ) -
        2 ^ 32 * publishedCompensation.coefficient slot m l| ≤ 1 ∧
      (signedSlot 66 l.val (compensationVertexCoefficientRowAt slot.val m.val)).natAbs ≤
        2 ^ 32 := by
  fin_cases slot
"""
    for e in ENTRIES:
        s += f"  · exact compensationVertexCoefficient_approx_{e} m l\n"
    s += "\nend NavierStokes.SpectralProfile\n"
    return s


def modules():
    width = {(e, b): shard_width(e, b) for e in ENTRIES for b in range(BLOCKS)}
    out = {
        "CompensationVertexTables.lean": tables_module(),
        "CompensationVertexCoefficients.lean": coefficients_module(width),
        "CompensationVertexCoefficientBounds.lean": coefficient_bounds_module(width),
        "Certificates/CompensationVertexCoefficientRows0.lean":
            coefficient_rows_module(ENTRIES[:3], "A11, A12, A13", width),
        "Certificates/CompensationVertexCoefficientRows1.lean":
            coefficient_rows_module(ENTRIES[3:], "A22, A23, A33", width),
    }
    for k, (start, count) in enumerate(node_ranges()):
        out[f"Certificates/CompensationVertexNodes{k}.lean"] = nodes_module(k, start, count)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--write", action="store_true", help="write the modules")
    args = parser.parse_args()
    differ = []
    for name, text in modules().items():
        path = PROFILE / name
        if args.write:
            path.write_text(text)
        elif not path.is_file() or path.read_text() != text:
            differ.append(name)
    if differ:
        print("differs: " + ", ".join(differ))
        sys.exit(1)
    print("written" if args.write else "all modules reproduce byte for byte")


if __name__ == "__main__":
    main()
