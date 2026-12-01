/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.PackedSlots

/-!
# The program of the stored conversion columns of the odd layout

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩`. At a node of the ball the kernel turns
the `150` degrees of a stored odd field into angular modes by one packed product with stored
conversion columns. The tree stores the exact conversion numerators over `2^600`, in slots too
wide for that product. Which program writes the rounded columns from them?

## The idea

The column `l` of component `c` holds, for each angular mode `j`, an integer within one unit of
`2^g` times the conversion number of `(c, l, j)`. For the radial component the number is
`2^10` times the conversion coefficient, so the integer is `⌊2^(g+10) n / 2^600⌋` for the exact
numerator `n`. For the polar component the coefficient is multiplied by
`-2^9 (2j+1) / ((2l+1)(2l+2))`, so the integer is minus the quotient of
`2^(g+9) (2j+1) n` by `2^600 (2l+1)(2l+2)`. For the swirl the column is `2^(g+10)` at `j = l`
and `0` elsewhere. The program reads `n` from a stored row and packs the `150` integers of a
column in signed slots, the mode `j` in the slot `149 - j`. It is run once, when the module of
the literal is elaborated. Nothing is proved about it: the kernel checks the stored columns
against the exact numerators by another program.

## Main results

Definitions only (scope: all grids `g`, slot widths and stored rows; `150` degrees and modes).

* `ballConvNumer wc conv l j`: the numerator read from the slot `j` of the stored row `l`.
* `ballConvNum g wc conv c j l`: the integer of the mode `j` in the column `l` of component `c`.
* `ballConvColOf g wc wm conv c l`: the column, `150` signed slots of width `wm`.
* `ballConvColsOf g wc wm conv c`: the `150` columns of a component in one number.
* `ballConvColAt wm L0 L1 L2 c l`: the column `l` of component `c` read from three such numbers.

## Relations

The stored rows are `oddTables.conv` with the width `oddTables.wc`
(`ExactCert/EigenResidual/Instance.lean`); the exact numbers are `ballConv`
(`Exact/OddFields/BallRowExact.lean`); the test of stored columns is `ballConvCheck`
(`Exact/OddFields/BallRowPrograms.lean`) and its meaning `BallConvRows.of_check`
(`Exact/OddFields/BallConvRows.lean`). The generated module `ExactCert/OddCross/ConvCols.lean`
evaluates `ballConvColsOf 60` three times and defines `crossConvCol` by `ballConvColAt`.
`slot`, `slotBias`, `packSlots` are SymLean's (`CAS/Numerics/PackedSlots.lean`).

## What stays open

Nothing here: a definition proves nothing. The rounding is toward zero, which is within one
unit; the test `ballConvCheck` decides whether the stored columns are accepted.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics

/-- The exact conversion numerator of the degree `l` and the mode `j`, read from the signed
slot `j` of width `wc` of the stored row `conv l`. The numerators are not negative. -/
def ballConvNumer (wc : ℕ) (conv : ℕ → ℕ) (l j : ℕ) : ℕ :=
  Nat.sub (slot wc j (conv l)) (slotBias wc)

/-- **The integer of the mode `j` in the column `l` of component `c`** (`0` radial, `1` polar,
`2` swirl) on the grid `2^-g`: `⌊2^(g+10) n / 2^600⌋`, minus
`⌊2^(g+9) (2j+1) n / (2^600 (2l+1)(2l+2))⌋`, or `2^(g+10)` at `j = l` and `0` elsewhere, with
`n` the exact conversion numerator over `2^600`. -/
def ballConvNum (g wc : ℕ) (conv : ℕ → ℕ) (c j l : ℕ) : ℤ :=
  cond (Nat.beq c 0)
    (Int.ofNat (Nat.div (Nat.mul (Nat.pow 2 (g + 10)) (ballConvNumer wc conv l j))
      (Nat.pow 2 600)))
    (cond (Nat.beq c 1)
      (Int.neg (Int.ofNat (Nat.div
        (Nat.mul (Nat.mul (Nat.pow 2 (g + 9)) (2 * j + 1)) (ballConvNumer wc conv l j))
        (Nat.mul (Nat.pow 2 600) ((2 * l + 1) * (2 * l + 2))))))
      (cond (Nat.beq j l) (Int.ofNat (Nat.pow 2 (g + 10))) 0))

/-- **The column `l` of component `c`**: `150` signed slots of width `wm`, the integer of the
mode `j` in the slot `149 - j`, stored with the bias of the slot. -/
def ballConvColOf (g wc wm : ℕ) (conv : ℕ → ℕ) (c l : ℕ) : ℕ :=
  packSlots wm 150 fun s ↦
    Int.toNat (Int.add (ballConvNum g wc conv c (Nat.sub 149 s) l) (Int.ofNat (slotBias wm)))

/-- The `150` columns of component `c` in one number: the column `l` in the slot `l` of width
`wm * 150`. -/
def ballConvColsOf (g wc wm : ℕ) (conv : ℕ → ℕ) (c : ℕ) : ℕ :=
  packSlots (wm * 150) 150 (ballConvColOf g wc wm conv c)

/-- The column `l` of component `c` read from the three stored numbers `L0`, `L1`, `L2` of the
components. -/
def ballConvColAt (wm L0 L1 L2 c l : ℕ) : ℕ :=
  slot (wm * 150) l (cond (Nat.beq c 0) L0 (cond (Nat.beq c 1) L1 L2))

end NavierStokes.Nonuniqueness.Exact.OddFields
