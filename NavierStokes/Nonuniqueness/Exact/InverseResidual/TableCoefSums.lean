/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableRowSound

/-!
# The sums of the absolute values of the coefficients of a stored table

## Motivation

The derivative bounds of the radial functions of a table field, for the remainder of the
radial rule on the ball (arXiv:2509.25116v3, Section 4.5.1, p. 43, for the tables of the
certificate of (4.77) of Hou, Wang and Yang), need the sums `∑_{m, l} |c_{k m l}|` of the
absolute values of the coefficients of a field of the table. How does the kernel compute them
from the packed rows?

## The idea

The coefficients of the field `c` in the row `m` are the `150` signed slots from the slot
`150 c` on. The program cuts this window out of the row once, reads its slots, and adds the
distances of the slots to the bias, which are the absolute values of the signed slots. The sum
over `2 ^ grid` is the sum of the absolute values of the real coefficients.

## Main results

* `tableCoefAbsNat T rows c` (all layouts, all rows, all fields): the program.
* `tableCoefAbsNat_eq` (same scope): it is `∑_{m ≤ 300} ∑_{l < 150}` of the absolute values of
  the signed slots.
* `sum_abs_tableCoeffs_eq` (all layouts, all rows, all fields, all components): the sum of the
  absolute values of the real coefficients `tableCoeffs` is the program over `2 ^ grid`.

## Relations

Level 8's `coeffAbsSumNat` with `coeffAbsSumNat_eq` (`Profile/FiniteRank/ExteriorProgram.lean`)
is the program for its layout and its rows, with its window `coeffWindow`; `natSum` is
SymLean's, `FiniteRank.slotWindow` and `FiniteRank.slot_slotWindow` are level 8's.
`tableCoeffs` is of `TableRowSound.lean`. The November check is in
`ExactCert/InverseResidualTable/CoefSums.lean`.

## What stays open

Nothing here. The link of level 8's `coeffAbsSumNat` to `tableCoefAbsNat levelEightLayout` is
`coeffAbsSumNat_eq_tableCoefAbsNat` (`LevelEightLinks.lean`).
-/

@[expose] public noncomputable section

open CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- **The sum of the absolute values of the coefficients of a field**, by natural sums: over
the rows `m ≤ 300` and the `150` slots of the window of the field `c` in the row, the distance
of the slot to the bias of the slots. Level 8's `coeffAbsSumNat j k` is the case of its layout
and the rows of its component `k`. -/
def tableCoefAbsNat (T : TableLayout) (rows : ℕ → ℕ) (c : ℕ) : ℕ :=
  natSum 301 fun m ↦ natSum 150 fun l ↦
    Nat.dist (slot T.coefWidth l (FiniteRank.slotWindow T.coefWidth 150 (150 * c) (rows m)))
      (slotBias T.coefWidth)

/-- The program adds the absolute values of the signed slots `150 c + l` of the rows
`m ≤ 300`. -/
theorem tableCoefAbsNat_eq (T : TableLayout) (rows : ℕ → ℕ) (c : ℕ) :
    tableCoefAbsNat T rows c = ∑ m ∈ Finset.range 301, ∑ l ∈ Finset.range 150,
      (signedSlot T.coefWidth (150 * c + l) (rows m)).natAbs := by
  rw [tableCoefAbsNat, natSum_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [natSum_eq_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [FiniteRank.slot_slotWindow (Finset.mem_range.mp hl), Nat.add_comm l, signedSlot]
  simp only [Nat.dist]
  omega

/-- **The sum of the absolute values of the real coefficients of a field of a stored table**
is the natural sum of the program over `2 ^ grid`, for every layout, every family of rows,
every field `c` and every component `k`. -/
theorem sum_abs_tableCoeffs_eq (T : TableLayout) (narrow : Fin 3 → ℕ → ℕ) (c : ℕ)
    (k : Fin 3) :
    ∑ ml : Fin (300 + 1) × Fin 150, |tableCoeffs T narrow c k ml.1 ml.2| =
      (tableCoefAbsNat T (narrow k) c : ℝ) / 2 ^ T.grid := by
  have hterm (m l : ℕ) :
      |((signedSlot T.coefWidth (150 * c + l) (narrow k m) : ℤ) : ℝ) / 2 ^ T.grid| =
        (((signedSlot T.coefWidth (150 * c + l) (narrow k m)).natAbs : ℕ) : ℝ) /
          2 ^ T.grid := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ T.grid), Nat.cast_natAbs,
      Int.cast_abs]
  rw [tableCoefAbsNat_eq, Fintype.sum_prod_type, Nat.cast_sum, Finset.sum_div]
  simp only [tableCoeffs]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ∑ l : Fin 150,
    |((signedSlot T.coefWidth (150 * c + l) (narrow k m) : ℤ) : ℝ) / 2 ^ T.grid|) (300 + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun l ↦
    |((signedSlot T.coefWidth (150 * c + l) (narrow k m) : ℤ) : ℝ) / 2 ^ T.grid|) 150,
    Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ ↦ hterm m l

end NavierStokes.Nonuniqueness.Exact.InverseResidual
