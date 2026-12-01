/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageEntries
public import CAS.Numerics.WeightedAbsSums
public import CAS.Numerics.MatrixPositivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The weighted sums of the data rows of the first stages as natural numbers

## Motivation

The fits and the distances of the first stages of the row program of the operator family of
(4.77) of arXiv:2509.25116v3 (p. 43) are stated with weighted sums of the absolute values of the
slots of the data rows: integers for a column, real numbers for a block. Which natural numbers,
computed from the rows and from natural weights, are these sums, so that one comparison of
natural numbers in the kernel bounds them?

## The idea

The absolute value of a signed slot is the natural number `slotAbs` of SymLean. So a weighted
column sum is the cast of `∑_m ω_m slotAbs w k (data m)`. The rows hold the blocks of `L` slots
of `F` fields one after the other. The block `j` of a row is its slot `j` of width `w L`, and
the slots of that block are the slots `L j + l` of the row (`slot_slot_mul`). For the cut
blocks SymLean has the computed sum `weightedAbsSum`, with a weight `1` of the columns. The
check `weightedBlockCheck` compares the sum of every block with a cap. A column sum is one term
of each row of the sum of its block, so the same check bounds the column sums. The block is cut
out, and not reached by a division of the row, because the kernel keeps every intermediate
number of a check: with cut blocks these are short.

## Main results

All for every width, all data rows and all natural weights (scope: all).

* `sum_mul_abs_signedSlot_eq`, `weighted_col_le_of_nat`: the weighted column sum is the cast of
  a sum of natural numbers, and a bound of the natural sums for the slots `k < n` gives the
  hypothesis `hcol` of `stageSum_fit_of_cap`.
* `stageWOne`, `stageWDeriv`, `stageWDeriv2`, `stageWOdd`, `stageWPolar`, `stageWPolarDeriv`:
  the natural weights of the families of modes of the first stages, as programs of the kernel.
* `weightedBlockCheck`, `weightedAbsSum_slot_le_of_check`: the check of the blocks of `F` fields
  against caps, and what it says.
* `slotWeightSum_eq_weightedAbsSum_slot`, `slotWeightSum_le_of_check`,
  `slotWeightSum_id_le_of_check`: the weighted sum of the block `j` is SymLean's
  `weightedAbsSum` of the cut blocks, so a passed check bounds it; for rows of one block the
  slot map is the identity.
* `weighted_col_le_weightedAbsSum_slot`, `weighted_col_le_of_check`: a weighted column sum is
  at most the weighted sum of its block, so a passed check with caps below `C` bounds every
  column sum by `C`.

## Relations

`slotWeightSum`, `stageSum_fit_of_cap` (`Exact/InverseResidual/OperatorStageEntries.lean`);
SymLean's `slotAbs`, `cast_slotAbs` (`CAS/Numerics/PackedLinearAlgebra.lean`), `weightedAbsSum`,
`weightedAbsSum_eq` (`CAS/Numerics/WeightedAbsSums.lean`), `slot_slot_mul`, `natSum_eq_sum`
(`CAS/Numerics/PackedSlots.lean`), `natAll_spec` (`CAS/Numerics/MatrixPositivity.lean`). The
checks of the November rows are in `ExactCert/OperatorRows/StageSums.lean` and
`StageSumsProfile.lean`; `OperatorStageCaps.lean` and `ExactCert/OperatorRows/StageNear.lean`
use the check.

## What stays open

Nothing here. The weights of the lemmas of the stages are real numbers; for natural weights
`slotWeightSum_le_of_le` passes from one to the other.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

/-! ### The weighted sum of a column -/

/-- **A weighted column sum is a sum of natural numbers.** For all data rows and natural
weights: `∑_m ω_m |D_{m k}|` is the cast of `∑_m ω_m slotAbs w k (data m)`. -/
theorem sum_mul_abs_signedSlot_eq (w rows k : ℕ) (data ω : ℕ → ℕ) :
    ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| =
      ((∑ m ∈ range rows, ω m * slotAbs w k (data m) : ℕ) : ℤ) := by
  push_cast
  exact sum_congr rfl fun m _ ↦ by rw [cast_slotAbs]

/-- **The weighted column sums from natural numbers**: if `∑_m ω_m slotAbs w k (data m) ≤ C`
for the slots `k < n`, then the weighted column sums are at most `C`, in the form `hcol` of
`stageSum_fit_of_cap`. -/
theorem weighted_col_le_of_nat {w rows n : ℕ} {data ω : ℕ → ℕ} {C : ℕ}
    (h : ∀ k < n, ∑ m ∈ range rows, ω m * slotAbs w k (data m) ≤ C) :
    ∀ k < n, ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| ≤ C := fun k hk ↦ by
  rw [sum_mul_abs_signedSlot_eq]
  exact_mod_cast h k hk

/-! ### The natural weights of the families of modes -/

/-- The weight `1` of the families of modes that are at most `1` (`evenMode`, `sinMode`) and of
the tables. -/
def stageWOne : ℕ → ℕ := fun _ ↦ 1

/-- The weight `2m + 2` of the first derivative and of the quotient of the even modes. -/
def stageWDeriv : ℕ → ℕ := fun m ↦ Nat.add (Nat.mul 2 m) 2

/-- The weight `(2m + 2)²` of the second derivative of the even modes. -/
def stageWDeriv2 : ℕ → ℕ := fun m ↦ Nat.pow (Nat.add (Nat.mul 2 m) 2) 2

/-- The weight `2m + 1` of the two pressure families and of the derivative of the sine modes. -/
def stageWOdd : ℕ → ℕ := fun m ↦ Nat.add (Nat.mul 2 m) 1

/-- The weight `2i + 4` of the transposed sine modes. -/
def stageWPolar : ℕ → ℕ := fun i ↦ Nat.add (Nat.mul 2 i) 4

/-- The weight `3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)` of the transposed derivatives of the
sine modes, with the subtraction of natural numbers (`i - 1` is `0` for `i = 0`). -/
def stageWPolarDeriv : ℕ → ℕ := fun i ↦
  Nat.add (Nat.add (Nat.mul 3 (Nat.add (Nat.mul 2 i) 1))
    (Nat.mul (Nat.add i 1) (Nat.add (Nat.mul 2 (Nat.add i 1)) 1)))
    (Nat.mul i (Nat.add (Nat.mul 2 (Nat.sub i 1)) 1))

/-! ### The check of the blocks -/

/-- The check of the weighted sums of the blocks of `F` fields: for every `j < F` the sum over
the rows `m < rows` and the slots `l < L` of `ω m` times the absolute value of the slot `l` of
the block `j` of the row `m` is at most `cap j`. The block `j` is the slot `j` of width `w L`
of the row. -/
def weightedBlockCheck (w rows L F : ℕ) (data ω cap : ℕ → ℕ) : Bool :=
  natAll F fun j ↦
    Nat.ble (weightedAbsSum rows L w (fun m ↦ slot (Nat.mul w L) j (data m)) ω fun _ ↦ 1) (cap j)

/-- **What a passed check of the blocks says**: the computed sum of the block `j < F` is at
most its cap. -/
theorem weightedAbsSum_slot_le_of_check {w rows L F : ℕ} {data ω cap : ℕ → ℕ}
    (h : weightedBlockCheck w rows L F data ω cap = true) {j : ℕ} (hj : j < F) :
    weightedAbsSum rows L w (fun m ↦ slot (w * L) j (data m)) ω (fun _ ↦ 1) ≤ cap j :=
  Nat.le_of_ble_eq_true (natAll_spec h hj)

/-! ### The weighted sum of a block -/

/-- **The weighted sum of a block as a computed natural number.** For natural weights of the
rows and the slots `L j + l`, `l < L`: `slotWeightSum` is SymLean's `weightedAbsSum` of the
blocks `j` cut out of the rows, with the weight `1` of the columns. -/
theorem slotWeightSum_eq_weightedAbsSum_slot (w rows L j : ℕ) (data ω : ℕ → ℕ) :
    slotWeightSum w rows L (fun l ↦ L * j + l) data (fun m ↦ (ω m : ℝ)) =
      (weightedAbsSum rows L w (fun m ↦ slot (w * L) j (data m)) ω fun _ ↦ 1 : ℝ) := by
  have e : ∀ l ∈ range L, ∀ m : ℕ,
      signedSlot w l (slot (w * L) j (data m)) = signedSlot w (L * j + l) (data m) :=
    fun l hl m ↦ by rw [signedSlot, signedSlot, slot_slot_mul (mem_range.mp hl)]
  rw [weightedAbsSum_eq]
  unfold slotWeightSum
  exact sum_congr rfl fun m _ ↦ sum_congr rfl fun l hl ↦ by rw [e l hl m, Nat.cast_one, mul_one]

/-- **The weighted sum of a block from a passed check**: the sum of the block `j < F` at the
slots `L j + l` is at most the cap of the block. -/
theorem slotWeightSum_le_of_check {w rows L F : ℕ} {data ω cap : ℕ → ℕ}
    (h : weightedBlockCheck w rows L F data ω cap = true) {j : ℕ} (hj : j < F) :
    slotWeightSum w rows L (fun l ↦ L * j + l) data (fun m ↦ (ω m : ℝ)) ≤ cap j := by
  rw [slotWeightSum_eq_weightedAbsSum_slot]
  exact_mod_cast weightedAbsSum_slot_le_of_check h hj

/-- The weighted sum of the first `L` slots of rows of one block, from a passed check with
`F = 1`: the slot map is the identity. -/
theorem slotWeightSum_id_le_of_check {w rows L : ℕ} {data ω cap : ℕ → ℕ}
    (h : weightedBlockCheck w rows L 1 data ω cap = true) :
    slotWeightSum w rows L (fun l ↦ l) data (fun m ↦ (ω m : ℝ)) ≤ cap 0 := by
  have h1 := slotWeightSum_le_of_check h Nat.zero_lt_one
  simpa only [Nat.mul_zero, Nat.zero_add] using h1

/-! ### The column sums from the check of the blocks -/

/-- **A weighted column sum is at most the weighted sum of its block**: for the slot
`L j + l`, `l < L`. -/
theorem weighted_col_le_weightedAbsSum_slot {w rows L : ℕ} (j : ℕ) {l : ℕ} (hl : l < L)
    (data ω : ℕ → ℕ) :
    ∑ m ∈ range rows, ω m * slotAbs w (L * j + l) (data m) ≤
      weightedAbsSum rows L w (fun m ↦ slot (w * L) j (data m)) ω (fun _ ↦ 1) := by
  simp only [weightedAbsSum, natSum_eq_sum, Nat.mul_eq, Nat.mul_one]
  refine sum_le_sum fun m _ ↦ Nat.mul_le_mul_left _ ?_
  have e : slotAbs w (L * j + l) (data m) = slotAbs w l (slot (w * L) j (data m)) := by
    rw [slotAbs, slotAbs, slot_slot_mul hl]
  rw [e]
  exact single_le_sum (f := fun l ↦ slotAbs w l (slot (w * L) j (data m)))
    (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hl)

/-- **The weighted column sums from a passed check of the blocks**: if every cap is at most
`C`, then the weighted sum of every column `k < L F` is at most `C`, in the form of the
hypothesis of `weighted_col_le_of_nat`. -/
theorem weighted_col_le_of_check {w rows L F : ℕ} {data ω cap : ℕ → ℕ} {C : ℕ}
    (h : weightedBlockCheck w rows L F data ω cap = true) (hL : 0 < L)
    (hC : ∀ j < F, cap j ≤ C) :
    ∀ k < L * F, ∑ m ∈ range rows, ω m * slotAbs w k (data m) ≤ C := fun k hk ↦ by
  have hj : k / L < F := Nat.div_lt_of_lt_mul hk
  have h1 := weighted_col_le_weightedAbsSum_slot (w := w) (rows := rows) (k / L)
    (Nat.mod_lt k hL) data ω
  rw [Nat.div_add_mod] at h1
  exact h1.trans ((weightedAbsSum_slot_le_of_check h hj).trans (hC _ hj))

end NavierStokes.Nonuniqueness.Exact.InverseResidual
