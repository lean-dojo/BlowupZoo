/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageChecks
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# From a passed check of the blocks to the caps in the bounds of the first stages

## Motivation

The lemmas of the first stages of the row program of the operator family of (4.77) of
arXiv:2509.25116v3 (p. 43) have real weights of the families of modes, and bound distances and
sizes by `slotWeightSum`. A check of the blocks in the kernel has natural weights and caps.
What passes from a check to the bounds, and which cap of the columns does a limit of a fit
allow?

## The idea

The natural weights of the checks are the real weights of the node lemmas, by a cast. The
weighted sum of a block grows with the weights, so for real weights below the natural weights
of a passed check it is at most the cap of the check. A fit of a stage is an inequality
`X c + a < b` for the cap `c` of the weighted column sums; the largest such `c` is
`(b - a - 1) / X`, so a family of caps below the limit has a common cap that still fits.

## Main results

* `cast_stageWOne`, `cast_stageWDeriv`, `cast_stageWDeriv2`, `cast_stageWOdd`,
  `cast_stageWPolar`, `cast_stageWPolarDeriv` (all indices): the natural weights as real
  numbers, in the forms of the node lemmas.
* `slotWeightSum_le_cap`, `slotWeightSum_id_le_cap` (all widths, all data rows, all passed
  checks, all real weights below the weights of the check): the weighted sum of a block is at
  most the cap.
* `le_div_of_mul_add_lt`, `mul_div_add_lt` (all natural numbers): `X c + a < b` gives
  `c ≤ (b - a - 1) / X`, and `(b - a - 1) / X` satisfies the inequality.

## Relations

The weights, `weightedBlockCheck`, `slotWeightSum_le_of_check`, `slotWeightSum_id_le_of_check`
(`Exact/InverseResidual/OperatorStageChecks.lean`); `slotWeightSum_le_of_le`
(`OperatorStageEntries.lean`). Used by `ExactCert/OperatorRows/StageNear.lean` for the record
of the November data. The two lemmas on natural numbers are candidates for Mathlib.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

/-! ### The natural weights as real numbers -/

/-- The weight `1` as a real number. -/
theorem cast_stageWOne (m : ℕ) : ((stageWOne m : ℕ) : ℝ) = 1 := by
  rw [show stageWOne m = 1 from rfl, Nat.cast_one]

/-- The weight `2m + 2` as a real number. -/
theorem cast_stageWDeriv (m : ℕ) : ((stageWDeriv m : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by
  rw [show stageWDeriv m = 2 * m + 2 from rfl]
  push_cast
  ring

/-- The weight `(2m + 2)²` as a real number. -/
theorem cast_stageWDeriv2 (m : ℕ) : ((stageWDeriv2 m : ℕ) : ℝ) = (2 * (m : ℝ) + 2) ^ 2 := by
  rw [show stageWDeriv2 m = (2 * m + 2) ^ 2 from rfl]
  push_cast
  ring

/-- The weight `2m + 1` as a real number. -/
theorem cast_stageWOdd (m : ℕ) : ((stageWOdd m : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
  rw [show stageWOdd m = 2 * m + 1 from rfl]
  push_cast
  ring

/-- The weight `2i + 4` as a real number. -/
theorem cast_stageWPolar (i : ℕ) : ((stageWPolar i : ℕ) : ℝ) = 2 * (i : ℝ) + 4 := by
  rw [show stageWPolar i = 2 * i + 4 from rfl]
  push_cast
  ring

/-- The weight of the transposed derivatives of the sine modes as a real number, in the form
of `abs_profTransposed_sinModeDeriv_node_sub_le`. -/
theorem cast_stageWPolarDeriv (i : ℕ) :
    ((stageWPolarDeriv i : ℕ) : ℝ) = 3 * (2 * (i : ℝ) + 1) +
      ((i : ℝ) + 1) * (2 * ((i + 1 : ℕ) : ℝ) + 1) + (i : ℝ) * (2 * ((i - 1 : ℕ) : ℝ) + 1) := by
  rw [show stageWPolarDeriv i =
    3 * (2 * i + 1) + (i + 1) * (2 * (i + 1) + 1) + i * (2 * (i - 1) + 1) from rfl]
  push_cast
  ring

/-! ### The cap of a passed check, for real weights -/

/-- **The weighted sum of a block is at most the cap of a passed check**, for real weights
below the natural weights of the check. -/
theorem slotWeightSum_le_cap {w rows L F : ℕ} {data W cap : ℕ → ℕ} {ω : ℕ → ℝ} {j : ℕ}
    (hcheck : weightedBlockCheck w rows L F data W cap = true) (hj : j < F)
    (hω : ∀ m < rows, ω m ≤ W m) :
    slotWeightSum w rows L (fun l ↦ L * j + l) data ω ≤ cap j :=
  (slotWeightSum_le_of_le hω).trans (slotWeightSum_le_of_check hcheck hj)

/-- The weighted sum of the slots of rows of one block is at most the cap of a passed check,
for real weights below the natural weights of the check. -/
theorem slotWeightSum_id_le_cap {w rows L : ℕ} {data W cap : ℕ → ℕ} {ω : ℕ → ℝ}
    (hcheck : weightedBlockCheck w rows L 1 data W cap = true) (hω : ∀ m < rows, ω m ≤ W m) :
    slotWeightSum w rows L (fun l ↦ l) data ω ≤ cap 0 :=
  (slotWeightSum_le_of_le hω).trans (slotWeightSum_id_le_of_check hcheck)

/-! ### The largest cap below a limit -/

/-- A natural number `c` with `X c + a < b` is at most `(b - a - 1) / X`, for `X > 0`. -/
theorem le_div_of_mul_add_lt {X a b c : ℕ} (hX : 0 < X) (h : X * c + a < b) :
    c ≤ (b - a - 1) / X := by
  rw [Nat.le_div_iff_mul_le hX, Nat.mul_comm]
  omega

/-- The largest number allowed by `le_div_of_mul_add_lt` satisfies the inequality: for
`a < b` and every `X`, `X ((b - a - 1) / X) + a < b`. -/
theorem mul_div_add_lt (X : ℕ) {a b : ℕ} (hab : a < b) : X * ((b - a - 1) / X) + a < b := by
  have h := Nat.div_mul_le_self (b - a - 1) X
  rw [Nat.mul_comm] at h
  omega

end NavierStokes.Nonuniqueness.Exact.InverseResidual
