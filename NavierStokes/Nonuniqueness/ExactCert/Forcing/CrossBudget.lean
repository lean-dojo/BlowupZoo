/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.ShiftBudget
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.GramBudget

/-!
# The single sums of the row budgets of the November compensation matrix

## Motivation

The remainder of the radial rule for the Gram matrix on the ball of the fields `P_a + Q ψ̄_a`
of the certificate of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) contains, for
the pairs of a coefficient of the table and a term of `Q ψ̄`, the single sums
`∑_m q_m (727 / 22 + 1 / 32 + 25 / 4 + (2m + 2) π / 64) ^ e` of orders `1` and `64` over the
radial modes of the November `Q`. How large are they?

## The idea

The base rate `727 / 22 + 1 / 32 + 25 / 4` is at most `1573069 / 40000`, so the sums are at
most the natural sums `tableShiftNat gramTable 1573069 e` over `2 ^ 40 · 40000 ^ e`
(`Forcing.tableShift_le_of_nat`), which the kernel evaluates by one loop over the table of row
budgets: at most `520` at order `1` and `1.2 · 10^113` at order `64`.

## Main results

All for one example, the November `Q`.

* `gramTableShift_one_le`, `gramTableShift_64_le`: the two natural sums.
* `sum_tableBudget_cross_one_le`, `sum_tableBudget_cross_64_le`: the two single sums are at
  most `520` and `12 · 10^112`.

## Relations

`gramTable`, `gramTable_length` (`ExactCert/Forcing/GramBudget.lean`); `tableShiftNat`,
`tableShift_le_of_nat` (`Exact/Forcing/ShiftBudget.lean`). Level 8 has the same two checks for
its March matrix (`shiftWeightNat_one_le`: `521`, `shiftWeightNat_64_le`: `7.5 · 10^112`,
`Profile/FiniteRank/IntermediateBallRemainder.lean`). The sums are used by
`Exact/InverseResidual/BallRadialNumbers.lean`.

## What stays open

Nothing here. The two bounds were computed outside Lean from the table (exact integers:
`519.84` and `1.1848 · 10^113`); the kernel checks the inequalities.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The kernel evaluation of the single sum of order `1` at the base `1573069 / 40000`. -/
theorem gramTableShift_one_le :
    tableShiftNat gramTable 1573069 1 ≤ 520 * 2 ^ 40 * 40000 ^ 1 := by
  cega

/-- The kernel evaluation of the single sum of order `64` at the base `1573069 / 40000`. -/
theorem gramTableShift_64_le :
    tableShiftNat gramTable 1573069 64 ≤ 12 * 10 ^ 112 * 2 ^ 40 * 40000 ^ 64 := by
  cega

/-- **The single sum of order `1` of the row budgets of the November `Q`** at the base rate
`727 / 22 + 1 / 32 + 25 / 4` is at most `520`. -/
theorem sum_tableBudget_cross_one_le :
    ∑ m : Fin 300, tableBudget gramTable m *
      (727 / 22 + 1 / 32 + 25 / 4 + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ 1 ≤ 520 := by
  have h := tableShift_le_of_nat gramTable_length (ρ := 727 / 22 + 1 / 32 + 25 / 4)
    (by norm_num) (by norm_num) gramTableShift_one_le
  simpa only [Nat.cast_ofNat] using h

/-- **The single sum of order `64` of the row budgets of the November `Q`** at the base rate
`727 / 22 + 1 / 32 + 25 / 4` is at most `12 · 10^112`. -/
theorem sum_tableBudget_cross_64_le :
    ∑ m : Fin 300, tableBudget gramTable m *
      (727 / 22 + 1 / 32 + 25 / 4 + (2 * (m : ℝ) + 2) * Real.pi / 64) ^ 64 ≤
        12 * 10 ^ 112 := by
  have h := tableShift_le_of_nat gramTable_length (ρ := 727 / 22 + 1 / 32 + 25 / 4)
    (by norm_num) (by norm_num) gramTableShift_64_le
  rw [show ((12 * 10 ^ 112 : ℕ) : ℝ) = 12 * 10 ^ 112 by norm_num] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.November
