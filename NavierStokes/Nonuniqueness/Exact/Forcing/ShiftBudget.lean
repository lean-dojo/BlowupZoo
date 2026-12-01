/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramRemainder

/-!
# The single sums of the row budgets of an expansion, from a table

## Motivation

The derivative bounds of a radial function that pairs a table field with a field `Q ψ`
(arXiv:2509.25116v3, Section 4.5.1, p. 43, for the matrices of Hou, Wang and Yang) contain the
single sum `∑_m q_m (ρ + (2m + 2) π / 64) ^ e` over the radial modes of `Q`, with the row budgets
`q_m` and a base rate `ρ`. How is it bounded by a natural number that the kernel evaluates?

## The idea

As for the double sums of `Forcing/GramRemainder.lean`: with `π < 3927 / 1250` and
`ρ ≤ r / 40000`, the rate of the mode `m` is at most `(r + 3927 (m + 1)) / 40000`, so the sum
is at most `∑_m t_m (r + 3927 (m + 1)) ^ e` over `2 ^ 40 · 40000 ^ e` for a table of budgets
`t_m` in units of `2 ^ (-40)`.

## Main results

* `tableShiftNat T r e` (all tables, all `r`, `e`): the natural sum.
* `tableShift_le`, `tableShift_le_of_nat` (all tables of `M` row budgets, all base rates
  `0 ≤ ρ ≤ r / 40000`, all orders): the single sum is at most the natural sum over
  `2 ^ 40 · 40000 ^ e`, hence at most `B` if the natural sum is at most `B · 2 ^ 40 · 40000 ^ e`.

## Relations

`rateNat`, `rateNat_cast`, `radialRate_le`, `tableBudget` and the double sums `tableWeightNat`,
`tableWeight_le`, `tableWeight_le_of_nat` are those of `Forcing/GramRemainder.lean`; `tableSum`
is level 8's. Level 8's `shiftWeightNat` with `shiftWeight_le`
(`Profile/FiniteRank/IntermediateBallRemainder.lean`) is the same sum for its table
`gramQTable` and the base `251250 + 1323069`, with the two numbers added in another order; the
link is not proved. The November numbers are in `ExactCert/Forcing/CrossBudget.lean`.

## What stays open

Nothing in these statements.
-/

@[expose] public noncomputable section

open Real Finset
open NavierStokes.Nonuniqueness.Ball (tableSum tableSum_eq)

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- `∑ₘ tₘ x_m ^ e` in natural numbers, for a table `T` of row budgets and
`x_m = rateNat r m`. -/
def tableShiftNat (T : List ℕ) (r e : ℕ) : ℕ :=
  tableSum (fun m t ↦ Nat.mul t (Nat.pow (rateNat r m) e)) T 0

/-- **The single sums from a table.** For a table `T` of `M` row budgets in units of
`2 ^ (-40)` and a base rate `0 ≤ ρ ≤ r / 40000`, the sum
`∑_m q_m (ρ + (2m + 2) π / 64) ^ e` is at most the natural sum `tableShiftNat T r e` over
`2 ^ 40 · 40000 ^ e`. -/
theorem tableShift_le {T : List ℕ} {M : ℕ} (hT : T.length = M) {r : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (r : ℝ) / 40000) (e : ℕ) :
    ∑ m : Fin M, tableBudget T m * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e ≤
      (tableShiftNat T r e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
  have hterm (m : ℕ) : tableBudget T m * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e ≤
      (T.getD m 0 : ℝ) * (rateNat r m : ℝ) ^ e / (2 ^ 40 * 40000 ^ e) := by
    have h0 : 0 ≤ ρ + (2 * (m : ℝ) + 2) * π / 64 := by positivity
    have h1 : ρ + (2 * (m : ℝ) + 2) * π / 64 ≤ (rateNat r m : ℝ) / 40000 := by
      rw [rateNat_cast]
      have a := radialRate_le m
      linarith
    have hp := pow_le_pow_left₀ h0 h1 e
    rw [div_pow] at hp
    unfold tableBudget
    calc (T.getD m 0 : ℝ) / 2 ^ 40 * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e
        ≤ (T.getD m 0 : ℝ) / 2 ^ 40 * ((rateNat r m : ℝ) ^ e / 40000 ^ e) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by field_simp
  calc _ ≤ ∑ m ∈ range M,
        (T.getD m 0 : ℝ) * (rateNat r m : ℝ) ^ e / (2 ^ 40 * 40000 ^ e) := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ tableBudget T m *
          (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e) M]
        exact sum_le_sum fun m _ ↦ hterm m
    _ = (tableShiftNat T r e : ℝ) / (2 ^ 40 * 40000 ^ e) := by
        unfold tableShiftNat
        simp only [tableSum_eq, hT, zero_add, Nat.mul_eq, Nat.pow_eq]
        push_cast
        rw [sum_div]

/-- **A single sum from a natural-number check.** If
`tableShiftNat T r e ≤ B · 2 ^ 40 · 40000 ^ e`, the sum `∑_m q_m (ρ + (2m + 2) π / 64) ^ e`
with the row budgets of the table `T` and a base rate `0 ≤ ρ ≤ r / 40000` is at most `B`. -/
theorem tableShift_le_of_nat {T : List ℕ} {M : ℕ} (hT : T.length = M) {r : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (r : ℝ) / 40000) {e B : ℕ}
    (h : tableShiftNat T r e ≤ B * 2 ^ 40 * 40000 ^ e) :
    ∑ m : Fin M, tableBudget T m * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ e ≤ (B : ℝ) := by
  refine (tableShift_le hT hρ0 hρ e).trans ?_
  have h' : (tableShiftNat T r e : ℝ) ≤ (B : ℝ) * 2 ^ 40 * 40000 ^ e := by exact_mod_cast h
  rw [div_le_iff₀ (by positivity)]
  linarith

end NavierStokes.Nonuniqueness.Exact.Forcing
