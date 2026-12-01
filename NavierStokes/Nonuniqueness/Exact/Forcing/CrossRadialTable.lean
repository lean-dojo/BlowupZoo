/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialSums
public import NavierStokes.Nonuniqueness.Exact.Forcing.ShiftBudget

/-!
# The derivatives of the radial function of a cross pair from a table of row budgets

## Motivation

`Forcing.abs_iteratedDeriv_crossRadialFun_le` bounds the derivatives of the radial function of
a cross pair `⟨Q ψ, Φ⟩` (Hou, Wang and Yang, arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46,
for `Θ_s^v ≤ 33.6`) by a constant times `∑_m q_m (ρ + (2m+2) π / 64)^n`, with the row budgets
`q_m` of the expansion `Q`. How does the kernel evaluate this sum for a table of budgets?

## The idea

A table `T` holds the budgets in units of `2^-40`, and `π < 3927 / 1250`, so
`ρ + (2m+2) π / 64 ≤ (r + 3927 (m + 1)) / 40000` for a natural number `r` with
`ρ ≤ r / 40000`. The sum is then at most the natural number
`∑_m t_m (r + 3927 (m + 1))^e` over `2^40 · 40000^e`, which the kernel evaluates by one loop
over the table: `Forcing.tableShiftNat`, with `tableShift_le_of_nat`. Here the base rate is
`ρ = 1/32 + ρ₀ + fieldRadialRate M'`: the rate of the weight, of the Bessel modes and of the
stored field. This is the single sum that belongs to one factor `Q ψ`; the Gram matrix of two
such factors has the double sum `tableWeightNat`.

## Main results

* `Forcing.abs_iteratedDeriv_crossRadialFun_le_of_table` (all expansions with a table of row
  budgets, all finite families of Bessel modes with rates at most `ρ₀` and amplitude at most
  `A`, all stored odd fields of scale `22` with data rows and sums of absolute numerators at
  most `S`, all `σ`, all orders `n ≤ 64`, all `x ∈ [0, 32]`): the derivative of order `n` of the
  radial function is at most `crossRadialConstant M' D S σ · A · N`, if the natural sum of order
  `n` is at most `N · 2^40 · 40000^n`.

## Relations

Uses `abs_iteratedDeriv_crossRadialFun_le`, `crossRadialConstant`, `fieldRadialRate`
(`Exact/Forcing/CrossRadialSums.lean`), `tableShiftNat`, `tableShift_le_of_nat`
(`Exact/Forcing/ShiftBudget.lean`) and `tableBudget` (`Exact/Forcing/GramRemainder.lean`). The
twin for two factors is `tableWeightNat` with `tableWeight_le_of_nat`
(`Exact/Forcing/GramRemainder.lean`); level 8's `velShiftWeightNat` with `velShiftWeight_le`
(`Determinant/VelBallRule.lean`) is the case of its table and its shift.
`ExactCert/OddCross/RadialCheck.lean` runs the check for the November table, and
`Exact/Forcing/CrossRadialConstants.lean` states the constants of the rule.

## What stays open

Nothing in these statements.
-/

@[expose] public noncomputable section

open Real CAS.Numerics
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball (basisRadialRate gramAmplitude gramAmplitude_nonneg)
open NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.Exact.OddFields

namespace NavierStokes.Nonuniqueness.Exact.Forcing

variable {M L : ℕ} {ι : Type*} [Fintype ι]

/-- **The derivatives of the radial function of a cross pair from a natural-number check.**
Under the hypotheses of `abs_iteratedDeriv_crossRadialFun_le` with the row budgets of a table
`T`, an amplitude `A` of the combination `ψ`, and a numerator `r` with
`1/32 + ρ₀ + fieldRadialRate M' ≤ r / 40000`: if
`tableShiftNat T r n ≤ N · 2^40 · 40000^n` for an order `n ≤ 64`, the derivative of order
`n` of `crossRadialFun Q k l α w B σ` is at most `crossRadialConstant M' D S σ · A · N` on
`[0, 32]`. The sum over the radial modes is `tableShift_le_of_nat` at the base rate
`1/32 + ρ₀ + fieldRadialRate M'`. -/
theorem abs_iteratedDeriv_crossRadialFun_le_of_table (Q : Expansion M L) (k : ι → ModeKind)
    (l : ι → ℕ) (α w : ι → ℝ) {M' : ℕ} {B : CandidateCoefficients M' 150} {D wd d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D wd d rad sw) (hs : B.scale = 22) (σ : ℕ) {S : ℝ}
    (hS : ∀ c : Fin 3, ∑ l' : Fin 150, ∑ t : Fin (stageCount M' c),
      |(signedSlot wd l' (stageData wd M' rad sw c t) : ℝ)| ≤ S)
    {T : List ℕ} (hT : T.length = M)
    (hqw : ∀ s m, ∑ n, |Q.coefficient s m n| ≤ tableBudget T m) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ∀ a, basisRadialRate 32 (l a) (α a) ≤ ρ₀) {r : ℕ}
    (hr : 1 / 32 + ρ₀ + fieldRadialRate M' ≤ (r : ℝ) / 40000) {A : ℝ}
    (hA : gramAmplitude k l α w ≤ A) {n N : ℕ} (hn : n ≤ 64)
    (hnat : tableShiftNat T r n ≤ N * 2 ^ 40 * 40000 ^ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 32) :
    |iteratedDeriv n (crossRadialFun Q k l α w B σ) x| ≤
      crossRadialConstant M' D S σ * (A * (N : ℝ)) := by
  have hRF := fieldRadialRate_nonneg M'
  have h := abs_iteratedDeriv_crossRadialFun_le Q k l α w hB hs σ hS hqw hρ₀ hρ hn hx
  -- the sum over the radial modes, at the base rate `1/32 + ρ₀ + fieldRadialRate M'`
  have hbase : (0 : ℝ) ≤ 1 / 32 + ρ₀ + fieldRadialRate M' :=
    add_nonneg (add_nonneg (by norm_num) hρ₀) hRF
  have hsum : ∑ m : Fin M, tableBudget T m *
      (1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n ≤ (N : ℝ) := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ ↦ ?_)
      (tableShift_le_of_nat hT hbase hr hnat)
    have e : 1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M' =
        1 / 32 + ρ₀ + fieldRadialRate M' + (2 * (m : ℝ) + 2) * π / 64 := by ring
    rw [e]
  have hsum0 : 0 ≤ ∑ m : Fin M, tableBudget T m *
      (1 / 32 + ρ₀ + (2 * (m : ℝ) + 2) * π / 64 + fieldRadialRate M') ^ n :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (by unfold tableBudget; positivity)
      (pow_nonneg (add_nonneg (add_nonneg (add_nonneg (by norm_num) hρ₀) (by positivity))
        hRF) n)
  have hS0 : 0 ≤ S :=
    (Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun t _ ↦ abs_nonneg _).trans (hS 0)
  have hK := crossTermConstant_nonneg M'
  have hC : 0 ≤ crossRadialConstant M' D S σ := by
    unfold crossRadialConstant
    positivity
  have hA0 := gramAmplitude_nonneg k l α w
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul hA hsum hsum0 (hA0.trans hA)) hC)

end NavierStokes.Nonuniqueness.Exact.Forcing
