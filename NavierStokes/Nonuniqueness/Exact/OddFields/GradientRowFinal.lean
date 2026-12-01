/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowAssembly
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientRowProgram
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientMatrixSlots
public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientModeRows
public import PDE.Analysis.Approximation.LagrangeBounds
public import CAS.Analysis.Matrix.QuadraticFormBounds
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSums

/-!
# The gradient form of a family from the row Gram matrices of the gradient programs

## Motivation

The kernel programs for the gradient bound (4.82) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) add up, over the rows of the trapezoid rule with `N` intervals, the
row Gram matrix of a first triple of rounded rows plus `2²⁰` times that of a second triple,
with the integer row weights `1, 2, …, 2, 1`. Which bound of the quadratic form of the
gradients of a family of stored odd fields does this sum give?

## The idea

For `2M + 6 < 2N` the quadratic form of the gradients is `4π s³` times the sum over the rows
of the rule of the weight of the row times the form with five rows at the exact combined rows
(`GradientRowAssembly.lean`). By Young's inequality the form at the exact rows is below `(1+η)`
times the form at rows built from the rounded slots plus `(1+1/η)` times the form at the
difference.

The form at the rows built from the rounded slots, on the scale `σ = s · 2^(D-r)`, is below
`1/(2¹⁹⁵ σ²)` times the form of the two row Gram matrices, because the six integer matrices
are above the scaled Gram numbers (`GradientMatrixSlots.lean`).

For the difference, each of the five rows of the program is a multiple of an exact row of the
field: `-(4s/2¹¹)`, `s/2¹⁰` or `-(μ_l s/2¹⁸)` times the row (`GradientModeRows.lean`). If a
program row is within `δ` of its rounded slot over `2^(D-r)`, the exact row is within
`(2¹⁷/s) δ` of the multiple of the rounded slot, since `2¹¹/(4s)`, `2¹⁰/s` and
`2¹⁸/(μ_l s)` are at most `2¹⁷/s` (`μ_l ≥ 2`). A combination with the coefficients `c` is
within `(2¹⁷/s) δ ∑ⱼ |cⱼ|`, and `(∑ⱼ |cⱼ|)² ≤ n ∑ⱼ cⱼ²`. So the form at the difference is at
most `rowFormFiveConstant 150 · (2¹⁷ δ/s)² · n ∑ⱼ cⱼ²` at every row.

The weight of the row `a` is `π/(4N)` times the integer weight, and the integer weights add
up to `2N`. So the sum over the rows is `π/(4N)` times the form of the integer sum
`gradientRowSum` and `2N` times the error.

## Main results

* `Eigenpair.rowFormFiveConstant_nonneg` (scope: all `L`): `0 ≤ rowFormFiveConstant L`.
* `trapezoidRowWeight_eq` (all rules `N`, all rows `a`), `trapezoidRowWeight_of_lt` (all
  rules `N`, rows `a > N`): the integer row weight with `if`, and `0` past the last row.
* `trapezoidRowWeight_eq_two_mul_trapezoidFactor`,
  `quarterTrapezoidWeight_eq_trapezoidRowWeight` (all rules `N`, rows `a ≤ N`),
  `sum_range_trapezoidRowWeight` (all rules `N > 0`): the weight of the rule is `π/(4N)` times
  the integer weight, and the integer weights add up to `2N`.
* `gradientRowSum` (definition), `gradientRowSum_cast` (all tables, rules, data): the integer
  sum over the rows `a ≤ N`, and its real value.
* `sum_quarterTrapezoidWeight_mul_form` (all `N > 0`, all coefficients, all numbers `g a i j`):
  the sum over the rows of the rule of a multiple of a quadratic form plus a constant.
* `roundedRadialRows`, `roundedQuotientRows` (definitions), `rowFormFive_le_gradientRowGram`
  (all tables `T` that pass `oddReciprocalCheck 195 302`, all rows `R t j k`, all
  coefficients, every scale `σ`, every row `q₁`): the form with five rows at the rows built
  from the rounded slots is at most `1/(2¹⁹⁵ σ²)` times the form of the two row Gram matrices.
* `abs_sub_mul_le_of_quotientRow`, `abs_sub_mul_le_of_flowRow`, `abs_sub_mul_le_of_slopeRow`
  (all real numbers with `s > 0`, `μ ≥ 2`): the step from a program row to an exact row for
  the three kinds of rows.
* `abs_gradQuotientRow_sub_le` (the two quotient rows, as one statement),
  `abs_gradRadialRow_sub_le` (the radial rows of the radial component and of the swirl, as
  one statement), `abs_gradRadialRow_one_sub_le` (all fields with a positive scale, all rules
  `N`, rows `a`, columns `l`; the row identity of the field is a hypothesis of the first two
  and comes from `FieldRows` in the third; the slot bound is a hypothesis): the five exact
  rows of a field are within `(2¹⁷/s) δ` of the multiples of the rounded slots.
* `rowFormFive_sub_roundedRows_le` (all families of one scale `s > 0` with `FieldRows`, all
  `N`, rows `a`, coefficients, all `δ ≥ 0`; the slot bound at the row is a hypothesis): the
  form at the difference of the exact combined rows and the rows built from the rounded slots.
* `sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram` (all `M`, all families of
  `n` stored odd fields with `M` radial modes and 150 columns, of one scale `s > 0`, with
  `FieldRows`; all rules `N` with `2M + 6 < 2N`; all tables `T` that pass
  `oddReciprocalCheck 195 302`; all `c`, all `η > 0`; the slot bound `hslot` is a hypothesis):
  `∑ᵢⱼ cᵢ cⱼ ∫ ∑ₖ ⟨∂ₖ v_i, ∂ₖ v_j⟩ ≤ 4π s³ · π/(4N) · ((1+η)/(2¹⁹⁵ (s 2^(D-r))²) ·
  ∑ᵢⱼ cᵢ cⱼ gradientRowSum i j + (1+1/η) · 2N · rowFormFiveConstant 150 · (2¹⁷ δ/s)² ·
  n ∑ⱼ cⱼ²)`.

## Relations

Uses `sum_sum_mul_mul_integral_sum_inner_fderiv_le_of_rows` (`GradientRowAssembly.lean`),
`rowFormFive_le_rowGramOf` (`GradientRowProgram.lean`), `rowFormFive_le_of_abs_le`,
`rowFormFiveConstant`, `two_le_angularEigenvalue` (`GradientRowBound.lean`),
`signedSlot_gradientCol`, `natAbs_gradientEntry_le` and the six forms
`gradientEntry_zero_zero_form_le` to `gradientEntry_one_two_form_le`
(`GradientMatrixSlots.lean`), `gradientCol_lt` (`GradientMatrix.lean`), the five rows
`sum_stageData_mul_gradientMode_one_zero`, `_one_two`, `_zero`, `_zero_two`, `_one_one`
(`GradientModeRows.lean`), `stageCount_eq` (`StageSlots.lean`), `gradientRowStage`,
`gradientCol`, `trapezoidRowWeight` (`GradientPrograms.lean`),
`PDE.Analysis.Approximation.abs_sum_mul_le` (PDEAtlas), `CAS.Analysis.sum_trapezoidFactor`,
`CAS.Analysis.Matrix.sq_sum_abs_le_card_mul_sum_sq` (SymLean) and
`PDE.Analysis.abs_sub_mul_le_of_abs_sub_div_le`
(`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`). The summand of `gradientRowSum` is the
summand of `gradientPartialOf_eq_sum` (`GradientPartialSums.lean`). `GradientTotal.lean`
(`gradientRowSum_eq_sum_gradientPartialOf`, `gradientRowSum_form_le`) compares
`gradientRowSum` with the stored values of the batches and uses `trapezoidRowWeight_of_lt`.
`GradientFinal.lean` (`sum_sum_mul_mul_integral_sum_inner_fderiv_le_stored`) applies the
last theorem with the slot bound `abs_sub_gradientRowStage_slot_le_gradientMode`
(`GradientModeRows.lean`), which is the hypothesis `hslot` with
`δ = gradientSlotError M D r d (gradientWeight M)`. The mass twin of the last theorem is
`integral_inner_sum_le_rowGramOf` (`MassRows.lean`). `two_mul_mul_pi_div_eq` is the general
form of the private lemma `node_eq` of `StageSound.lean`, which is the case `N = 303`.

## What stays open

The slot bound `hslot` is a hypothesis of the statements here. It is a theorem for sound
literals (`abs_sub_gradientRowStage_slot_le_gradientMode`, `GradientModeRows.lean`), and
`GradientFinal.lean` puts the two together. The bound is from above only.
`rowFormFiveConstant 150` is bounded in `GradientRowConstant.lean`, not here. The statements
are for 150 columns, the number of columns of the integer matrices `gradientEntry`. The link
of `two_mul_mul_pi_div_eq` with `node_eq` of `StageSound.lean` is not stated, because that
lemma is private. (4.82) is not proved in this module: it is a theorem with no hypothesis in
`ExactCert/OddMatrix/GradientTest.lean` (`OddMatrix.grad_amplification_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Finset

/-- **The constant of the form with five rows is not negative**, for every `L`: it is a sum
of the numbers `2 μ_l/(4l+3)` with `μ_l ≥ 2` and of absolute values. -/
theorem rowFormFiveConstant_nonneg (L : ℕ) : 0 ≤ rowFormFiveConstant L := by
  rw [rowFormFiveConstant]
  refine add_nonneg (sum_nonneg fun l _ ↦ ?_)
    (sum_nonneg fun l _ ↦ sum_nonneg fun k _ ↦ ?_)
  · have hμ := two_le_angularEigenvalue l
    have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (by linarith) (by linarith)
  · exact add_nonneg (abs_nonneg _) (abs_nonneg _)

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics CAS.Analysis PDE.Analysis Finset
open NavierStokes.SpectralProfile.Eigenpair NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

/-! ### The weights of the rows -/

/-- **The integer weight of a row with `if` in place of `cond`**, for every rule `N` and every
row `a`: `1` at the two ends `a = 0` and `a = N`, `2` inside, `0` past the end. The program in
the usual notation. -/
theorem trapezoidRowWeight_eq (N a : ℕ) :
    trapezoidRowWeight N a =
      if a = 0 then 1 else if a = N then 1 else if a < N then 2 else 0 := by
  rw [trapezoidRowWeight]
  by_cases h0 : a = 0
  · rw [ite_eq_left h0, Nat.beq_eq.mpr h0, Bool.cond_true]
  · rw [ite_eq_right h0, Bool.eq_false_iff.mpr (fun h ↦ h0 (Nat.beq_eq.mp h)), Bool.cond_false]
    by_cases h1 : a = N
    · rw [ite_eq_left h1, Nat.beq_eq.mpr h1, Bool.cond_true]
    · rw [ite_eq_right h1, Bool.eq_false_iff.mpr (fun h ↦ h1 (Nat.beq_eq.mp h)),
        Bool.cond_false]
      by_cases h2 : a < N
      · rw [ite_eq_left h2, Nat.blt_eq.mpr h2, Bool.cond_true]
      · rw [ite_eq_right h2, Bool.eq_false_iff.mpr (fun h ↦ h2 (Nat.blt_eq.mp h)),
          Bool.cond_false]

/-- **Past the last row the integer weight is zero**: `trapezoidRowWeight N a = 0` for every
rule `N` and every row `a > N`. So a batch of rows may run past the row `N`. -/
theorem trapezoidRowWeight_of_lt {N a : ℕ} (h : N < a) : trapezoidRowWeight N a = 0 := by
  have h0 : ¬a = 0 := by omega
  have h1 : ¬a = N := by omega
  have h2 : ¬a < N := by omega
  rw [trapezoidRowWeight_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

/-- **The integer weight of a row is twice the trapezoid factor**, for every rule `N` and
every row `a ≤ N`: the two end rows have the factor `1/2` and the weight `1`, the inner rows
the factor `1` and the weight `2`. -/
theorem trapezoidRowWeight_eq_two_mul_trapezoidFactor {N a : ℕ} (ha : a ≤ N) :
    (trapezoidRowWeight N a : ℝ) = 2 * trapezoidFactor N a := by
  by_cases h0 : a = 0
  · rw [h0, trapezoidRowWeight_eq, ite_eq_left (rfl : (0 : ℕ) = 0), trapezoidFactor_zero]
    norm_num
  · by_cases h1 : a = N
    · have hN0 : ¬N = 0 := by omega
      rw [h1, trapezoidRowWeight_eq, ite_eq_right hN0, ite_eq_left (rfl : N = N),
        trapezoidFactor_self]
      norm_num
    · have hlt : a < N := by omega
      have hpos : 0 < a := by omega
      rw [trapezoidRowWeight_eq, ite_eq_right h0, ite_eq_right h1, ite_eq_left hlt,
        trapezoidFactor_of_pos_of_lt hpos hlt]
      norm_num

/-- **The weight of a row of the trapezoid rule with `N` intervals** on `[0, π/2]` is `π/(4N)`
times the integer weight of the programs, for every `N` and every row `a ≤ N`:
`quarterTrapezoidWeight N a = π/(4N) · trapezoidRowWeight N a`. The weight of the rule is
`π/(2N)` times the trapezoid factor. -/
theorem quarterTrapezoidWeight_eq_trapezoidRowWeight {N a : ℕ} (ha : a ≤ N) :
    quarterTrapezoidWeight N a = Real.pi / (4 * N) * (trapezoidRowWeight N a : ℝ) := by
  rw [quarterTrapezoidWeight, trapezoidRowWeight_eq_two_mul_trapezoidFactor ha]
  ring

/-- **The integer weights of the rows add up to `2N`**, for every rule `N > 0`:
`∑_{a ≤ N} trapezoidRowWeight N a = 2N`. The trapezoid factors add up to `N`
(`CAS.Analysis.sum_trapezoidFactor`). -/
theorem sum_range_trapezoidRowWeight {N : ℕ} (hN : 0 < N) :
    ∑ a ∈ range (N + 1), (trapezoidRowWeight N a : ℝ) = 2 * N := by
  have h : ∀ a ∈ range (N + 1), (trapezoidRowWeight N a : ℝ) = 2 * trapezoidFactor N a :=
    fun a ha ↦ trapezoidRowWeight_eq_two_mul_trapezoidFactor
      (Nat.le_of_lt_succ (mem_range.mp ha))
  rw [sum_congr rfl h, ← mul_sum, sum_trapezoidFactor hN]

/-! ### The sum over the rows -/

/-- The sum over the rows `a ≤ N` of the row weight times the row Gram entry of the two triples. -/
def gradientRowSum (T N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (w r i j : ℕ) : ℤ :=
  ∑ a ∈ range (N + 1), (trapezoidRowWeight N a : ℤ) *
    (rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 0 j k a) (gradientCol T 0) i j +
      2 ^ 20 * rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 1 j k a)
        (gradientCol T 1) i j)

/-- **The real value of the sum over the rows**, for every table, rule and data: the cast of
`gradientRowSum` is the sum over the rows `a ≤ N` of the real row weight times the real row
Gram entry of the first triple plus `2²⁰` times that of the second. The cast is moved inside. -/
theorem gradientRowSum_cast (T N M lit : ℕ) (rad sw : ℕ → ℕ → ℕ) (w r i j : ℕ) :
    ((gradientRowSum T N M lit rad sw w r i j : ℤ) : ℝ) =
      ∑ a ∈ range (N + 1), (trapezoidRowWeight N a : ℝ) *
        ((rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 0 j k a)
            (gradientCol T 0) i j : ℝ) +
          2 ^ 20 * (rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 1 j k a)
            (gradientCol T 1) i j : ℝ)) := by
  rw [gradientRowSum, Int.cast_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

/-- **The sum over the rows of the trapezoid rule of a multiple of a quadratic form plus a
constant.** For `N > 0`, coefficients `c`, numbers `g a i j` at the rows, and numbers `S i j`
that are the sums `∑_{a ≤ N} w_a g a i j` with the integer weights `w = trapezoidRowWeight N`:
`∑_a τ_a (A (κ ∑ᵢⱼ cᵢ cⱼ g a i j) + B E) = π/(4N) (A κ ∑ᵢⱼ cᵢ cⱼ S i j + B (2N E))` with the
weights `τ = quarterTrapezoidWeight N` of the rule. The weight `τ_a` is `π/(4N) w_a`, the sum
over the rows is exchanged with the two sums of the form, and the integer weights add up to
`2N`. -/
theorem sum_quarterTrapezoidWeight_mul_form {n N : ℕ} (hN : 0 < N) (c : Fin n → ℝ)
    (g : ℕ → Fin n → Fin n → ℝ) (S : Fin n → Fin n → ℝ)
    (hS : ∀ i j, S i j = ∑ a ∈ range (N + 1), (trapezoidRowWeight N a : ℝ) * g a i j)
    (A κ B E : ℝ) :
    ∑ a : Fin (N + 1), quarterTrapezoidWeight N a *
        (A * (κ * ∑ i, ∑ j, c i * c j * g a i j) + B * E) =
      Real.pi / (4 * N) * (A * κ * (∑ i, ∑ j, c i * c j * S i j) + B * (2 * N * E)) := by
  have hw : ∀ a ∈ range (N + 1), quarterTrapezoidWeight N a *
      (A * (κ * ∑ i, ∑ j, c i * c j * g a i j) + B * E) =
      Real.pi / (4 * N) * (A * κ) *
          ((trapezoidRowWeight N a : ℝ) * ∑ i, ∑ j, c i * c j * g a i j) +
        Real.pi / (4 * N) * (B * E) * (trapezoidRowWeight N a : ℝ) := fun a ha ↦ by
    rw [quarterTrapezoidWeight_eq_trapezoidRowWeight (Nat.le_of_lt_succ (mem_range.mp ha))]
    ring
  have h1 : ∀ a : ℕ, (trapezoidRowWeight N a : ℝ) * ∑ i, ∑ j, c i * c j * g a i j =
      ∑ i, ∑ j, c i * c j * ((trapezoidRowWeight N a : ℝ) * g a i j) := fun a ↦ by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have h2 : ∀ i j : Fin n, c i * c j * S i j =
      ∑ a ∈ range (N + 1), c i * c j * ((trapezoidRowWeight N a : ℝ) * g a i j) :=
    fun i j ↦ by rw [hS i j, mul_sum]
  have hswap : ∑ a ∈ range (N + 1), (trapezoidRowWeight N a : ℝ) *
      ∑ i, ∑ j, c i * c j * g a i j = ∑ i, ∑ j, c i * c j * S i j :=
    calc ∑ a ∈ range (N + 1), (trapezoidRowWeight N a : ℝ) * ∑ i, ∑ j, c i * c j * g a i j
        = ∑ a ∈ range (N + 1), ∑ i, ∑ j,
            c i * c j * ((trapezoidRowWeight N a : ℝ) * g a i j) :=
          sum_congr rfl fun a _ ↦ h1 a
      _ = ∑ i, ∑ j, ∑ a ∈ range (N + 1),
            c i * c j * ((trapezoidRowWeight N a : ℝ) * g a i j) :=
          sum_comm.trans (sum_congr rfl fun i _ ↦ sum_comm)
      _ = ∑ i, ∑ j, c i * c j * S i j :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ (h2 i j).symm
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ quarterTrapezoidWeight N a *
      (A * (κ * ∑ i, ∑ j, c i * c j * g a i j) + B * E)) (N + 1), sum_congr rfl hw,
    sum_add_distrib, ← mul_sum, ← mul_sum, hswap, sum_range_trapezoidRowWeight hN]
  ring

/-! ### The form at the rows built from the rounded slots -/

/-- The three rows of the entries with a radial derivative that the rounded slots of the
first stages `R t j k` give for the coefficients `c` on the scale `σ`: with the combined
rounded slots `v_tk(l) = ∑ⱼ cⱼ massRounded (R t j k) l`, the rows `-(2¹¹/(4σ)) v₀₀`,
`-(2¹⁸/σ)/μ_l · v₁₁` and `-(2¹¹/(4σ)) v₀₂`. -/
def roundedRadialRows {n : ℕ} (σ : ℝ) (c : Fin n → ℝ) (R : ℕ → ℕ → ℕ → ℕ) :
    Fin 3 → Fin 150 → ℝ :=
  ![fun l ↦ -(2 ^ 11 / (4 * σ)) * ∑ j, c j * (massRounded (R 0 j 0) l : ℝ),
    fun l ↦ -(2 ^ 18 / σ) / angularEigenvalue l * ∑ j, c j * (massRounded (R 1 j 1) l : ℝ),
    fun l ↦ -(2 ^ 11 / (4 * σ)) * ∑ j, c j * (massRounded (R 0 j 2) l : ℝ)]

/-- The three rows of the entries with `1/r` that the rounded slots of the first stages
`R t j k` give for the coefficients `c` on the scale `σ`: the rows `(2¹⁰/σ) v₁₀` and
`(2¹⁰/σ) v₁₂` of the combined rounded slots, and a given row `q₁` in the middle. The form
with five rows does not use the middle row. -/
def roundedQuotientRows {n : ℕ} (σ : ℝ) (c : Fin n → ℝ) (R : ℕ → ℕ → ℕ → ℕ)
    (q₁ : Fin 150 → ℝ) : Fin 3 → Fin 150 → ℝ :=
  ![fun l ↦ 2 ^ 10 / σ * ∑ j, c j * (massRounded (R 1 j 0) l : ℝ), q₁,
    fun l ↦ 2 ^ 10 / σ * ∑ j, c j * (massRounded (R 1 j 2) l : ℝ)]

/-- **The form with five rows at the rows built from the rounded slots is below the form of
the two row Gram matrices.** Let `T` pass `oddReciprocalCheck 195 302`. For all rows
`R t j k`, coefficients `c`, every scale `σ` and every middle row `q₁`,
`rowFormFive (roundedRadialRows σ c R) (roundedQuotientRows σ c R q₁) ≤ 1/(2¹⁹⁵ σ²) ∑ᵢⱼ cᵢ cⱼ
(rowGramOf (R 0) (gradientCol T 0) i j + 2²⁰ rowGramOf (R 1) (gradientCol T 1) i j)`. It is
`rowFormFive_le_rowGramOf` for the matrices `gradientEntry T` and their packed columns, with
the constants `2²¹³`, `2¹⁹⁵`, `2²¹¹`, `2²⁰`. -/
theorem rowFormFive_le_gradientRowGram {n T : ℕ} (hT : oddReciprocalCheck 195 302 T = true)
    (σ : ℝ) (R : ℕ → ℕ → ℕ → ℕ) (c : Fin n → ℝ) (q₁ : Fin 150 → ℝ) :
    rowFormFive (roundedRadialRows σ c R) (roundedQuotientRows σ c R q₁) ≤
      1 / (2 ^ 195 * σ ^ 2) * ∑ i, ∑ j, c i * c j *
        ((rowGramOf (R 0) (gradientCol T 0) i j : ℝ) +
          2 ^ 20 * (rowGramOf (R 1) (gradientCol T 1) i j : ℝ)) := by
  have hκ₁ : (2 ^ 10 / σ) ^ 2 / 2 ^ 195 = 2 ^ 20 * ((-(2 ^ 11 / (4 * σ))) ^ 2 / 2 ^ 213) := by
    ring
  have hκ₂ : (-(2 ^ 18 / σ)) ^ 2 / 2 ^ 211 =
      2 ^ 20 * ((-(2 ^ 11 / (4 * σ))) ^ 2 / 2 ^ 213) := by
    ring
  have key := rowFormFive_le_rowGramOf (by positivity : (0 : ℝ) < 2 ^ 213)
    (by positivity : (0 : ℝ) < 2 ^ 195) (by positivity : (0 : ℝ) < 2 ^ 211) hκ₁ hκ₂
    (Mcol := gradientCol T) (M := gradientEntry T) (fun t _ k _ l' _ ↦ gradientCol_lt T t k l')
    (signedSlot_gradientCol T) (natAbs_gradientEntry_le T)
    (gradientEntry_zero_zero_form_le T) (gradientEntry_zero_one_form_nonneg T)
    (gradientEntry_zero_two_form_le T) (gradientEntry_one_zero_form_le T)
    (gradientEntry_one_one_form_le T) (gradientEntry_one_two_form_le hT) R c
    (roundedRadialRows σ c R) (roundedQuotientRows σ c R q₁) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact key.trans_eq (by ring)

/-! ### From a program row to an exact row -/

/-- **The step for the rows `A` and `C`.** Let `s > 0`. If a program row `y` is `X / 2¹⁰` for
a column sum `X` and `y` is within `δ` of `m / K`, then the quotient row `X / s` is within
`(2¹⁷/s) δ` of `2¹⁰/(s K) · m`. The factor is `2¹⁰/s`. -/
theorem abs_sub_mul_le_of_quotientRow {s X y m K δ : ℝ} (hs : 0 < s) (hy : y = X / 2 ^ 10)
    (h : |y - m / K| ≤ δ) : |1 / s * X - 2 ^ 10 / (s * K) * m| ≤ 2 ^ 17 / s * δ := by
  have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hy' : y = s / 2 ^ 10 * (1 / s * X) := by
    rw [hy]
    linear_combination (-(X / 2 ^ 10)) * hs1
  have hpos : (0 : ℝ) < 2 ^ 10 / s := div_pos (by norm_num) hs
  have hg : |2 ^ 10 / s| ≤ 2 ^ 17 / s := by
    rw [abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (by norm_num) hs.le
  exact abs_sub_mul_le_of_abs_sub_div_le (g := 2 ^ 10 / s) hy' (by linear_combination hs1)
    (by ring) hg h

/-- **The step for the two flow rows.** Let `s > 0`. If a program row `y` is `-(4s/2¹¹) x`
and `y` is within `δ` of `m / K`, then `x` is within `(2¹⁷/s) δ` of `-(2¹¹/(4 s K)) m`. The
factor is `2¹¹/(4s) = 2⁹/s`. -/
theorem abs_sub_mul_le_of_flowRow {s x y m K δ : ℝ} (hs : 0 < s)
    (hy : y = -(4 * s / 2 ^ 11) * x) (h : |y - m / K| ≤ δ) :
    |x - -(2 ^ 11 / (4 * (s * K))) * m| ≤ 2 ^ 17 / s * δ := by
  have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have e : (2 : ℝ) ^ 11 / (4 * s) = 2 ^ 9 / s := by ring
  have hpos : (0 : ℝ) < 2 ^ 9 / s := div_pos (by norm_num) hs
  have hg : |-(2 ^ 11 / (4 * s))| ≤ 2 ^ 17 / s := by
    rw [abs_neg, e, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (by norm_num) hs.le
  exact abs_sub_mul_le_of_abs_sub_div_le (g := -(2 ^ 11 / (4 * s))) hy
    (by linear_combination hs1) (by ring) hg h

/-- **The step for the slope row.** Let `s > 0` and `μ ≥ 2`. If a program row `y` is
`-(μ s/2¹⁸) x` and `y` is within `δ` of `m / K`, then `x` is within `(2¹⁷/s) δ` of
`-(2¹⁸/(s K))/μ · m`. The factor is `2¹⁸/(μ s) ≤ 2¹⁷/s`. -/
theorem abs_sub_mul_le_of_slopeRow {s μ x y m K δ : ℝ} (hs : 0 < s) (hμ : 2 ≤ μ)
    (hy : y = -(μ * s / 2 ^ 18) * x) (h : |y - m / K| ≤ δ) :
    |x - -(2 ^ 18 / (s * K)) / μ * m| ≤ 2 ^ 17 / s * δ := by
  have hμ0 : 0 < μ := by linarith
  have hs1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hμ1 : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ0.ne'
  have h17 : (0 : ℝ) < 2 ^ 17 / s := div_pos (by norm_num) hs
  have e : -(2 ^ 18 / s) / μ = -(2 ^ 17 / s * 2 / μ) := by ring
  have hpos : (0 : ℝ) < 2 ^ 17 / s * 2 / μ := div_pos (mul_pos h17 (by norm_num)) hμ0
  have hg : |-(2 ^ 18 / s) / μ| ≤ 2 ^ 17 / s := by
    rw [e, abs_neg, abs_of_pos hpos, div_le_iff₀ hμ0]
    exact mul_le_mul_of_nonneg_left hμ h17.le
  exact abs_sub_mul_le_of_abs_sub_div_le (g := -(2 ^ 18 / s) / μ) hy
    (by linear_combination (μ * μ⁻¹) * hs1 + hμ1) (by ring) hg h

/-- **The row `a` of the trapezoid rule with `N` intervals is the node `2a` of the rule
`2N`**: `(2a) π/(2 (2N)) = a π/(2N)`. -/
theorem two_mul_mul_pi_div_eq (N a : ℕ) :
    ((2 * a : ℕ) : ℝ) * Real.pi / (2 * ((2 * N : ℕ) : ℝ)) =
      (a : ℝ) * Real.pi / (2 * (N : ℝ)) := by
  push_cast
  ring

/-! ### The five exact rows of a field from the slot bound -/

/-- **A quotient row from the rounded slot.** For a field with a positive scale `s`, every
rule `N`, row `a` and column `l`, let `k` be a component whose quotient row is the column sum
over `s` (the radial component `k = 0` and the swirl `k = 2`, by definition), and `c` a row of
triple `1` whose exact slot at the node `2a` of the rule `2N` is the column sum over `2¹⁰`
(`sum_stageData_mul_gradientMode_one_zero` for `c = 0`, `sum_stageData_mul_gradientMode_one_two`
for `c = 2`). If that exact slot is within `δ` of `m / K`, then `gradQuotientRow k l (a π/(2N))`
is within `(2¹⁷/s) δ` of `2¹⁰/(s K) · m`. -/
theorem abs_gradQuotientRow_sub_le {M : ℕ} {B : CandidateCoefficients M 150} {D w : ℕ}
    {rad sw : ℕ → ℕ} (hs : 0 < B.scale) (N a : ℕ) {c : ℕ} {k : Fin 3} (l : Fin 150)
    (hsum : ∑ i ∈ range (stageCount M c), (signedSlot w l (stageData w M rad sw c i) : ℝ) *
        gradientMode (2 * N) M (2 * a) 1 c i =
      2 ^ D * (B.columnValue k l (((2 * a : ℕ) : ℝ) * Real.pi / (2 * ((2 * N : ℕ) : ℝ))) /
        2 ^ 10))
    (hq : B.gradQuotientRow k l (a * Real.pi / (2 * N)) =
      1 / B.scale * B.columnValue k l (a * Real.pi / (2 * N))) {m K δ : ℝ}
    (h : |(∑ i : Fin (stageCount M c), (signedSlot w l (stageData w M rad sw c i) : ℝ) *
        gradientMode (2 * N) M (2 * a) 1 c i) / 2 ^ D - m / K| ≤ δ) :
    |B.gradQuotientRow k l (a * Real.pi / (2 * N)) - 2 ^ 10 / (B.scale * K) * m| ≤
      2 ^ 17 / B.scale * δ := by
  have hy : (∑ i : Fin (stageCount M c), (signedSlot w l (stageData w M rad sw c i) : ℝ) *
      gradientMode (2 * N) M (2 * a) 1 c i) / 2 ^ D =
      B.columnValue k l (a * Real.pi / (2 * N)) / 2 ^ 10 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (signedSlot w l (stageData w M rad sw c i) : ℝ) *
        gradientMode (2 * N) M (2 * a) 1 c i) (stageCount M c), hsum, two_mul_mul_pi_div_eq N a,
      mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ D ≠ 0)]
  rw [hq]
  exact abs_sub_mul_le_of_quotientRow hs hy h

/-- **A radial row with a flow row from the rounded slot.** For a field with a positive scale
`s`, every rule `N`, row `a` and column `l`, let `k` be a component and `c` a row of triple `0`
whose exact slot at the node `2a` of the rule `2N` is `-(4s/2¹¹)` times the radial row of `k`
(`sum_stageData_mul_gradientMode_zero` for the radial component, `k = 0` and `c = 0`, with
`stageCount M 0 = 2M` terms; `sum_stageData_mul_gradientMode_zero_two` for the swirl, `k = 2`
and `c = 2`, with `stageCount M 2 = M` terms). If that exact slot is within `δ` of `m / K`,
then `gradRadialRow k l (a π/(2N))` is within `(2¹⁷/s) δ` of `-(2¹¹/(4 s K)) m`. -/
theorem abs_gradRadialRow_sub_le {M : ℕ} {B : CandidateCoefficients M 150} {D w : ℕ}
    {rad sw : ℕ → ℕ} (hs : 0 < B.scale) (N a : ℕ) {c : ℕ} {k : Fin 3} (l : Fin 150)
    (hsum : ∑ i ∈ range (stageCount M c), (signedSlot w l (stageData w M rad sw c i) : ℝ) *
        gradientMode (2 * N) M (2 * a) 0 c i =
      2 ^ D * (-(4 * B.scale / 2 ^ 11) *
        B.gradRadialRow k l (((2 * a : ℕ) : ℝ) * Real.pi / (2 * ((2 * N : ℕ) : ℝ)))))
    {m K δ : ℝ}
    (h : |(∑ i : Fin (stageCount M c), (signedSlot w l (stageData w M rad sw c i) : ℝ) *
        gradientMode (2 * N) M (2 * a) 0 c i) / 2 ^ D - m / K| ≤ δ) :
    |B.gradRadialRow k l (a * Real.pi / (2 * N)) - -(2 ^ 11 / (4 * (B.scale * K))) * m| ≤
      2 ^ 17 / B.scale * δ := by
  have hy : (∑ i : Fin (stageCount M c), (signedSlot w l (stageData w M rad sw c i) : ℝ) *
      gradientMode (2 * N) M (2 * a) 0 c i) / 2 ^ D =
      -(4 * B.scale / 2 ^ 11) * B.gradRadialRow k l (a * Real.pi / (2 * N)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (signedSlot w l (stageData w M rad sw c i) : ℝ) *
        gradientMode (2 * N) M (2 * a) 0 c i) (stageCount M c), hsum, two_mul_mul_pi_div_eq N a,
      mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ D ≠ 0)]
  exact abs_sub_mul_le_of_flowRow hs hy h

/-- **The radial row of the polar component from the rounded slot.** For a field with
`FieldRows` and a positive scale `s`, every rule `N`, row `a` and column `l`: if the exact
slot of the slope row of triple `1` at the node `2a` of the rule `2N` is within `δ` of
`m / K`, then `gradRadialRow 1 l (a π/(2N))` is within `(2¹⁷/s) δ` of `-(2¹⁸/(s K))/μ_l · m`.
The exact slot is `-(μ_l s/2¹⁸)` times the row (`sum_stageData_mul_gradientMode_one_one`), and
`μ_l ≥ 2`. -/
theorem abs_gradRadialRow_one_sub_le {M : ℕ} {B : CandidateCoefficients M 150} {D w d : ℕ}
    {rad sw : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hs : 0 < B.scale) (N a : ℕ)
    (l : Fin 150) {m K δ : ℝ}
    (h : |(∑ k : Fin (stageCount M 1), (signedSlot w l (stageData w M rad sw 1 k) : ℝ) *
        gradientMode (2 * N) M (2 * a) 1 1 k) / 2 ^ D - m / K| ≤ δ) :
    |B.gradRadialRow 1 l (a * Real.pi / (2 * N)) -
        -(2 ^ 18 / (B.scale * K)) / angularEigenvalue l * m| ≤ 2 ^ 17 / B.scale * δ := by
  have hcount : stageCount M 1 = 2 * M := by
    rw [stageCount_eq, ite_eq_right (by decide : ¬(1 : ℕ) = 2)]
  have hy : (∑ k : Fin (stageCount M 1), (signedSlot w l (stageData w M rad sw 1 k) : ℝ) *
      gradientMode (2 * N) M (2 * a) 1 1 k) / 2 ^ D =
      -(angularEigenvalue l * B.scale / 2 ^ 18) *
        B.gradRadialRow 1 l (a * Real.pi / (2 * N)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w M rad sw 1 k) : ℝ) *
        gradientMode (2 * N) M (2 * a) 1 1 k) (stageCount M 1), hcount,
      sum_stageData_mul_gradientMode_one_one hB hs.ne' (by decide : (1 : ℕ) ≠ 2) (2 * N)
        (2 * a) l,
      two_mul_mul_pi_div_eq N a, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ D ≠ 0)]
  exact abs_sub_mul_le_of_slopeRow hs (two_le_angularEigenvalue l) hy h

/-! ### The form at the difference of the exact and the rounded rows -/

/-- **The form with five rows at the difference of the exact combined rows and the rows
built from the rounded slots**, at one row of the rule. Let `F j` be fields of one scale
`s > 0` with data rows `FieldRows`, `a` a row of the rule with `N` intervals and `δ ≥ 0`. Let
every exact slot of the five rows `(t, c)` that the form uses, `(0, 0)`, `(0, 2)`, `(1, 0)`,
`(1, 1)`, `(1, 2)`, at the node `2a` of the rule `2N` be within `δ` of the rounded slot of
`gradientRowStage` over `2^(D-r)` (the hypothesis `hslot`). Then for every `c` the form with
five rows at the difference of the exact combined rows `∑ⱼ cⱼ gradRadialRow`,
`∑ⱼ cⱼ gradQuotientRow` at `a π/(2N)` and the rows `roundedRadialRows`, `roundedQuotientRows`
on the scale `s · 2^(D-r)`, with the exact middle row, is at most
`rowFormFiveConstant 150 · (2¹⁷ δ/s)² · n ∑ⱼ cⱼ²`. Every entry of the difference is at most
`(2¹⁷/s) δ ∑ⱼ |cⱼ|` in absolute value. -/
theorem rowFormFive_sub_roundedRows_le {M n : ℕ} (F : Fin n → CandidateCoefficients M 150)
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ}
    (hrows : ∀ j, FieldRows (F j) D w d (rad j) (sw j)) (lit a : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hslot : ∀ t c : ℕ, (t = 0 ∧ (c = 0 ∨ c = 2)) ∨ (t = 1 ∧ c < 3) →
      ∀ (j : Fin n) (l : Fin 150),
        |(∑ k : Fin (stageCount M c),
              (signedSlot w l (stageData w M (rad j) (sw j) c k) : ℝ) *
                gradientMode (2 * N) M (2 * a) t c k) / 2 ^ D -
            (massRounded (gradientRowStage w r N M lit rad sw t j c a) l : ℝ) / 2 ^ (D - r)| ≤
          δ)
    (c : Fin n → ℝ) :
    rowFormFive
        ((fun k l ↦ ∑ j, c j * (F j).gradRadialRow k l (a * Real.pi / (2 * N))) -
          roundedRadialRows (s * 2 ^ (D - r)) c
            (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a))
        ((fun k l ↦ ∑ j, c j * (F j).gradQuotientRow k l (a * Real.pi / (2 * N))) -
          roundedQuotientRows (s * 2 ^ (D - r)) c
            (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a)
            (fun l ↦ ∑ j, c j * (F j).gradQuotientRow 1 l (a * Real.pi / (2 * N)))) ≤
      rowFormFiveConstant 150 * ((2 ^ 17 / s * δ) ^ 2 * (n * ∑ j, c j ^ 2)) := by
  have hsj : ∀ j, 0 < (F j).scale := fun j ↦ by
    rw [hF j]
    exact hs
  have h17 : (0 : ℝ) < 2 ^ 17 / s := div_pos (by norm_num) hs
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (∑ j, |c j|) * (2 ^ 17 / s * δ) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg (sum_nonneg fun j _ ↦ abs_nonneg (c j)) (mul_nonneg h17.le hδ)
  -- the error of a combination of rows from the error of the row of each field
  have hcomb : ∀ (x m : Fin n → ℝ) (ρ : ℝ), (∀ j, |x j - ρ * m j| ≤ 2 ^ 17 / s * δ) →
      |(∑ j, c j * x j) - ρ * ∑ j, c j * m j| ≤ ε := fun x m ρ h ↦ by
    have e : (∑ j, c j * x j) - ρ * ∑ j, c j * m j = ∑ j, c j * (x j - ρ * m j) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [e, hε]
    exact PDE.Analysis.Approximation.abs_sum_mul_le univ c (fun j ↦ x j - ρ * m j)
      fun j _ ↦ h j
  -- the three rows of the entries with a radial derivative
  have h0 : ∀ l : Fin 150,
      |(∑ j, c j * (F j).gradRadialRow 0 l (a * Real.pi / (2 * N))) -
        -(2 ^ 11 / (4 * (s * 2 ^ (D - r)))) * ∑ j, c j *
          (massRounded (gradientRowStage w r N M lit rad sw 0 j 0 a) l : ℝ)| ≤ ε := fun l ↦
    hcomb _ _ _ fun j ↦ by
      have h := abs_gradRadialRow_sub_le (hsj j) N a (c := 0) (k := 0) l
        (sum_stageData_mul_gradientMode_zero (hrows j) (hsj j).ne' (by decide : (0 : ℕ) ≠ 2)
          (2 * N) (2 * a) l)
        (hslot 0 0 (Or.inl ⟨rfl, Or.inl rfl⟩) j l)
      rw [hF j] at h
      exact h
  have h1 : ∀ l : Fin 150,
      |(∑ j, c j * (F j).gradRadialRow 1 l (a * Real.pi / (2 * N))) -
        -(2 ^ 18 / (s * 2 ^ (D - r))) / angularEigenvalue l * ∑ j, c j *
          (massRounded (gradientRowStage w r N M lit rad sw 1 j 1 a) l : ℝ)| ≤ ε := fun l ↦
    hcomb _ _ _ fun j ↦ by
      have h := abs_gradRadialRow_one_sub_le (hrows j) (hsj j) N a l
        (hslot 1 1 (Or.inr ⟨rfl, by omega⟩) j l)
      rw [hF j] at h
      exact h
  have h2 : ∀ l : Fin 150,
      |(∑ j, c j * (F j).gradRadialRow 2 l (a * Real.pi / (2 * N))) -
        -(2 ^ 11 / (4 * (s * 2 ^ (D - r)))) * ∑ j, c j *
          (massRounded (gradientRowStage w r N M lit rad sw 0 j 2 a) l : ℝ)| ≤ ε := fun l ↦
    hcomb _ _ _ fun j ↦ by
      have h := abs_gradRadialRow_sub_le (hsj j) N a (c := 2) (k := 2) l
        (sum_stageData_mul_gradientMode_zero_two (hrows j) (hsj j).ne' (2 * N) (2 * a) l)
        (hslot 0 2 (Or.inl ⟨rfl, Or.inr rfl⟩) j l)
      rw [hF j] at h
      exact h
  -- the three rows of the entries with `1/r`; the middle one is exact
  have g0 : ∀ l : Fin 150,
      |(∑ j, c j * (F j).gradQuotientRow 0 l (a * Real.pi / (2 * N))) -
        2 ^ 10 / (s * 2 ^ (D - r)) * ∑ j, c j *
          (massRounded (gradientRowStage w r N M lit rad sw 1 j 0 a) l : ℝ)| ≤ ε := fun l ↦
    hcomb _ _ _ fun j ↦ by
      have h := abs_gradQuotientRow_sub_le (hsj j) N a l
        (sum_stageData_mul_gradientMode_one_zero (hrows j) (2 * N) (2 * a) l) rfl
        (hslot 1 0 (Or.inr ⟨rfl, by omega⟩) j l)
      rw [hF j] at h
      exact h
  have g1 : ∀ l : Fin 150,
      |(∑ j, c j * (F j).gradQuotientRow 1 l (a * Real.pi / (2 * N))) -
        ∑ j, c j * (F j).gradQuotientRow 1 l (a * Real.pi / (2 * N))| ≤ ε := fun l ↦ by
    rw [sub_self, abs_zero]
    exact hε0
  have g2 : ∀ l : Fin 150,
      |(∑ j, c j * (F j).gradQuotientRow 2 l (a * Real.pi / (2 * N))) -
        2 ^ 10 / (s * 2 ^ (D - r)) * ∑ j, c j *
          (massRounded (gradientRowStage w r N M lit rad sw 1 j 2 a) l : ℝ)| ≤ ε := fun l ↦
    hcomb _ _ _ fun j ↦ by
      have h := abs_gradQuotientRow_sub_le (hsj j) N a l
        (sum_stageData_mul_gradientMode_one_two (hrows j) (2 * N) (2 * a) l) rfl
        (hslot 1 2 (Or.inr ⟨rfl, by omega⟩) j l)
      rw [hF j] at h
      exact h
  have he : ∀ (k : Fin 3) (l : Fin 150),
      |((fun k l ↦ ∑ j, c j * (F j).gradRadialRow k l (a * Real.pi / (2 * N))) -
        roundedRadialRows (s * 2 ^ (D - r)) c
          (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a)) k l| ≤ ε := by
    intro k l
    fin_cases k
    exacts [h0 l, h1 l, h2 l]
  have hf : ∀ (k : Fin 3) (l : Fin 150),
      |((fun k l ↦ ∑ j, c j * (F j).gradQuotientRow k l (a * Real.pi / (2 * N))) -
        roundedQuotientRows (s * 2 ^ (D - r)) c
          (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a)
          (fun l ↦ ∑ j, c j * (F j).gradQuotientRow 1 l (a * Real.pi / (2 * N)))) k l| ≤
        ε := by
    intro k l
    fin_cases k
    exacts [g0 l, g1 l, g2 l]
  refine (rowFormFive_le_of_abs_le _ _ he hf).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (rowFormFiveConstant_nonneg 150)
  calc ε ^ 2 = (2 ^ 17 / s * δ) ^ 2 * (∑ j, |c j|) ^ 2 := by rw [hε]; ring
    _ ≤ (2 ^ 17 / s * δ) ^ 2 * (n * ∑ j, c j ^ 2) := by
      have hcard := CAS.Analysis.Matrix.sq_sum_abs_le_card_mul_sum_sq c
      rw [Fintype.card_fin] at hcard
      exact mul_le_mul_of_nonneg_left hcard (sq_nonneg _)

/-! ### The theorem -/

/-- **The gradient form of a family of stored odd fields from the sum of the row Gram
matrices of the gradient programs.** Let `F j` be `n` stored odd fields with `M` radial modes
and 150 columns, of one scale `s > 0`, with data rows `FieldRows` on the grid `2^-D`. Let `N`
be a rule with `2M + 6 < 2N` and `T` a table that passes `oddReciprocalCheck 195 302`. Let
`hslot` hold: at every row `a ≤ N`, for the five rows `(t, c)` that the form uses, `(0, 0)`,
`(0, 2)`, `(1, 0)`, `(1, 1)`, `(1, 2)`, every field and every column, the exact slot
`(∑ₖ slot_l(data k) · gradientMode (2N) M (2a) t c k) / 2^D` is within `δ` of the rounded slot
of `gradientRowStage` over `2^(D-r)`. Then for every `c` and every `η > 0`

`∑ᵢⱼ cᵢ cⱼ ∫ ∑ₖ ⟨∂ₖ v_i, ∂ₖ v_j⟩ ≤ 4π s³ · π/(4N) · ((1+η)/(2¹⁹⁵ (s 2^(D-r))²) ·
∑ᵢⱼ cᵢ cⱼ gradientRowSum i j + (1+1/η) · 2N · rowFormFiveConstant 150 · (2¹⁷ δ/s)² · n ∑ⱼ cⱼ²)`

with the velocities `v_j` of the fields. So the integers `gradientRowSum`, which the kernel
programs add up, give a matrix above the Gram matrix of the gradients in the order of
quadratic forms, as (4.82) of arXiv:2509.25116v3 needs. The slot bound is a hypothesis here
(for sound literals it is `abs_sub_gradientRowStage_slot_le_gradientMode`), and the bound is
from above only. The proof is the assembly
`sum_sum_mul_mul_integral_sum_inner_fderiv_le_of_rows` at the rows built from the rounded
slots, with `rowFormFive_le_gradientRowGram` for the form at these rows,
`rowFormFive_sub_roundedRows_le` for the form at the difference and
`sum_quarterTrapezoidWeight_mul_form` for the sum over the rows. For `n = 0` both sides are
zero. -/
theorem sum_sum_mul_mul_integral_sum_inner_fderiv_le_gradientRowGram {M n : ℕ}
    (F : Fin n → CandidateCoefficients M 150) {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s)
    {N : ℕ} (hN : 2 * M + 3 + 3 < 2 * N)
    {T : ℕ} (hT : oddReciprocalCheck 195 302 T = true)
    {D w r d : ℕ} {rad sw : ℕ → ℕ → ℕ} (hrows : ∀ j, FieldRows (F j) D w d (rad j) (sw j))
    (lit : ℕ) {δ : ℝ}
    (hslot : ∀ a : ℕ, a ≤ N → ∀ t c : ℕ, (t = 0 ∧ (c = 0 ∨ c = 2)) ∨ (t = 1 ∧ c < 3) →
      ∀ (j : Fin n) (l : Fin 150),
        |(∑ k : Fin (stageCount M c),
              (signedSlot w l (stageData w M (rad j) (sw j) c k) : ℝ) *
                gradientMode (2 * N) M (2 * a) t c k) / 2 ^ D -
            (massRounded (gradientRowStage w r N M lit rad sw t j c a) l : ℝ) / 2 ^ (D - r)| ≤ δ)
    (c : Fin n → ℝ) {η : ℝ} (hη : 0 < η) :
    ∑ i, ∑ j, c i * c j * ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ (F i).cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ (F j).cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      4 * Real.pi * s ^ 3 * (Real.pi / (4 * N)) *
        ((1 + η) * (1 / (2 ^ 195 * (s * 2 ^ (D - r)) ^ 2)) *
            ∑ i, ∑ j, c i * c j * ((gradientRowSum T N M lit rad sw w r i j : ℤ) : ℝ) +
          (1 + 1 / η) * (2 * N * (rowFormFiveConstant 150 *
            ((2 ^ 17 / s * δ) ^ 2 * (n * ∑ j, c j ^ 2))))) := by
  have hN0 : 0 < N := by omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hδ : 0 ≤ δ := (abs_nonneg _).trans
    (hslot 0 (Nat.zero_le N) 1 0 (Or.inr ⟨rfl, by omega⟩) ⟨0, hn⟩ ⟨0, by omega⟩)
  have key := CandidateCoefficients.sum_sum_mul_mul_integral_sum_inner_fderiv_le_of_rows F hs
    hF hN c hη
    (fun a ↦ roundedRadialRows (s * 2 ^ (D - r)) c
      (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a))
    (fun a ↦ roundedQuotientRows (s * 2 ^ (D - r)) c
      (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a)
      (fun l ↦ ∑ j, c j * (F j).gradQuotientRow 1 l ((a : ℕ) * Real.pi / (2 * N))))
    (fun a ↦ 1 / (2 ^ 195 * (s * 2 ^ (D - r)) ^ 2) * ∑ i, ∑ j, c i * c j *
      ((rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 0 j k a)
          (gradientCol T 0) i j : ℝ) +
        2 ^ 20 * (rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 1 j k a)
          (gradientCol T 1) i j : ℝ)))
    (fun _ ↦ rowFormFiveConstant 150 * ((2 ^ 17 / s * δ) ^ 2 * (n * ∑ j, c j ^ 2)))
    (fun a ↦ rowFormFive_le_gradientRowGram hT (s * 2 ^ (D - r))
      (fun t j k ↦ gradientRowStage w r N M lit rad sw t j k a) c _)
    (fun a ↦ rowFormFive_sub_roundedRows_le F hs hF hrows lit a hδ
      (hslot a (Nat.le_of_lt_succ a.isLt)) c)
  refine key.trans (le_of_eq ?_)
  rw [sum_quarterTrapezoidWeight_mul_form hN0 c
    (fun a i j ↦ (rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 0 j k a)
        (gradientCol T 0) i j : ℝ) +
      2 ^ 20 * (rowGramOf (fun j k ↦ gradientRowStage w r N M lit rad sw 1 j k a)
        (gradientCol T 1) i j : ℝ))
    (fun i j ↦ ((gradientRowSum T N M lit rad sw w r i j : ℤ) : ℝ))
    (fun i j ↦ gradientRowSum_cast T N M lit rad sw w r i j)]
  ring

end NavierStokes.Nonuniqueness.Exact.OddFields
