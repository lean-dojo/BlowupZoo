/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddQGram.Bound
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.AuxiliaryData
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSums
public import CAS.Analysis.Matrix.QuadraticFormBounds

/-!
# The mass of the combination `∑ c⁰_j q_j` of Step 7, from the enclosure of `GQ`

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
pp. 39 and 43) is a field known through tables less the combination `S = ∑_j c⁰_j q_j` of the
25 fields `q_j = Q ψ̄_j / λ̄_j`, with the stored centres `c⁰_j` of the source coefficients.
Expanding the square needs `‖S‖² = c⁰ᵀ GQ c⁰`. How large is it at most?

## The idea

Every entry of `GQ` is within `2.5·10⁻⁷` of a rational number that the kernel computed from the
node family of the odd sector (`November.abs_gramQOdd_sub_total_le`). So the form at `c⁰` is at
most the form of the rational matrix plus `2.5·10⁻⁷ (∑_j |c⁰_j|)²`, and the kernel adds the
625 rational terms. The form of the rational matrix is `148.353038…` and `∑_j |c⁰_j|` is
`69.9368…`, so the radius costs `1.22·10⁻³`.

## Main results

All for one example, the November data.

* `centerGramBound`: the rational bound, the form of the rational matrix at the centres plus
  the term of the radius.
* `centerGramBound_le`: it is at most `148.3543`, a kernel check.
* `dotProduct_gramQOdd_mulVec_centerC_le`: `c⁰ᵀ GQ c⁰ ≤ 148.3543`. No hypothesis.

## Relations

`November.gramQOdd` (`Exact/Candidates/OddGram.lean`), `November.abs_gramQOdd_sub_total_le`
(`../OddQGram/Bound.lean`), `Forcing.totalGramQ` (`Exact/Forcing/SectorQRule.lean`),
`OddMatrix.centerC` (`../OddMatrix/AuxiliaryData.lean`),
`PDE.Analysis.abs_sum_sum_mul_mul_le_of_abs_le` (staged,
`Upstream/PDEAtlas/Analysis/Scalar/WeightedSums.lean`), SymLean's
`CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec`. The bound is the third number of
the expansion `PDE.Analysis.integral_norm_sq_sub_sum_smul` (staged) in the bound of the
residual of the solve.

## What stays open

The float value of `c⁰ᵀ GQ c⁰` is `148.35304`; the bound is above it by `1.3·10⁻³`, which is
the radius of the enclosure of `GQ` times `(∑ |c⁰_j|)²`. A smaller radius of `GQ` would lower
it.
-/

@[expose] public section

-- the kernel check of the sum of 625 rational terms (`centerGramBound_le`) is evaluated in
-- this thread, before the theorem that uses it
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open Finset Matrix CAS.Analysis.Matrix
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.November NavierStokes.Nonuniqueness.Exact.OddMatrix

/-- **The rational bound of `c⁰ᵀ GQ c⁰`**: the form at the stored centres `c⁰` of the rational
matrix read from the total of the node family of the odd sector, plus the radius `2.5·10⁻⁷` of
the enclosure of `GQ` times `(∑_j |c⁰_j|)²`. -/
def centerGramBound : ℚ :=
  ∑ i : Fin 25, ∑ j : Fin 25, totalGramQ oddK6Lam oddQTotalLit i j * centerC i * centerC j +
    25 / 10 ^ 8 * (∑ i : Fin 25, |centerC i|) ^ 2

/-- The rational bound is at most `148.3543`: a kernel check of the stored centres and of the
total of the node family. Its value is `148.354261…`. -/
theorem centerGramBound_le : centerGramBound ≤ 1483543 / 10 ^ 4 := by
  cega

/-- **`c⁰ᵀ GQ c⁰ ≤ 148.3543`** for the stored centres `c⁰` of the source coefficients of Step 7
and the Gram matrix `GQ` of the fields `q_j = Q ψ̄_j / λ̄_j`, with no hypothesis. This is the
squared `L²` norm of `∑_j c⁰_j q_j` (`PDE.Analysis.integral_norm_sq_sum_smul`). Every entry of
`GQ` is within `2.5·10⁻⁷` of a rational entry (`November.abs_gramQOdd_sub_total_le`), so the
double sum of the differences of the entries against `c⁰_i c⁰_j` is at most
`2.5·10⁻⁷ (∑_j |c⁰_j|)²` (`PDE.Analysis.abs_sum_sum_mul_mul_le_of_abs_le`), and the form is at
most `centerGramBound`. -/
theorem dotProduct_gramQOdd_mulVec_centerC_le :
    (fun j ↦ ((centerC j : ℚ) : ℝ)) ⬝ᵥ gramQOdd *ᵥ (fun j ↦ ((centerC j : ℚ) : ℝ)) ≤
      1483543 / 10 ^ 4 := by
  -- the double sum of the differences of the entries
  have hD : ∑ i : Fin 25, ∑ j : Fin 25, ((centerC i : ℚ) : ℝ) * ((centerC j : ℚ) : ℝ) *
        (gramQOdd i j - (totalGramQ oddK6Lam oddQTotalLit i j : ℝ)) ≤
      25 / 10 ^ 8 * (∑ i : Fin 25, |((centerC i : ℚ) : ℝ)|) *
        ∑ i : Fin 25, |((centerC i : ℚ) : ℝ)| :=
    (abs_le.mp (PDE.Analysis.abs_sum_sum_mul_mul_le_of_abs_le univ univ
      (fun j : Fin 25 ↦ ((centerC j : ℚ) : ℝ)) (fun j : Fin 25 ↦ ((centerC j : ℚ) : ℝ))
      (fun i j ↦ gramQOdd i j - (totalGramQ oddK6Lam oddQTotalLit i j : ℝ))
      fun i _ j _ ↦ abs_gramQOdd_sub_total_le i j)).2
  -- the form of `GQ` is this double sum plus the form of the rational matrix
  have hsplit :
      (fun j ↦ ((centerC j : ℚ) : ℝ)) ⬝ᵥ gramQOdd *ᵥ (fun j ↦ ((centerC j : ℚ) : ℝ)) =
        ∑ i : Fin 25, ∑ j : Fin 25, ((centerC i : ℚ) : ℝ) * ((centerC j : ℚ) : ℝ) *
            (gramQOdd i j - (totalGramQ oddK6Lam oddQTotalLit i j : ℝ)) +
          ∑ i : Fin 25, ∑ j : Fin 25, (totalGramQ oddK6Lam oddQTotalLit i j : ℝ) *
            ((centerC i : ℚ) : ℝ) * ((centerC j : ℚ) : ℝ) := by
    rw [← sum_sum_mul_mul_eq_dotProduct_mulVec, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have hC : ((centerGramBound : ℚ) : ℝ) =
      ∑ i : Fin 25, ∑ j : Fin 25, (totalGramQ oddK6Lam oddQTotalLit i j : ℝ) *
          ((centerC i : ℚ) : ℝ) * ((centerC j : ℚ) : ℝ) +
        25 / 10 ^ 8 * (∑ i : Fin 25, |((centerC i : ℚ) : ℝ)|) *
          ∑ i : Fin 25, |((centerC i : ℚ) : ℝ)| := by
    rw [centerGramBound]
    push_cast
    ring
  have hle : ((centerGramBound : ℚ) : ℝ) ≤ ((1483543 / 10 ^ 4 : ℚ) : ℝ) :=
    Rat.cast_le.mpr centerGramBound_le
  push_cast at hle
  linarith

end NavierStokes.Nonuniqueness.Exact.AuxSolve
