/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientSplit
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Quotient
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.SineQuotient

/-!
# The angular parts of the gradient of a stored odd field: the regular quotient by `sin θ`

## Motivation

The Gram matrix of the gradients of the 25 stored odd inverse fields is a node sum of eighteen
weighted derivative tables (`Exact/Candidates/OddGradientSplit.lean`), for the gradient bounds
of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). The entry `(φ, φ)` has
the angular part `T_l cot θ` of the polar basis `T_l`. Which function, defined at every `θ`,
is `T_l / sin θ`, and what does the Legendre equation say about it?

## The idea

The polar basis is a sum of sines of odd frequencies, and each such sine is `sin θ` times a
cosine sum. So `T_l = sin θ · Q_l` with a regular quotient `Q_l` (`polarOverSin`), a finite sum
of cosines. With `S_l` the scalar basis and `μ_l = (2l+1)(2l+2)`, the Legendre equation
`cos θ T_l + sin θ T_l' = μ_l sin θ S_l` then reads `cos θ Q_l + T_l' = μ_l S_l` where
`sin θ ≠ 0`. Both sides are continuous and the set `sin θ ≠ 0` is dense, so the equation holds
at every `θ`. The derivative `T_l'` and the scalar basis are sums of the cosines
`cos((2j+1)θ)` with `j < L`, so `cos θ Q_l` is such a sum too.

## Main results

* `polarOverSin`, `polarAngularBasis_eq_sin_mul`, `continuous_polarOverSin` (scope: all `L`,
  all columns, all `θ`): the regular quotient of the polar basis by `sin θ`.
* `deriv_polarAngularBasis`, `continuous_deriv_polarAngularBasis` (all `L`, all columns): the
  derivative of the polar basis as a sum of the cosines `cos((2j+1)θ)`, `j < L`.
* `cos_mul_polarOverSin_add_deriv`, `cos_mul_polarOverSin_eq_sum` (all `L`, all columns, all
  `θ`): the Legendre equation without the factor `sin θ`, and `cos θ Q_l` as a sum of the
  cosines `cos((2j+1)θ)`, `j < L`.

## Relations

Uses `PDE.Analysis.oddSineQuotient`, `sin_mul_oddSineQuotient`, `continuous_oddSineQuotient`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/SineQuotient.lean`),
`cos_mul_polarAngularBasis_add_sin_mul_deriv` (`Exact/Candidates/OddGradientSplit.lean`),
`hasDerivAt_polarAngularBasis` (`Profile/Eigenpair/AngularEigenfunction.lean`),
`continuous_scalarAngularBasis` (`Exact/Candidates/OddGramSplit.lean`) and PDEAtlas's
`PDE.Analysis.dense_sin_ne_zero`. The Gram numbers of these angular parts are in
`Exact/OddFields/GradientAngularForm.lean`. The tables whose angular parts these are stand in
`Exact/Candidates/OddGradientSplit.lean` (`partWeightedGradientTrig`).

## What stays open

No integral is computed here. The sine rule on the products of the two cosine sums is
`sum_quarterSinWeight_mul_tangentialForm` (`GradientAngularRule.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open Finset
open PDE.Analysis (oddSineQuotient sin_mul_oddSineQuotient continuous_oddSineQuotient
  dense_sin_ne_zero)

/-! ### The regular quotient of the polar basis by `sin θ` -/

/-- The polar angular basis divided by `sin θ`, as a function that is defined at every `θ`:
each sine `sin((2j+1)θ)` of `polarAngularBasis` is replaced by its regular quotient
`oddSineQuotient j θ = 1 + 2 ∑_{i<j} cos((2i+2)θ)`. -/
def polarOverSin (L : ℕ) (l : Fin L) (θ : ℝ) : ℝ :=
  ∑ j : Fin L, (2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ) * oddSineQuotient j θ

/-- **The polar basis is `sin θ` times its regular quotient**, for every `L`, every column and
every `θ`: `T_l θ = sin θ · polarOverSin L l θ`. Each term is `sin_mul_oddSineQuotient`. -/
theorem polarAngularBasis_eq_sin_mul (L : ℕ) (l : Fin L) (θ : ℝ) :
    polarAngularBasis L l θ = Real.sin θ * polarOverSin L l θ := by
  rw [polarAngularBasis, polarOverSin, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  linear_combination (-((2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ))) *
    sin_mul_oddSineQuotient j θ

/-- The regular quotient of the polar basis is continuous: it is a finite sum of cosines. -/
theorem continuous_polarOverSin (L : ℕ) (l : Fin L) : Continuous (polarOverSin L l) := by
  have h : Continuous fun θ : ℝ ↦ ∑ j : Fin L,
      (2 * (j : ℝ) + 1) * (angularConversion L l j : ℝ) * oddSineQuotient j θ :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_oddSineQuotient j)
  exact h

/-! ### The derivative of the polar basis and the Legendre equation -/

/-- **The derivative of the polar basis as a cosine sum**, for every `L`, every column and
every `θ`: `T_l' θ = ∑_j (2j+1)² c_{lj} cos((2j+1)θ)`. This is `hasDerivAt_polarAngularBasis`
read through `deriv`. -/
theorem deriv_polarAngularBasis (L : ℕ) (l : Fin L) (θ : ℝ) :
    deriv (polarAngularBasis L l) θ = ∑ j : Fin L, (2 * (j : ℝ) + 1) ^ 2 *
      (angularConversion L l j : ℝ) * Real.cos ((2 * (j : ℝ) + 1) * θ) :=
  (hasDerivAt_polarAngularBasis L l θ).deriv

/-- The derivative of the polar basis is continuous: it is a finite sum of cosines. -/
theorem continuous_deriv_polarAngularBasis (L : ℕ) (l : Fin L) :
    Continuous (deriv (polarAngularBasis L l)) := by
  have h : deriv (polarAngularBasis L l) = fun θ ↦ ∑ j : Fin L, (2 * (j : ℝ) + 1) ^ 2 *
      (angularConversion L l j : ℝ) * Real.cos ((2 * (j : ℝ) + 1) * θ) :=
    funext fun θ ↦ deriv_polarAngularBasis L l θ
  rw [h]
  exact continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- **The Legendre equation of the polar basis without the factor `sin θ`**, for every `L`,
every column and every `θ`: `cos θ Q_l + T_l' = (2l+1)(2l+2) S_l` with `Q_l = polarOverSin`.
Where `sin θ ≠ 0` it is `cos_mul_polarAngularBasis_add_sin_mul_deriv` divided by `sin θ`; both
sides are continuous and the set `sin θ ≠ 0` is dense, so it holds at every `θ`. -/
theorem cos_mul_polarOverSin_add_deriv (L : ℕ) (l : Fin L) (θ : ℝ) :
    Real.cos θ * polarOverSin L l θ + deriv (polarAngularBasis L l) θ =
      angularEigenvalue l * scalarAngularBasis L l θ := by
  have hF : Continuous fun t ↦
      Real.cos t * polarOverSin L l t + deriv (polarAngularBasis L l) t :=
    (Real.continuous_cos.mul (continuous_polarOverSin L l)).add
      (continuous_deriv_polarAngularBasis L l)
  have hG : Continuous fun t ↦ angularEigenvalue l * scalarAngularBasis L l t :=
    continuous_const.mul (continuous_scalarAngularBasis L l)
  refine congrFun (Continuous.ext_on dense_sin_ne_zero hF hG
    fun t (ht : Real.sin t ≠ 0) ↦ ?_) θ
  have h1 := cos_mul_polarAngularBasis_add_sin_mul_deriv L l t
  have h2 := polarAngularBasis_eq_sin_mul L l t
  have h3 : Real.sin t * (Real.cos t * polarOverSin L l t + deriv (polarAngularBasis L l) t) =
      Real.sin t * (angularEigenvalue l * scalarAngularBasis L l t) := by
    linear_combination h1 - Real.cos t * h2
  exact mul_left_cancel₀ ht h3

/-- **`cos θ` times the regular quotient is a sum of the odd cosines**, for every `L`, every
column and every `θ`: `cos θ Q_l = ∑_j ((2l+1)(2l+2) - (2j+1)²) c_{lj} cos((2j+1)θ)`. It is the
Legendre equation `cos_mul_polarOverSin_add_deriv` with the two cosine sums of `S_l` and
`T_l'`. -/
theorem cos_mul_polarOverSin_eq_sum (L : ℕ) (l : Fin L) (θ : ℝ) :
    Real.cos θ * polarOverSin L l θ = ∑ j : Fin L,
      (angularEigenvalue l - (2 * (j : ℝ) + 1) ^ 2) * (angularConversion L l j : ℝ) *
        Real.cos ((2 * (j : ℝ) + 1) * θ) := by
  have h := cos_mul_polarOverSin_add_deriv L l θ
  rw [deriv_polarAngularBasis, scalarAngularBasis, mul_sum] at h
  rw [eq_sub_of_add_eq h, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

end NavierStokes.SpectralProfile.Eigenpair
