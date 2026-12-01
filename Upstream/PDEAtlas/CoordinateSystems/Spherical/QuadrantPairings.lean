/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.QuadrantIntegration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Pairings of tangential derivatives over the quadrant of the polar angle

## Motivation

The tangential entries of the gradient of an axisymmetric field contain the derivative `T'` of
a polar profile `T` and the quotient `cos θ · T / sin θ`. What is the integral over `[0, π/2]`,
for the weight `sin θ`, of `T₁' T₂' + (cos θ Q₁) (cos θ Q₂)`, where `T = sin θ · Q`?

## The idea

Write `E = cos θ Q + T'`. For a Legendre profile this is a multiple of the scalar harmonic.
Then `T₁' T₂' + (cos θ Q₁)(cos θ Q₂) = E₁ E₂ - (T₁' cos θ Q₂ + cos θ Q₁ T₂')`, and the last
bracket times `sin θ` is `(T₁ T₂)' cos θ`. Its integral over `[0, π/2]` is `∫ T₁ T₂ sin θ`:
the function `T₁ T₂ cos θ` vanishes at `0`, where `T = sin θ Q` is zero, and at `π/2`, where
the cosine is zero. So the integral is `∫ E₁ E₂ sin θ - ∫ T₁ T₂ sin θ`. The pairing of two
finite combinations of two families is the double sum of the pairings of their members.

## Main results

* `PDE.Analysis.integral_sum_mul_sum_mul_eq_sum_sum` (scope: all pairs of finite families of
  continuous real functions, all continuous weights, all intervals, all coefficients):
  `∫ (∑ᵢ aᵢ fᵢ) (∑ⱼ bⱼ gⱼ) w = ∑ᵢ ∑ⱼ aᵢ bⱼ ∫ fᵢ gⱼ w`.
* `PDE.CoordinateSystems.Spherical.intervalIntegral_tangential_pairing` (all pairs of
  differentiable functions `T = sin θ · Q` with continuous derivatives `D` and continuous
  `E = cos θ Q + D`):
  `∫₀^{π/2} (D₁ D₂ + cos θ Q₁ · cos θ Q₂) sin θ = ∫₀^{π/2} E₁ E₂ sin θ - ∫₀^{π/2} T₁ T₂ sin θ`.

## Relations

Uses Mathlib's `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `integral_sub`,
`integral_finsetSum` and `HasDerivAt.mul`. The first statement is the general form of
`integral_sum_mul_sum_mul_eq_zero_of_orthogonal`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Integral/OrthogonalFamily.lean`), whose "What stays
open" asks for it; it belongs in that module. BlowupZoo applies both to the angular bases of a
stored odd field (`NavierStokes/Nonuniqueness/Exact/OddFields/GradientAngularForm.lean`), where
`E` is `(2l+1)(2l+2)` times the scalar basis.

## What stays open

The second statement is not specialized to the zonal harmonics of
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalQuadrant.lean`, where
`Q = -P_l' (cos θ)` and `E = -l (l + 1) S_l`: with the Gram numbers of that module it gives
`∫₀^{π/2} (S_l'' S_m'' + cos² θ P_l' P_m') sin θ` for two degrees of one parity. The
zero lemma of `OrthogonalFamily` is not derived from the first statement here.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory Finset

/-- **The pairing of two finite combinations is the double sum of the pairings.** For
continuous functions `f i`, `g j`, a continuous weight `w` and all coefficients,
`∫ (∑ᵢ aᵢ fᵢ) (∑ⱼ bⱼ gⱼ) w = ∑ᵢ ∑ⱼ aᵢ bⱼ ∫ fᵢ gⱼ w` on every interval. The product of the two
sums is expanded, and the integral of a finite sum of continuous functions is the sum of the
integrals. -/
theorem integral_sum_mul_sum_mul_eq_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : ι → ℝ → ℝ} {g : κ → ℝ → ℝ} {w : ℝ → ℝ} {x y : ℝ} (hf : ∀ i, Continuous (f i))
    (hg : ∀ j, Continuous (g j)) (hw : Continuous w) (a : ι → ℝ) (b : κ → ℝ) :
    ∫ t in x..y, (∑ i, a i * f i t) * (∑ j, b j * g j t) * w t =
      ∑ i, ∑ j, a i * b j * ∫ t in x..y, f i t * g j t * w t := by
  have hc : ∀ i j, Continuous fun t ↦ a i * b j * (f i t * g j t * w t) := fun i j ↦
    continuous_const.mul (((hf i).mul (hg j)).mul hw)
  have hexp : ∀ t, (∑ i, a i * f i t) * (∑ j, b j * g j t) * w t =
      ∑ i, ∑ j, a i * b j * (f i t * g j t * w t) := fun t ↦ by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  simp only [hexp]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ hc i j).intervalIntegrable _ _]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hc i j).intervalIntegrable _ _]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

end PDE.Analysis

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory

/-- **The pairing of two tangential derivatives over the quadrant.** Let `T₁`, `T₂` have the
continuous derivatives `D₁`, `D₂`, let `T_i = sin θ · Q_i` at every `θ`, and let
`E_i = cos θ Q_i + D_i` be continuous. Then
`∫₀^{π/2} (D₁ D₂ + cos θ Q₁ · cos θ Q₂) sin θ = ∫₀^{π/2} E₁ E₂ sin θ - ∫₀^{π/2} T₁ T₂ sin θ`.
The integrand is `E₁ E₂ sin θ - T₁ T₂ sin θ` minus the derivative of `T₁ T₂ cos θ`, which
vanishes at `0` and at `π/2`. -/
theorem intervalIntegral_tangential_pairing {T₁ T₂ Q₁ Q₂ D₁ D₂ E₁ E₂ : ℝ → ℝ}
    (hT₁ : ∀ θ, HasDerivAt T₁ (D₁ θ) θ) (hT₂ : ∀ θ, HasDerivAt T₂ (D₂ θ) θ)
    (hQ₁ : ∀ θ, T₁ θ = Real.sin θ * Q₁ θ) (hQ₂ : ∀ θ, T₂ θ = Real.sin θ * Q₂ θ)
    (hE₁ : ∀ θ, Real.cos θ * Q₁ θ + D₁ θ = E₁ θ) (hE₂ : ∀ θ, Real.cos θ * Q₂ θ + D₂ θ = E₂ θ)
    (hD₁ : Continuous D₁) (hD₂ : Continuous D₂) (hcE₁ : Continuous E₁) (hcE₂ : Continuous E₂) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (D₁ θ * D₂ θ + Real.cos θ * Q₁ θ * (Real.cos θ * Q₂ θ)) * Real.sin θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), E₁ θ * E₂ θ * Real.sin θ) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2), T₁ θ * T₂ θ * Real.sin θ := by
  have hc₁ : Continuous T₁ := continuous_iff_continuousAt.mpr fun θ ↦ (hT₁ θ).continuousAt
  have hc₂ : Continuous T₂ := continuous_iff_continuousAt.mpr fun θ ↦ (hT₂ θ).continuousAt
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ T₁ t * T₂ t * Real.cos t)
        ((D₁ θ * T₂ θ + T₁ θ * D₂ θ) * Real.cos θ + T₁ θ * T₂ θ * -Real.sin θ) θ :=
    fun θ _ ↦ ((hT₁ θ).mul (hT₂ θ)).mul (Real.hasDerivAt_cos θ)
  have hcF : Continuous fun θ ↦
      (D₁ θ * T₂ θ + T₁ θ * D₂ θ) * Real.cos θ + T₁ θ * T₂ θ * -Real.sin θ :=
    (((hD₁.mul hc₂).add (hc₁.mul hD₂)).mul Real.continuous_cos).add
      ((hc₁.mul hc₂).mul Real.continuous_sin.neg)
  have hcE : Continuous fun θ ↦ E₁ θ * E₂ θ * Real.sin θ :=
    (hcE₁.mul hcE₂).mul Real.continuous_sin
  have hcT : Continuous fun θ ↦ T₁ θ * T₂ θ * Real.sin θ :=
    (hc₁.mul hc₂).mul Real.continuous_sin
  have hFTC : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((D₁ θ * T₂ θ + T₁ θ * D₂ θ) * Real.cos θ + T₁ θ * T₂ θ * -Real.sin θ) =
      T₁ (Real.pi / 2) * T₂ (Real.pi / 2) * Real.cos (Real.pi / 2) -
        T₁ 0 * T₂ 0 * Real.cos 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcF.intervalIntegrable _ _)
  have hzero : T₁ (Real.pi / 2) * T₂ (Real.pi / 2) * Real.cos (Real.pi / 2) -
      T₁ 0 * T₂ 0 * Real.cos 0 = 0 := by
    rw [Real.cos_pi_div_two, hQ₁ 0, Real.sin_zero]
    ring
  have hG : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (D₁ θ * D₂ θ + Real.cos θ * Q₁ θ * (Real.cos θ * Q₂ θ)) * Real.sin θ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        (E₁ θ * E₂ θ * Real.sin θ - T₁ θ * T₂ θ * Real.sin θ -
          ((D₁ θ * T₂ θ + T₁ θ * D₂ θ) * Real.cos θ + T₁ θ * T₂ θ * -Real.sin θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      linear_combination (Real.sin θ * (D₂ θ + Real.cos θ * Q₂ θ)) * hE₁ θ +
        (Real.sin θ * E₁ θ) * hE₂ θ + (Real.cos θ * D₂ θ) * hQ₁ θ +
        (Real.cos θ * D₁ θ) * hQ₂ θ
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (E₁ θ * E₂ θ * Real.sin θ - T₁ θ * T₂ θ * Real.sin θ -
        ((D₁ θ * T₂ θ + T₁ θ * D₂ θ) * Real.cos θ + T₁ θ * T₂ θ * -Real.sin θ)) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (E₁ θ * E₂ θ * Real.sin θ - T₁ θ * T₂ θ * Real.sin θ)) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ((D₁ θ * T₂ θ + T₁ θ * D₂ θ) * Real.cos θ + T₁ θ * T₂ θ * -Real.sin θ) :=
    intervalIntegral.integral_sub ((hcE.sub hcT).intervalIntegrable _ _)
      (hcF.intervalIntegrable _ _)
  have h2 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (E₁ θ * E₂ θ * Real.sin θ - T₁ θ * T₂ θ * Real.sin θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), E₁ θ * E₂ θ * Real.sin θ) -
        ∫ θ in (0 : ℝ)..(Real.pi / 2), T₁ θ * T₂ θ * Real.sin θ :=
    intervalIntegral.integral_sub (hcE.intervalIntegrable _ _) (hcT.intervalIntegrable _ _)
  linear_combination hG + h1 + h2 - hFTC - hzero

end PDE.CoordinateSystems.Spherical
