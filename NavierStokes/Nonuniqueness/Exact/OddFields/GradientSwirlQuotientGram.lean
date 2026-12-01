/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientSwirlGram
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.SineQuotient
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Gram numbers of the regular quotients of the swirl sines

## Motivation

The entries `(r, φ)` and `(θ, φ)` of the gradient of a stored odd field have the angular parts
`sin((2l+2)θ)` and `sin((2l+2)θ) cot θ`, for the gradient bounds of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). The sum of the products of the two entries of
two columns is `R_l R_k` with the regular quotient `R_l = sin((2l+2)θ) / sin θ`, because
`1 + cot² θ = 1 / sin² θ`. What is `∫₀^{π/2} R_l R_k sin θ dθ`?

## The idea

`R_l sin θ = sin((2l+2)θ)`, and `R_k = 2 ∑_{i≤k} cos((2i+1)θ)`. So `R_l R_k sin θ` is the sum
over `i ≤ k` of `2 sin((2l+2)θ) cos((2i+1)θ) = sin((2l+2i+3)θ) + sin((2l-2i+1)θ)`. Both
frequencies are odd integers, the second can be negative, and `∫₀^{π/2} sin(nθ) dθ = 1/n` for
every odd integer `n`, because `cos(nπ/2) = 0`. So the integral is
`∑_{i≤k} (1/(2l+2i+3) + 1/(2l-2i+1))`.

## Main results

* `evenSineQuotientGram` (definition, all `l`, `k`): the number
  `∑_{i≤k} (1/(2l+2i+3) + 1/(2l-2i+1))`.
* `integral_evenSineQuotient_mul_evenSineQuotient_mul_sin` (all `l`, `k`):
  `∫₀^{π/2} R_l R_k sin θ dθ = evenSineQuotientGram l k`.
* `integral_swirl_tangential_mul_sin` (all `l`, `k`): the Gram number of the three tangential
  swirl entries,
  `∫₀^{π/2} ((2l+2) cos((2l+2)θ) (2k+2) cos((2k+2)θ) + R_l R_k) sin θ dθ`, is
  `(2l+2)(2k+2)/2 · (m_|l-k| + m_(l+k+2)) + evenSineQuotientGram l k`.

## Relations

Uses `PDE.Analysis.sin_mul_evenSineQuotient`, `continuous_evenSineQuotient`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/SineQuotient.lean`), Mathlib's
`intervalIntegral.integral_comp_mul_left`, `integral_sin`, `Real.sin_int_mul_pi`, and
`integral_deriv_swirl_mul_deriv_swirl_mul_sin` (`Exact/OddFields/GradientSwirlGram.lean`).

## What stays open

The form `∑_{|l-k| < j ≤ l+k+2} 1/(2j-1)` and the symmetry in `l`, `k` are not proved here: they
are `evenSineQuotientGram_eq_sum_Ioc` and `evenSineQuotientGram_comm` (`GradientMatrix.lean`).
The sine rule on `R_l R_k` and on two combinations is in `GradientSwirlRule.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open PDE.Analysis Finset

/-! ### The integral of a sine of odd frequency -/

/-- `∫₀^{π/2} sin(cθ) dθ = 1/c` for every `c ≠ 0` with `cos(cπ/2) = 0`. -/
private theorem integral_sin_mul_eq_inv {c : ℝ} (hc : c ≠ 0)
    (h : Real.cos (c * (Real.pi / 2)) = 0) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (c * θ) = 1 / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin, mul_zero,
    Real.cos_zero, h, sub_zero, smul_eq_mul, mul_one, one_div]

/-- The integral of `R_l cos((2i+1)θ)` against `sin θ` over `[0, π/2]` is
`(1/(2l+2i+3) + 1/(2l-2i+1))/2`: the integrand is half of
`sin((2l+2i+3)θ) + sin((2l-2i+1)θ)`. -/
private theorem integral_evenSineQuotient_mul_cos_mul_sin (l i : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        evenSineQuotient l θ * Real.cos ((2 * (i : ℝ) + 1) * θ) * Real.sin θ =
      (1 / (2 * (l : ℝ) + 2 * i + 3) + 1 / (2 * (l : ℝ) - 2 * i + 1)) / 2 := by
  have hpt : ∀ θ : ℝ,
      evenSineQuotient l θ * Real.cos ((2 * (i : ℝ) + 1) * θ) * Real.sin θ =
        (Real.sin ((2 * (l : ℝ) + 2 * i + 3) * θ) +
          Real.sin ((2 * (l : ℝ) - 2 * i + 1) * θ)) / 2 := fun θ ↦ by
    have h0 := sin_mul_evenSineQuotient l θ
    have h1 := Real.sin_add ((2 * (l : ℝ) + 2) * θ) ((2 * (i : ℝ) + 1) * θ)
    have h2 := Real.sin_sub ((2 * (l : ℝ) + 2) * θ) ((2 * (i : ℝ) + 1) * θ)
    rw [show (2 * (l : ℝ) + 2) * θ + (2 * (i : ℝ) + 1) * θ =
      (2 * (l : ℝ) + 2 * i + 3) * θ by ring] at h1
    rw [show (2 * (l : ℝ) + 2) * θ - (2 * (i : ℝ) + 1) * θ =
      (2 * (l : ℝ) - 2 * i + 1) * θ by ring] at h2
    linear_combination (Real.cos ((2 * (i : ℝ) + 1) * θ)) * h0 - h1 / 2 - h2 / 2
  have hA : 2 * (l : ℝ) + 2 * i + 3 ≠ 0 := by positivity
  have hB : 2 * (l : ℝ) - 2 * i + 1 ≠ 0 := by
    intro h
    have hz : (2 * (l : ℤ) - 2 * i + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  have hcA : Real.cos ((2 * (l : ℝ) + 2 * i + 3) * (Real.pi / 2)) = 0 := by
    rw [show (2 * (l : ℝ) + 2 * i + 3) * (Real.pi / 2) =
      ((l + i + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 from (by push_cast; ring),
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hcB : Real.cos ((2 * (l : ℝ) - 2 * i + 1) * (Real.pi / 2)) = 0 := by
    rw [show (2 * (l : ℝ) - 2 * i + 1) * (Real.pi / 2) =
      (((l : ℤ) - i : ℤ) : ℝ) * Real.pi + Real.pi / 2 from (by push_cast; ring),
      Real.cos_add_pi_div_two, Real.sin_int_mul_pi, neg_zero]
  have hc1 : Continuous fun θ : ℝ ↦ Real.sin ((2 * (l : ℝ) + 2 * i + 3) * θ) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hc2 : Continuous fun θ : ℝ ↦ Real.sin ((2 * (l : ℝ) - 2 * i + 1) * θ) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hint : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (Real.sin ((2 * (l : ℝ) + 2 * i + 3) * θ) +
        Real.sin ((2 * (l : ℝ) - 2 * i + 1) * θ)) / 2 =
      (1 / (2 * (l : ℝ) + 2 * i + 3) + 1 / (2 * (l : ℝ) - 2 * i + 1)) / 2 := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      integral_sin_mul_eq_inv hA hcA, integral_sin_mul_eq_inv hB hcB]
  exact (intervalIntegral.integral_congr fun θ _ ↦ hpt θ).trans hint

/-! ### The Gram numbers -/

/-- The Gram number of the regular quotients `R_l`, `R_k` of the swirl sines for the weight
`sin θ` on `[0, π/2]`: `∑_{i≤k} (1/(2l+2i+3) + 1/(2l-2i+1))`. A denominator `2l - 2i + 1` is
negative for `i > l`. -/
def evenSineQuotientGram (l k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), (1 / (2 * (l : ℝ) + 2 * i + 3) + 1 / (2 * (l : ℝ) - 2 * i + 1))

/-- **The Gram numbers of the regular quotients of the swirl sines.** For all `l`, `k`,
`∫₀^{π/2} R_l R_k sin θ dθ = evenSineQuotientGram l k` with `R = evenSineQuotient`. The second
quotient is `2 ∑_{i≤k} cos((2i+1)θ)`, and each term is
`integral_evenSineQuotient_mul_cos_mul_sin`. -/
theorem integral_evenSineQuotient_mul_evenSineQuotient_mul_sin (l k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        evenSineQuotient l θ * evenSineQuotient k θ * Real.sin θ =
      evenSineQuotientGram l k := by
  have hpt : ∀ θ : ℝ, evenSineQuotient l θ * evenSineQuotient k θ * Real.sin θ =
      ∑ i ∈ range (k + 1),
        2 * (evenSineQuotient l θ * Real.cos ((2 * (i : ℝ) + 1) * θ) * Real.sin θ) :=
    fun θ ↦ by
      rw [show evenSineQuotient k θ =
        2 * ∑ i ∈ range (k + 1), Real.cos ((2 * (i : ℝ) + 1) * θ) from rfl,
        mul_sum, mul_sum, sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
  have hcont : ∀ i : ℕ, Continuous fun θ : ℝ ↦
      2 * (evenSineQuotient l θ * Real.cos ((2 * (i : ℝ) + 1) * θ) * Real.sin θ) := fun i ↦
    continuous_const.mul (((continuous_evenSineQuotient l).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        Real.continuous_sin)
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      evenSineQuotient l θ * evenSineQuotient k θ * Real.sin θ =
      ∑ i ∈ range (k + 1), ∫ θ in (0 : ℝ)..(Real.pi / 2),
        2 * (evenSineQuotient l θ * Real.cos ((2 * (i : ℝ) + 1) * θ) * Real.sin θ) :=
    (intervalIntegral.integral_congr fun θ _ ↦ hpt θ).trans
      (intervalIntegral.integral_finsetSum fun i _ ↦ (hcont i).intervalIntegrable _ _)
  rw [h1, evenSineQuotientGram]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_evenSineQuotient_mul_cos_mul_sin]
  ring

/-- **The Gram number of the three tangential swirl entries.** For all `l`, `k`,
`∫₀^{π/2} ((2l+2) cos((2l+2)θ) · (2k+2) cos((2k+2)θ) + R_l R_k) sin θ dθ` is
`(2l+2)(2k+2)/2 · (m_|l-k| + m_(l+k+2)) + evenSineQuotientGram l k`: the first product is the
entry `(φ, θ)` (`integral_deriv_swirl_mul_deriv_swirl_mul_sin`), and `R_l R_k` is the sum of
the products of the entries `(r, φ)` and `(θ, φ)`. -/
theorem integral_swirl_tangential_mul_sin (l k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) *
            ((2 * (k : ℝ) + 2) * Real.cos ((2 * (k : ℝ) + 2) * θ)) +
          evenSineQuotient l θ * evenSineQuotient k θ) * Real.sin θ =
      (2 * (l : ℝ) + 2) * (2 * (k : ℝ) + 2) / 2 *
          (quarterSinMoment (max l k - min l k) + quarterSinMoment (l + k + 2)) +
        evenSineQuotientGram l k := by
  have hc1 : Continuous fun θ : ℝ ↦ (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) *
      ((2 * (k : ℝ) + 2) * Real.cos ((2 * (k : ℝ) + 2) * θ)) * Real.sin θ :=
    (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
        Real.continuous_sin)
  have hc2 : Continuous fun θ : ℝ ↦
      evenSineQuotient l θ * evenSineQuotient k θ * Real.sin θ :=
    ((continuous_evenSineQuotient l).mul (continuous_evenSineQuotient k)).mul
      Real.continuous_sin
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) *
          ((2 * (k : ℝ) + 2) * Real.cos ((2 * (k : ℝ) + 2) * θ)) +
        evenSineQuotient l θ * evenSineQuotient k θ) * Real.sin θ =
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) *
          ((2 * (k : ℝ) + 2) * Real.cos ((2 * (k : ℝ) + 2) * θ)) * Real.sin θ) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          evenSineQuotient l θ * evenSineQuotient k θ * Real.sin θ := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hsplit, integral_deriv_swirl_mul_deriv_swirl_mul_sin,
    integral_evenSineQuotient_mul_evenSineQuotient_mul_sin]

end NavierStokes.SpectralProfile.Eigenpair
