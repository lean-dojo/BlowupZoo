/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.AngularGram

/-!
# The Gram numbers of the `θ`-derivative of the swirl of a stored odd field

## Motivation

The entry `(φ, θ)` of the gradient of a stored odd field has the angular parts
`(2l+2) cos((2l+2)θ)`, the derivatives of the swirl sines, for the gradient bounds of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). Which numbers are the integrals of
their products over `[0, π/2]` for the weight `sin θ`, and does the sine rule give them?

## The idea

A product of two cosines of the even frequencies `2l+2` and `2k+2` is half of
`cos(2|l-k|θ) + cos(2(l+k+2)θ)`, an even cosine series of degree `l + k + 2`. The sine rule
with `P ≥ l + k + 2` intervals integrates it against `sin θ` without error, and its value on
`cos(2iθ)` is the moment `m_i = 1/(1-4i²)`. So the Gram number is `(m_|l-k| + m_(l+k+2))/2`,
with the sign `+` where the swirl sines have `-`.

## Main results

* `sum_quarterSinWeight_mul_evenCos_mul_evenCos` (scope: all `l`, `k`, all `P > 0` with
  `l + k + 2 ≤ P`): the sine rule on `cos((2l+2)θ) cos((2k+2)θ)` gives
  `(m_|l-k| + m_(l+k+2))/2`.
* `integral_evenCos_mul_evenCos_mul_sin` (all `l`, `k`): the integral over `[0, π/2]` against
  `sin θ` is the same number.
* `integral_deriv_swirl_mul_deriv_swirl_mul_sin` (all `l`, `k`): the same with the factors
  `(2l+2)(2k+2)` of the derivatives.

## Relations

Uses `PDE.Analysis.sum_quarterSinWeight_mul_trigMode_mul_trigMode`
(`PDE/Analysis/SpecialFunctions/Trigonometric/QuarterSinModes.lean`),
`PDE.Analysis.isEvenCosineSeries_trigMode_mul_trigMode`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/ModeProducts.lean`) and
`CAS.Analysis.IsEvenCosineSeries.integral_mul_sin_eq_rule`. The twin for the sines is the swirl
case of `sum_quarterSinWeight_mul_columnAngular_mul` and
`integral_evenSineMode_mul_evenSineMode_mul_sin` (`Exact/OddFields/AngularGram.lean`).

## What stays open

The Gram numbers of the regular quotients `evenSineQuotient l` are not in this module. They are
`integral_evenSineQuotient_mul_evenSineQuotient_mul_sin` and `integral_swirl_tangential_mul_sin`
(`GradientSwirlQuotientGram.lean`); the form `∑_{|l-k| < j ≤ l+k+2} 1/(2j-1)` is
`evenSineQuotientGram_eq_sum_Ioc` (`GradientMatrix.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open CAS.Analysis PDE.Analysis Finset

/-- **The sine rule on a product of two cosines of even frequencies.** For all `l`, `k` and
every `P > 0` with `l + k + 2 ≤ P`, the sum over the nodes `b π/(2P)` of the sine weight times
`cos((2l+2)θ) cos((2k+2)θ)` is `(m_|l-k| + m_(l+k+2))/2` with `m_i = 1/(1-4i²)`. It is
`sum_quarterSinWeight_mul_trigMode_mul_trigMode` for the cosines of the frequencies `2l+2`,
`2k+2`. -/
theorem sum_quarterSinWeight_mul_evenCos_mul_evenCos {P : ℕ} (hP : 0 < P) {l k : ℕ}
    (h : l + k + 2 ≤ P) :
    ∑ b : Fin (P + 1), quarterSinWeight P b *
        (Real.cos ((2 * (l : ℝ) + 2) * (b * Real.pi / (2 * P))) *
          Real.cos ((2 * (k : ℝ) + 2) * (b * Real.pi / (2 * P)))) =
      (quarterSinMoment (max l k - min l k) + quarterSinMoment (l + k + 2)) / 2 := by
  have e1 : (max (2 * l + 2) (2 * k + 2) - min (2 * l + 2) (2 * k + 2)) / 2 =
      max l k - min l k := by omega
  have e2 : (2 * l + 2 + (2 * k + 2)) / 2 = l + k + 2 := by omega
  have hs : trigModeSign 0 = 1 := by
    rw [trigModeSign, ite_eq_left (rfl : (0 : Fin 2) = 0)]
  have hrule := sum_quarterSinWeight_mul_trigMode_mul_trigMode hP 0 (f := 2 * l + 2)
    (f' := 2 * k + 2) (by omega) (by omega)
  rw [e1, e2, hs, one_mul] at hrule
  simp only [trigMode_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hrule
  exact hrule

/-- **The Gram numbers of the cosines of even frequencies on `[0, π/2]`.** For all `l`, `k`,
`∫₀^{π/2} cos((2l+2)θ) cos((2k+2)θ) sin θ dθ = (m_|l-k| + m_(l+k+2))/2`. The product is an even
cosine series of degree `l + k + 2`, so the sine rule with `l + k + 2` intervals gives the
integral, and the rule is `sum_quarterSinWeight_mul_evenCos_mul_evenCos`. -/
theorem integral_evenCos_mul_evenCos_mul_sin (l k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos ((2 * (l : ℝ) + 2) * θ) *
        Real.cos ((2 * (k : ℝ) + 2) * θ) * Real.sin θ =
      (quarterSinMoment (max l k - min l k) + quarterSinMoment (l + k + 2)) / 2 := by
  have hser : IsEvenCosineSeries (l + k + 2)
      (fun θ ↦ Real.cos ((2 * (l : ℝ) + 2) * θ) * Real.cos ((2 * (k : ℝ) + 2) * θ)) :=
    ((isEvenCosineSeries_trigMode_mul_trigMode 0 (f := 2 * l + 2) (f' := 2 * k + 2)
      (by omega)).mono (E := l + k + 2) (by omega)).congr fun θ ↦ by
        simp only [trigMode_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  exact (hser.integral_mul_sin_eq_rule (N := l + k + 2) (by omega) le_rfl).trans
    (sum_quarterSinWeight_mul_evenCos_mul_evenCos (P := l + k + 2) (l := l) (k := k)
      (by omega) le_rfl)

/-- **The Gram numbers of the `θ`-derivatives of the swirl sines on `[0, π/2]`.** For all `l`,
`k`, `∫₀^{π/2} (2l+2) cos((2l+2)θ) · (2k+2) cos((2k+2)θ) sin θ dθ` is
`(2l+2)(2k+2)/2 · (m_|l-k| + m_(l+k+2))`: the two factors leave the integral of
`integral_evenCos_mul_evenCos_mul_sin`. -/
theorem integral_deriv_swirl_mul_deriv_swirl_mul_sin (l k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) *
        ((2 * (k : ℝ) + 2) * Real.cos ((2 * (k : ℝ) + 2) * θ)) * Real.sin θ =
      (2 * (l : ℝ) + 2) * (2 * (k : ℝ) + 2) / 2 *
        (quarterSinMoment (max l k - min l k) + quarterSinMoment (l + k + 2)) := by
  have h : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (2 * (l : ℝ) + 2) * Real.cos ((2 * (l : ℝ) + 2) * θ) *
        ((2 * (k : ℝ) + 2) * Real.cos ((2 * (k : ℝ) + 2) * θ)) * Real.sin θ =
      (2 * (l : ℝ) + 2) * (2 * (k : ℝ) + 2) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos ((2 * (l : ℝ) + 2) * θ) * Real.cos ((2 * (k : ℝ) + 2) * θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [h, integral_evenCos_mul_evenCos_mul_sin]
  ring

end NavierStokes.SpectralProfile.Eigenpair
