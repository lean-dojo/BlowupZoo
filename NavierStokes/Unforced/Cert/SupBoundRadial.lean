/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Defs
public import PDE.Analysis.MeasureTheory.Integrability

/-!
# The integral of `1/(a|ξ|² + b|ξ|⁴)` over `ℝ³`

The pointwise bound of a field by the norms of its gradient and of its Laplacian is an inequality of
Cauchy and Schwarz on the Fourier side with the weight `a|ξ|² + b|ξ|⁴`, and its constant is the
integral of the inverse weight. `Breakdown.integral_inv_radial` computes it: for `a > 0` and
`b > 0`, the integral of `(a|ξ|² + b|ξ|⁴)⁻¹` over `ℝ³` is `2π² / √(ab)`.
`NavierStokes.Unforced.Cert.SupBoundTestField` uses it with `Breakdown.integrable_inv_radial`, and
`NavierStokes.Unforced.FracCell.ReductionLossKernelBoundParts` uses
`Breakdown.Internal.SupBoundRadial.volume_real_ball_one`, the volume `4π/3` of the unit ball of
`ℝ³`.

## Motivation

The pointwise bound of a field by the norms of its gradient and of its Laplacian is an
inequality of Cauchy and Schwarz type on the Fourier side, with the weight `a|ξ|² + b|ξ|⁴`.
Its constant is the integral of the inverse weight. This module computes that integral. It
is a tool for the bound of the nonlinear term in the fixed point of a certificate
(question `unforced`), used in the chains certificate, coercive, cell and fractional.

## The idea

In polar coordinates the integral is `4π ∫₀^∞ r² (a r² + b r⁴)⁻¹ dr = 4π ∫₀^∞ (a + b r²)⁻¹ dr`.
The function `arctan(√(b/a) r) / (a √(b/a))` is a primitive of `(a + b r²)⁻¹`, with the limit
`π / (2 √(ab))` at infinity. So the integral is `2π² / √(ab)`. The factor `4π` enters through
the volume `4π/3` of the unit ball.

## Main results

* **general lemma** `Breakdown.integral_inv_radial`, `Breakdown.integrable_inv_radial`: for `a > 0`
  and `b > 0` the function `(a|ξ|² + b|ξ|⁴)⁻¹` is integrable on `ℝ³`, with integral
  `2π² / √(ab)`.
* **general lemma** `Breakdown.Internal.SupBoundRadial.volume_real_ball_one`: the unit ball of `ℝ³`
  has the volume `4π/3`.

Three further lemmas are steps of these proofs.

## Relations

The module imports only `NavierStokes.Unforced.Defs`, for the space `ℝ³`. The integral is
used by `Breakdown.supBound_test_field` in `NavierStokes.Unforced.Cert.SupBoundTestField`.
The volume of the ball is used by `NavierStokes.Unforced.FracCell.ReductionLossKernelBoundParts`.

The module uses the shared lemmas `PDE.Analysis.integral_Ioi_inv_add_mul_sq` and
`PDE.Analysis.integrableOn_Ioi_inv_add_mul_sq` of `PDE.Analysis.MeasureTheory.Integrability`,
`PDE.Analysis.hasDerivAt_arctan_sqrt_mul_div` of `PDE.Analysis.Calculus.Deriv`, and
`PDE.Analysis.tendsto_arctan_sqrt_mul_div_atTop` of `PDE.Analysis.Topology.Limits`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace Breakdown

namespace Internal.SupBoundRadial

theorem radial_eqOn {a b : ℝ} :
    EqOn (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) • (a * y ^ 2 + b * y ^ 4)⁻¹)
      (fun y => (a + b * y ^ 2)⁻¹) (Ioi 0) := by
  intro y hy
  have hy : 0 < y := hy
  have hy2 : y ^ 2 ≠ 0 := by positivity
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  have e : a * y ^ 2 + b * y ^ 4 = y ^ 2 * (a + b * y ^ 2) := by ring
  rw [e, mul_inv, ← mul_assoc, show (3 - 1 : ℕ) = 2 from rfl, mul_inv_cancel₀ hy2, one_mul]

/-- The unit ball of `ℝ³` has the volume `4π/3`. -/
theorem volume_real_ball_one : (volume : Measure Space).real (Metric.ball 0 1) = π * 4 / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

end Internal.SupBoundRadial

open Internal.SupBoundRadial

theorem integrable_inv_radial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun ξ : Space => (a * ‖ξ‖ ^ 2 + b * ‖ξ‖ ^ 4)⁻¹) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure Space)
    (f := fun y : ℝ => (a * y ^ 2 + b * y ^ 4)⁻¹)).mpr
    ((integrableOn_congr_fun radial_eqOn measurableSet_Ioi).mpr (integrableOn_Ioi_inv_add_mul_sq ha hb))
  exact h

theorem integral_inv_radial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ ξ : Space, (a * ‖ξ‖ ^ 2 + b * ‖ξ‖ ^ 4)⁻¹ = 2 * π ^ 2 / Real.sqrt (a * b) := by
  have h := integral_fun_norm_addHaar (volume : Measure Space)
    (fun y : ℝ => (a * y ^ 2 + b * y ^ 4)⁻¹)
  rw [h, setIntegral_congr_fun measurableSet_Ioi radial_eqOn, integral_Ioi_inv_add_mul_sq ha hb,
    volume_real_ball_one]
  have hs : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  field_simp
  ring

end Breakdown
