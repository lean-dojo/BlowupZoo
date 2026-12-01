/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.FundSolDefs

/-!
# Integrals of inverse powers of the distance over a ball in `ℝ³`

We compute the integrals of `|z|⁻ⁿ` over the ball of radius `r` in `ℝ³` for `n = 0, 1, 2`: they are
`|B₁| r³`, `(3/2) |B₁| r²` and `3 |B₁| r`, with `|B₁|` the volume of the unit ball. The function
`Breakdown.FundSol.Internal.ballPow` is `|z|⁻ⁿ` for `|z| < r` and zero otherwise, and
`Breakdown.FundSol.Internal.integral_ballPow` gives its integral for `n ≤ 2` and `r > 0`.
`NavierStokes.Unforced.Uniqueness.FundSolPointwiseAux4`,
`NavierStokes.Unforced.Uniqueness.PressureAverageAuxStress2` and
`NavierStokes.Unforced.CertTorus.TruncatedNewton` use these integrals.

## Motivation

The estimates of the Newtonian potential near a point reduce to integrals of `|z|⁻ⁿ` over a
ball, for `n = 0, 1, 2` (question `unforced`). This module computes them, for the uniqueness
step of the chain `space`.

## The idea

The function `ballPow n r` is `|z|⁻ⁿ` inside the open ball of radius `r` and zero outside.
In polar coordinates its integral over `ℝ³` is the surface factor times
`∫₀ʳ ρ^(2-n) dρ`, which is finite for `n ≤ 2`. The three cases give
`|B₁| r³`, `(3/2) |B₁| r²` and `3 |B₁| r`, with `|B₁|` the volume of the unit ball.

## Main results

* **definition** `Breakdown.FundSol.Internal.ballPow`: the function above.
* **general lemma** `Breakdown.FundSol.Internal.ballPow_nonneg`,
  `Breakdown.FundSol.Internal.ballPow_of_lt`, `Breakdown.FundSol.Internal.ballPow_of_le`: it
  is nonnegative, equals `|z|⁻ⁿ` for `|z| < r` and zero for `|z| ≥ r`.
* **general lemma** `Breakdown.FundSol.Internal.integrable_ballPow`: it is integrable for `n ≤ 2`.
* **general lemma** `Breakdown.FundSol.Internal.integral_ballPow_zero`,
  `Breakdown.FundSol.Internal.integral_ballPow_one`,
  `Breakdown.FundSol.Internal.integral_ballPow_two`: the three values above, for `r > 0`.

And four further lemmas, among them the general formula for `n ≤ 2`.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.Uniqueness.FundSolDefs`. The
integrals are used by the other `FundSolPointwiseAux` modules, by
`NavierStokes.Unforced.Uniqueness.PressureAverageAuxStress2` and by
`NavierStokes.Unforced.CertTorus.TruncatedNewton`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real Metric

noncomputable section

namespace Breakdown.FundSol.Internal

def radialCut (n : ℕ) (r t : ℝ) : ℝ := if t < r then t⁻¹ ^ n else 0

/-- The function on `ℝ³` equal to `|z|⁻ⁿ` for `|z| < r` and to zero otherwise. -/
def ballPow (n : ℕ) (r : ℝ) (z : Space) : ℝ := radialCut n r ‖z‖

theorem ballPow_nonneg (n : ℕ) (r : ℝ) (z : Space) : 0 ≤ ballPow n r z := by
  unfold ballPow radialCut
  split_ifs <;> positivity

theorem ballPow_of_lt {n : ℕ} {r : ℝ} {z : Space} (h : ‖z‖ < r) : ballPow n r z = ‖z‖⁻¹ ^ n := by
  simp [ballPow, radialCut, h]

theorem ballPow_of_le {n : ℕ} {r : ℝ} {z : Space} (h : r ≤ ‖z‖) : ballPow n r z = 0 := by
  simp [ballPow, radialCut, not_lt.2 h]

theorem radial_eqOn {n : ℕ} (hn : n ≤ 2) (r : ℝ) :
    EqOn (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) • radialCut n r y)
      ((Iio r).indicator (fun y => y ^ (2 - n))) (Ioi 0) := by
  intro y hy
  have hy' : (0 : ℝ) < y := hy
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, radialCut, indicator, mem_Iio]
  split_ifs with h
  · have : y ^ 2 = y ^ (2 - n) * y ^ n := by rw [← pow_add]; congr 1; omega
    rw [this, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy'.ne'), mul_one]
  · simp

/-- The function `ballPow n r`, equal to `|z|⁻ⁿ` for `|z| < r` and to zero otherwise, is integrable
on `ℝ³` for `n ≤ 2` and every `r`. -/
theorem integrable_ballPow {n : ℕ} (hn : n ≤ 2) (r : ℝ) : Integrable (ballPow n r) := by
  unfold ballPow
  rw [integrable_fun_norm_addHaar volume (f := radialCut n r)]
  rw [integrableOn_congr_fun (radial_eqOn hn r) measurableSet_Ioi]
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio]
  rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio]
  rcases le_or_gt r 0 with hr | hr
  · have : Iio r ∩ Ioi (0 : ℝ) = ∅ := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2]
    rw [this]; simp
  · have : Iio r ∩ Ioi (0 : ℝ) ⊆ Icc 0 r := fun y hy => ⟨le_of_lt hy.2, le_of_lt hy.1⟩
    exact ((continuous_pow (2 - n)).integrableOn_Icc).mono_set this

theorem integral_ballPow {n : ℕ} (hn : n ≤ 2) {r : ℝ} (hr : 0 < r) :
    ∫ z, ballPow n r z = Module.finrank ℝ Space * volume.real (ball (0 : Space) 1) *
      (r ^ (2 - n + 1) / ((2 - n : ℕ) + 1)) := by
  unfold ballPow
  rw [integral_fun_norm_addHaar volume (radialCut n r)]
  rw [setIntegral_congr_fun measurableSet_Ioi (radial_eqOn hn r)]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le, integral_pow]
  simp [nsmul_eq_mul, smul_eq_mul, mul_assoc]

theorem integral_ballPow_zero {r : ℝ} (hr : 0 < r) :
    ∫ z, ballPow 0 r z = volume.real (ball (0 : Space) 1) * r ^ 3 := by
  rw [integral_ballPow (by norm_num) hr]
  simp
  ring

theorem integral_ballPow_one {r : ℝ} (hr : 0 < r) :
    ∫ z, ballPow 1 r z = 3 / 2 * volume.real (ball (0 : Space) 1) * r ^ 2 := by
  rw [integral_ballPow (by norm_num) hr]
  simp
  ring

theorem integral_ballPow_two {r : ℝ} (hr : 0 < r) :
    ∫ z, ballPow 2 r z = 3 * volume.real (ball (0 : Space) 1) * r := by
  rw [integral_ballPow (by norm_num) hr]
  simp

end Breakdown.FundSol.Internal
