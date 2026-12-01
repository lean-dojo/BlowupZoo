/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertTorus.DecayStatements
public import PDE.Analysis.Order.MinMax
public import PDE.Analysis.Scalar.Powers

/-!
# The integral of the weight `(1 + |z|/a)^{-γ}` over a ball

For `γ ≥ 0` with `γ ≠ 3`, the integral of the weight `(1 + ‖z‖/a)^{-γ}` over the ball `‖z‖ < r` of
`ℝ³` is at most `C r³ min(1, (a/r)^{min(γ, 3)})`, with `C` independent of `a > 0` and `r > 0`.
`Breakdown.FarField.radialWeightBound_holds` proves this proposition, `RadialWeightBound`. The proof
combines the volume of the ball with polar coordinates when `γ < 3`, and with the scaling `z = a u`
on the whole space when `γ > 3`. `Breakdown.FarField.farFieldDecay_holds` of
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it, as a hypothesis of
`Breakdown.FarField.innerSplitBound_of_mass`.

## Motivation

In the estimate of the operator `profileOp`, the part of the space integral over the ball
`|z| < |y|/2` reduces to the integral of the weight `(1 + |z|/a)^{-γ}` over a ball of radius
`r`, with `a = √(1 + τ)`. This module bounds it by `C r³ min(1, (a/r)^{min(γ, 3)})` for `γ ≥ 0`,
`γ ≠ 3`: the proposition `RadialWeightBound`. It serves the decay of the far field in the
proof that a weak profile gives a profile, on the way from a cell system to the statement on
the torus (question `unforced`).

## The idea

The weight is at most one, so the integral is at most the volume of the ball, a constant
times `r³`. For `γ < 3` use `(1 + ρ/a)^{-γ} ≤ (a/ρ)^γ` and integrate in polar coordinates:
`∫ ρ^{2-γ} dρ` over `(0, r)` is `r^{3-γ}/(3 - γ)`, which gives `C r³ (a/r)^γ`. For `γ > 3` the
weight is integrable on the whole space, and the scaling `z = a u` gives
`a³ ∫ (1 + |u|)^{-γ} du = C r³ (a/r)³`. In both cases combine the bound with the volume bound.

## Main results

* **general lemma** `Breakdown.FarField.radialWeightBound_holds`: the proposition
  `RadialWeightBound`. For `γ ≥ 0`, `γ ≠ 3` there is `C` such that for all `a > 0` and
  `r > 0`, `∫ (1 + ‖z‖/a)^{-γ} dz` over the ball of radius `r` is at most
  `C r³ min(1, (a/r)^{min(γ, 3)})`.
* **general lemma** `Breakdown.FarField.RadialWeightInternal.volume_bound`: the bound by the volume
  of the ball, for `γ ≥ 0`.
* **general lemma** `Breakdown.FarField.RadialWeightInternal.radial_bound`: for `0 ≤ γ < 3`, the
  bound by `3 |B₁| a^γ r^{3-γ}/(3 - γ)`.
* **general lemma** `Breakdown.FarField.RadialWeightInternal.whole_bound`: for `γ > 3`, the bound by
  `a³ ∫ (1 + ‖u‖)^{-γ} du`.

There are 3 further lemmas.

## Relations

`Breakdown.FarField.RadialWeightBound` is defined in
`NavierStokes.Unforced.CertTorus.DecayStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`; it is a hypothesis of
`Breakdown.FarField.innerSplitBound_of_mass`.

The module uses the shared lemmas `PDE.Analysis.sq_mul_one_add_div_rpow_le` of
`PDE.Analysis.Scalar.Powers`, and `PDE.Analysis.le_max_mul_cube_mul_min_one` of
`PDE.Analysis.Order.MinMax`.

## What stays open

Nothing: the bound is a lemma on an integral in `ℝ³`, proved as stated. The exponent `γ = 3`,
where a logarithm would appear, is excluded.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

namespace RadialWeightInternal

/-- For `a > 0`, `γ ≥ 0` and `r > 0`, the integral of `(1 + ‖z‖/a)^{-γ}` over the ball of radius `r`
is at most `|B₁| r³`, the volume of that ball. Here `|B₁|` is the volume of the unit ball of `ℝ³`.
-/
lemma volume_bound {a γ r : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (hr : 0 < r) :
    ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ)
      ≤ volume.real (Metric.ball (0 : Space) 1) * r ^ 3 := by
  have hvol : volume.real (Metric.ball (0 : Space) r)
      = volume.real (Metric.ball (0 : Space) 1) * r ^ 3 := by
    rw [Measure.real, Measure.addHaar_ball volume 0 hr.le, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), mul_comm]
    rfl
  have h1 : ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ)
      ≤ ∫ z in Metric.ball (0 : Space) r, (1 : ℝ) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun z => weight_nonneg_of_pos ha γ z)
    · exact (ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : Space) r)
        continuousOn_const).mono_set
        Metric.ball_subset_closedBall
    · exact Filter.Eventually.of_forall (fun z => weight_le_one_of_pos ha hγ z)
  rw [setIntegral_const, smul_eq_mul, mul_one, hvol] at h1
  exact h1

/-- For `a > 0`, `0 ≤ γ < 3` and `r > 0`, the integral of `(1 + ‖z‖/a)^{-γ}` over the ball of radius
`r` is at most `3 |B₁| a^γ r^{3-γ}/(3 - γ)`. Here `|B₁|` is the volume of the unit ball of `ℝ³`. -/
lemma radial_bound {a γ r : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (hγ3 : γ < 3) (hr : 0 < r) :
    ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ)
      ≤ 3 * volume.real (Metric.ball (0 : Space) 1) * (a ^ γ * (r ^ (3 - γ) / (3 - γ))) := by
  set h : ℝ → ℝ := fun ρ => (1 + ρ / a) ^ (-γ) with hh
  have e1 : ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ)
      = ∫ z : Space, (Iio r).indicator h ‖z‖ := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    congr 1
    funext z
    by_cases hz : ‖z‖ < r
    · have hz' : z ∈ Metric.ball (0 : Space) r := by simpa using hz
      simp [hz, hz', hh]
    · have hz' : z ∉ Metric.ball (0 : Space) r := by simpa using hz
      simp [hz, hz']
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iio r).indicator h y
      = ∫ y in Ioc (0 : ℝ) r, y ^ 2 * h y := by
    have hfun : (fun y : ℝ => y ^ (3 - 1) • (Iio r).indicator h y)
        = (Iio r).indicator (fun y => y ^ 2 * h y) := by
      funext y
      by_cases hy : y < r
      · simp [hy]
      · simp [hy]
    rw [hfun, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_Ioc_eq_integral_Ioo]
  have hint : ∫ y in Ioc (0 : ℝ) r, y ^ 2 * h y ≤ ∫ y in Ioc (0 : ℝ) r, a ^ γ * y ^ (2 - γ) := by
    apply setIntegral_mono_on
    · have hc : ContinuousOn (fun y : ℝ => y ^ 2 * h y) (Icc 0 r) := by
        apply ContinuousOn.mul (continuousOn_pow 2)
        apply ContinuousOn.rpow_const
        · fun_prop
        · intro y hy
          left
          have : 0 ≤ y := hy.1
          positivity
      exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hii : IntervalIntegrable (fun y : ℝ => y ^ (2 - γ)) volume 0 r :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 hii).const_mul _
    · exact measurableSet_Ioc
    · intro y hy
      exact sq_mul_one_add_div_rpow_le ha hγ hy.1
  have e3 : ∫ y in Ioc (0 : ℝ) r, a ^ γ * y ^ (2 - γ) = a ^ γ * (r ^ (3 - γ) / (3 - γ)) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hr.le,
      integral_rpow (Or.inl (by linarith))]
    have h3 : 2 - γ + 1 = 3 - γ := by ring
    rw [h3, Real.zero_rpow (by linarith), sub_zero]
  have hV : 0 ≤ volume.real (Metric.ball (0 : Space) 1) := measureReal_nonneg
  rw [e1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, e2, nsmul_eq_mul, smul_eq_mul]
  have := hint.trans e3.le
  push_cast
  calc 3 * (volume.real (Metric.ball (0 : Space) 1) * ∫ y in Ioc (0 : ℝ) r, y ^ 2 * h y)
      ≤ 3 * (volume.real (Metric.ball (0 : Space) 1) * (a ^ γ * (r ^ (3 - γ) / (3 - γ)))) := by
        gcongr
    _ = _ := by ring

/-- For `a > 0` and `γ > 3`, the integral of `(1 + ‖z‖/a)^{-γ}` over the ball of radius `r` is at
most `a³ ∫ (1 + ‖u‖)^{-γ} du`, the integral over `ℝ³`. -/
lemma whole_bound {a γ r : ℝ} (ha : 0 < a) (hγ3 : 3 < γ) :
    ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ)
      ≤ (∫ u : Space, (1 + ‖u‖) ^ (-γ)) * a ^ 3 := by
  have hdim : ((Module.finrank ℝ Space : ℕ) : ℝ) < γ := by
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hγ3
  have hg : Integrable (fun u : Space => (1 + ‖u‖) ^ (-γ)) := integrable_one_add_norm hdim
  have hfun : (fun z : Space => (1 + ‖z‖ / a) ^ (-γ))
      = fun z => (fun u : Space => (1 + ‖u‖) ^ (-γ)) (a⁻¹ • z) := by
    funext z
    simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    rw [inv_mul_eq_div]
  have hint : Integrable (fun z : Space => (1 + ‖z‖ / a) ^ (-γ)) := by
    rw [hfun]
    exact hg.comp_smul (inv_ne_zero ha.ne')
  calc ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ)
      ≤ ∫ z : Space, (1 + ‖z‖ / a) ^ (-γ) :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall fun z => weight_nonneg_of_pos ha γ z)
    _ = a ^ 3 * ∫ u : Space, (1 + ‖u‖) ^ (-γ) := by
        rw [hfun, Measure.integral_comp_inv_smul_of_nonneg volume
          (fun u : Space => (1 + ‖u‖) ^ (-γ)) ha.le, finrank_euclideanSpace_fin, smul_eq_mul]
    _ = _ := mul_comm _ _

end RadialWeightInternal

open RadialWeightInternal in
/-- The proposition `RadialWeightBound`. For `γ ≥ 0`, `γ ≠ 3` there is `C` such that for all `a > 0`
and `r > 0`, `∫ (1 + ‖z‖/a)^{-γ} dz` over the ball of radius `r` is at most
`C r³ min(1, (a/r)^{min(γ, 3)})`. -/
theorem radialWeightBound_holds : RadialWeightBound := by
  intro γ hγ hγ3
  rcases lt_or_gt_of_ne hγ3 with hlt | hgt
  · refine ⟨max (volume.real (Metric.ball (0 : Space) 1))
      (3 * volume.real (Metric.ball (0 : Space) 1) / (3 - γ)), fun a r ha hr => ?_⟩
    rw [min_eq_left hlt.le]
    apply le_max_mul_cube_mul_min_one hr (by positivity) (volume_bound ha hγ hr)
    have h3 : r ^ (3 : ℝ) = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
    have hne : (3 - γ) ≠ 0 := by linarith
    have hrg : r ^ γ ≠ 0 := (Real.rpow_pos_of_pos hr γ).ne'
    calc _ ≤ 3 * volume.real (Metric.ball (0 : Space) 1) * (a ^ γ * (r ^ (3 - γ) / (3 - γ))) :=
          radial_bound ha hγ hlt hr
      _ = 3 * volume.real (Metric.ball (0 : Space) 1) / (3 - γ) * r ^ 3 * (a / r) ^ γ := by
          rw [Real.div_rpow ha.le hr.le, Real.rpow_sub hr, h3]
          field_simp
  · refine ⟨max (volume.real (Metric.ball (0 : Space) 1)) (∫ u : Space, (1 + ‖u‖) ^ (-γ)),
      fun a r ha hr => ?_⟩
    have h3 : (a / r) ^ (3 : ℝ) = (a / r) ^ 3 := by exact_mod_cast Real.rpow_natCast (a / r) 3
    rw [min_eq_right hgt.le, h3]
    apply le_max_mul_cube_mul_min_one hr (by positivity) (volume_bound ha hγ hr)
    calc _ ≤ (∫ u : Space, (1 + ‖u‖) ^ (-γ)) * a ^ 3 := whole_bound ha hgt
      _ = _ := by
          field_simp
