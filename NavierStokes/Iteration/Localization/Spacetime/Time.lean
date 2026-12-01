/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Smooth.Cutoffs
import NavierStokes.Profiles.Residual.Stress.Calculus
import PDE.Analysis.Calculus.SpaceTime.TimeFirst
import PDE.Common.Euclidean

/-!
# Time localization of the presingular fields

This is the temporal half of Proposition 10.1, giving the zero initial datum in (10.2). The velocity
and pressure are multiplied by the constructed smooth switch from `SmoothCutoffs`, which vanishes
for `|t| ≤ 3/8` and equals one for `t ≥ 3/4`. This gives zero initial velocity without an
initial-value assumption on the original field.

The divergence, residual and blowup statements use the operators and the blowup definition from
`ProblemStatement`.

## Main definitions

* `activatedVelocity`, `activatedPressure`: the fields multiplied by the time switch.

## Main results

* `activatedVelocity_zero_initial`: the activated velocity vanishes at `t = 0`.
* `activatedVelocity_eq_late`: it equals the original velocity for `t ≥ 3/4`.
* `activatedVelocity_divergence_free`: the switch preserves zero divergence.
* `activatedVelocity_speed_unbounded`: the switch preserves unbounded speed.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 10.1: the temporal cutoff and the zero initial datum (10.2).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.TimeLocalization

open ProblemStatement SmoothCutoffs ResidualCalculus

/-- The velocity multiplied by the smooth time switch. -/
def activatedVelocity (u : VelocityField) : VelocityField :=
  fun z ↦ timeSwitch z.1 • u z

/-- The pressure multiplied by the smooth time switch. -/
def activatedPressure (p : PressureField) : PressureField :=
  fun z ↦ timeSwitch z.1 * p z

/-- The activated velocity is smooth on the presingular domain. -/
theorem activatedVelocity_smooth (u : VelocityField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain) :
    ContDiffOn ℝ ∞ (activatedVelocity u) preSingularDomain :=
  (timeSwitch_contDiff.comp contDiff_fst).contDiffOn.smul hu

/-- The activated pressure is smooth on the presingular domain. -/
theorem activatedPressure_smooth (p : PressureField)
    (hp : ContDiffOn ℝ ∞ p preSingularDomain) :
    ContDiffOn ℝ ∞ (activatedPressure p) preSingularDomain :=
  (timeSwitch_contDiff.comp contDiff_fst).contDiffOn.mul hp

/-- The activated velocity keeps unit spatial periods. -/
theorem activatedVelocity_periodic (u : VelocityField) (times : Set ℝ)
    (hu : UnitSpatialPeriodsOn times u) :
    UnitSpatialPeriodsOn times (activatedVelocity u) := by
  intro t ht x i
  change timeSwitch t • u (t, x + coordinateVector i) = timeSwitch t • u (t, x)
  rw [hu t ht x i]

/-- The activated pressure keeps unit spatial periods. -/
theorem activatedPressure_periodic (p : PressureField) (times : Set ℝ)
    (hp : UnitSpatialPeriodsOn times p) :
    UnitSpatialPeriodsOn times (activatedPressure p) := by
  intro t ht x i
  change timeSwitch t * p (t, x + coordinateVector i) = timeSwitch t * p (t, x)
  rw [hp t ht x i]

/-- The activated velocity vanishes for `|t| ≤ 3/8`. -/
theorem activatedVelocity_zero_early (u : VelocityField) {t : ℝ}
    (ht : |t| ≤ 3 / 8) (x : ℝ^3) : activatedVelocity u (t, x) = 0 := by
  simp only [activatedVelocity, timeSwitch_zero_of_abs_le ht, zero_smul]

/-- The activated pressure vanishes for `|t| ≤ 3/8`. -/
theorem activatedPressure_zero_early (p : PressureField) {t : ℝ}
    (ht : |t| ≤ 3 / 8) (x : ℝ^3) : activatedPressure p (t, x) = 0 := by
  simp only [activatedPressure, timeSwitch_zero_of_abs_le ht, zero_mul]

/-- The activated velocity vanishes at `t = 0`, with no hypothesis on `u (0,x)`. -/
theorem activatedVelocity_zero_initial (u : VelocityField) (x : ℝ^3) :
    activatedVelocity u (0, x) = 0 :=
  activatedVelocity_zero_early u (by norm_num) x

/-- The activated velocity equals the velocity for `t ≥ 3/4`. -/
theorem activatedVelocity_eq_late (u : VelocityField) {t : ℝ}
    (ht : 3 / 4 ≤ t) (x : ℝ^3) : activatedVelocity u (t, x) = u (t, x) := by
  simp only [activatedVelocity, timeSwitch_one_of_three_quarters_le ht, one_smul]

/-- The entire spacetime field agrees locally, so all its existing local jets
agree at every time strictly later than `3/4`. -/
theorem activatedVelocity_eventuallyEq_late (u : VelocityField) {t : ℝ}
    (ht : 3 / 4 < t) (x : ℝ^3) : activatedVelocity u =ᶠ[𝓝 (t, x)] u := by
  have hs : (fun z : SpaceTime ↦ timeSwitch z.1) =ᶠ[𝓝 (t, x)] (fun _ ↦ 1) :=
    (timeSwitch_eventually_one ht).comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp only [activatedVelocity, hz, one_smul]

/-- The activated pressure agrees with the pressure near every point with `t > 3/4`. -/
theorem activatedPressure_eventuallyEq_late (p : PressureField) {t : ℝ}
    (ht : 3 / 4 < t) (x : ℝ^3) : activatedPressure p =ᶠ[𝓝 (t, x)] p := by
  have hs : (fun z : SpaceTime ↦ timeSwitch z.1) =ᶠ[𝓝 (t, x)] (fun _ ↦ 1) :=
    (timeSwitch_eventually_one ht).comp_tendsto continuous_fst.continuousAt
  filter_upwards [hs] with z hz
  simp only [activatedPressure, hz, one_mul]

/-- The activated velocity of a divergence-free field is divergence free: its divergence is the
switch times the divergence. -/
theorem activatedVelocity_divergence_free (u : VelocityField)
    (hu : ContDiffOn ℝ ∞ u preSingularDomain)
    (hdiv : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, spatialDivergence u t x = 0) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3,
      spatialDivergence (activatedVelocity u) t x = 0 := by
  intro t ht x
  change spatialDivergence (fun z ↦ timeSwitch t • u z) t x = 0
  rw [spatialDivergence_const_smul u t x (timeSwitch t)
    ((hu.contDiff_prodMk_right ht).differentiable (by simp) x), hdiv t ht x,
    mul_zero]

/-- Activating the field does not remove speed blowup, because the switch is
identically one on the final quarter of the time interval. -/
theorem activatedVelocity_speed_unbounded (u : VelocityField)
    (hu : SpeedUnboundedAtOne u) : SpeedUnboundedAtOne (activatedVelocity u) := by
  intro M hM δ hδ
  obtain ⟨t, x, ht, hnear, hlarge⟩ := hu M hM (min δ (1 / 4)) (lt_min hδ (by norm_num))
  have hlate : 3 / 4 ≤ t := by linarith [min_le_right δ (1 / 4 : ℝ)]
  exact ⟨t, x, ht, by linarith [min_le_left δ (1 / 4 : ℝ)],
    by simpa only [activatedVelocity_eq_late u hlate x] using hlarge⟩

end NavierStokes.TimeLocalization
