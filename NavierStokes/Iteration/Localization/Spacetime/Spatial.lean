/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Waves.Periodic.Localization
import NavierStokes.Iteration.Diagonal.Solenoidal
import NavierStokes.Profiles.Axis.Regularity.CylindricalResidual
import NavierStokes.Profiles.Residual.Stress.Regularity
import NavierStokes.Iteration.Localization.Spacetime.Time

/-!
# Spatial localization through Cartesian potentials

The spatial half of Proposition 10.1 uses a fixed cutoff, a smooth function of `x₀² + x₁²` and
`x₂`. It is one on an open cylinder containing the origin and has support strictly inside a unit
period cube.

The cutoff multiplies the potential before any curl is taken, which keeps the velocity divergence
free, and the resulting potential is periodized by the locally finite lattice sum. The pressure is
cut and periodized as a scalar. No terminal residual limit is assumed or asserted.

## Main definitions

* `spatialCutoff`: the fixed smooth cutoff.
* `supportCylinder`, `plateau`: the closed support cylinder and the open set where the cutoff is
  one.
* `cutPotential`, `cutVelocity`, `cutPressure`: the localized fields.
* `periodicPotential`, `periodicVelocity`, `periodicPressure`: their lattice periodizations.

## Main results

* `spatialCutoff_support_subset`: the cutoff is supported in the cylinder.
* `periodicVelocity_divergence_free`: the periodized velocity is divergence free.
* `periodicVelocity_periodic`, `periodicPressure_periodic`: periodicity.
* `periodicVelocity_eventuallyEq_cut`, `periodicPressure_eventuallyEq_cut`: on the central cube, the
  periodized fields agree locally with the cut fields.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 10.1: the spatial cutoff applied before the curl in (10.4); the proof of
  Corollary 10.6: the periodic sums.
-/

namespace NavierStokes.SpatialLocalization

noncomputable section

open ProblemStatement Set Filter
open AxisymmetricFields (projection)
open scoped ContDiff Topology

/-- Squared distance to the symmetry axis, with no square-root singularity. -/
noncomputable def radialSquare (x : ℝ^3) : ℝ := (x 0) ^ 2 + (x 1) ^ 2

/-- The squared axial distance is nonnegative. -/
theorem radialSquare_nonneg (x : ℝ^3) : 0 ≤ radialSquare x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The squared axial distance is smooth. -/
private theorem radialSquare_contDiff : ContDiff ℝ ∞ radialSquare :=
  ((projection 0).contDiff.pow 2).add ((projection 1).contDiff.pow 2)

/-- A globally smooth profile in squared radius and axial position. -/
noncomputable def cutoffProfile (p : ℝ × ℝ) : ℝ :=
  SmoothCutoffs.cutoff (16 * p.1) * SmoothCutoffs.cutoff (4 * p.2)

/-- The cutoff profile is smooth. -/
theorem cutoffProfile_contDiff : ContDiff ℝ ∞ cutoffProfile :=
  (SmoothCutoffs.cutoff_contDiff.comp (contDiff_const.mul contDiff_fst)).mul
    (SmoothCutoffs.cutoff_contDiff.comp (contDiff_const.mul contDiff_snd))

/-- The explicit spatial cutoff used in both the potential and the pressure. -/
noncomputable def spatialCutoff (x : ℝ^3) : ℝ :=
  cutoffProfile (radialSquare x, x 2)

/-- The spatial cutoff is smooth. -/
theorem spatialCutoff_contDiff : ContDiff ℝ ∞ spatialCutoff :=
  cutoffProfile_contDiff.comp (radialSquare_contDiff.prodMk (projection 2).contDiff)

/-- The closed support cylinder, of radius `1/4` and height `1/2`. -/
noncomputable def supportCylinder : Set ℝ^3 :=
  {x | radialSquare x ≤ 1 / 16 ∧ |x 2| ≤ 1 / 4}

/-- The support cylinder is closed. -/
theorem isClosed_supportCylinder : IsClosed supportCylinder :=
  (isClosed_le radialSquare_contDiff.continuous continuous_const).inter
    (isClosed_le (projection 2).continuous.abs continuous_const)

/-- The support cylinder is compact. -/
theorem isCompact_supportCylinder : IsCompact supportCylinder := by
  convert! AxisymmetricFields.isCompact_cylinder (1 / 32) (1 / 4) using 1
  ext x
  simp only [supportCylinder, Set.mem_ofPred_eq, AxisymmetricFields.radialEnergy, radialSquare]
  constructor <;> exact fun hx ↦ ⟨by linarith [hx.1], hx.2⟩

/-- The spatial cutoff is supported in the support cylinder. -/
theorem spatialCutoff_support_subset : Function.support spatialCutoff ⊆ supportCylinder := by
  intro x hx
  have hprod : SmoothCutoffs.cutoff (16 * radialSquare x) *
      SmoothCutoffs.cutoff (4 * x 2) ≠ 0 := hx
  have hr : 16 * radialSquare x < 1 := by
    by_contra h
    exact (mul_ne_zero_iff.mp hprod).1
      (SmoothCutoffs.cutoff_zero_of_one_le (le_of_not_gt h))
  have hz : |4 * x 2| < 1 := by
    by_contra h
    exact (mul_ne_zero_iff.mp hprod).2
      (SmoothCutoffs.cutoff_zero_of_one_le_abs (le_of_not_gt h))
  simp only [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at hz
  exact ⟨by linarith, by linarith⟩

/-- Every coordinate of a point of the support cylinder is at most `1/4` in size. -/
theorem supportCylinder_coordinate_bound {x : ℝ^3} (hx : x ∈ supportCylinder)
    (i : Fin 3) : |x i| ≤ 1 / 4 := by
  have hr : (x 0) ^ 2 + (x 1) ^ 2 ≤ 1 / 16 := hx.1
  fin_cases i
  · exact abs_le_of_sq_le_sq (show x 0 ^ 2 ≤ (1 / 4) ^ 2 by nlinarith [sq_nonneg (x 1)])
      (by norm_num)
  · exact abs_le_of_sq_le_sq (show x 1 ^ 2 ≤ (1 / 4) ^ 2 by nlinarith [sq_nonneg (x 0)])
      (by norm_num)
  · exact hx.2

/-- An open cylinder on which the cutoff is identically one. -/
noncomputable def plateau : Set ℝ^3 := {x | radialSquare x < 1 / 32 ∧ |x 2| < 1 / 8}

/-- The origin lies in the plateau. -/
theorem zero_mem_plateau : (0 : ℝ^3) ∈ plateau := by
  norm_num [plateau, radialSquare]

/-- The spatial cutoff equals one near every point of the open plateau. -/
private theorem spatialCutoff_eventually_one {x : ℝ^3} (hx : x ∈ plateau) :
    spatialCutoff =ᶠ[𝓝 x] (fun _ ↦ 1) := by
  have hopen : IsOpen plateau :=
    (isOpen_lt radialSquare_contDiff.continuous continuous_const).inter
      (isOpen_lt (projection 2).continuous.abs continuous_const)
  filter_upwards [hopen.mem_nhds hx] with y hy
  have hr : |16 * radialSquare y| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (radialSquare_nonneg y))]
    linarith [hy.1]
  have hz : |4 * y 2| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    linarith [hy.2]
  simp only [spatialCutoff, cutoffProfile, SmoothCutoffs.cutoff_one_of_abs_le hr,
    SmoothCutoffs.cutoff_one_of_abs_le hz, one_mul]

/-- The plateau lies in the inner cube `|xᵢ| < 3/4`. -/
theorem plateau_subset_innerCube : plateau ⊆ PeriodicLocalization.innerCube (1 / 4) := by
  intro x hx i
  have hb : x ∈ supportCylinder := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have := supportCylinder_coordinate_bound hb i
  linarith

/-- The Cartesian potential multiplied by the spatial cutoff, before any curl. -/
noncomputable def cutPotential (A : VelocityField) : VelocityField :=
  fun z ↦ spatialCutoff z.2 • A z

/-- The pressure multiplied by the spatial cutoff. -/
noncomputable def cutPressure (p : PressureField) : PressureField :=
  fun z ↦ spatialCutoff z.2 * p z

/-- The curl of the cut potential. -/
noncomputable def cutVelocity (A : VelocityField) : VelocityField :=
  SpatialCurl.spatialCurl (cutPotential A)

/-- The cut potential is supported in the cube of half-width `1/4`. -/
theorem cutPotential_supported (A : VelocityField) :
    PeriodicLocalization.SupportedInCube (1 / 4) (cutPotential A) := by
  intro z hz i
  have hc : spatialCutoff z.2 ≠ 0 := fun h ↦ hz (by simp only [cutPotential, h, zero_smul])
  exact supportCylinder_coordinate_bound (spatialCutoff_support_subset hc) i

/-- The cut pressure is supported in the cube of half-width `1/4`. -/
private theorem cutPressure_supported (p : PressureField) :
    PeriodicLocalization.SupportedInCube (1 / 4) (cutPressure p) := by
  intro z hz i
  have hc : spatialCutoff z.2 ≠ 0 := fun h ↦ hz (by simp only [cutPressure, h, zero_mul])
  exact supportCylinder_coordinate_bound (spatialCutoff_support_subset hc) i

/-- At each time the cut velocity is supported in the support cylinder. -/
theorem cutVelocity_tsupport (A : VelocityField) (t : ℝ) :
    tsupport (fun x ↦ cutVelocity A (t, x)) ⊆ supportCylinder :=
  (Core.SpatialCurl.tsupport_curl_cutoff_subset spatialCutoff (fun x ↦ A (t, x))).trans
    (closure_minimal spatialCutoff_support_subset isClosed_supportCylinder)

/-- The lattice sum of the cut potential. -/
noncomputable def periodicPotential (A : VelocityField) : VelocityField :=
  PeriodicLocalization.periodize (cutPotential A)

/-- The curl of the periodized potential. -/
noncomputable def periodicVelocity (A : VelocityField) : VelocityField :=
  SpatialCurl.spatialCurl (periodicPotential A)

/-- The lattice sum of the cut pressure. -/
noncomputable def periodicPressure (p : PressureField) : PressureField :=
  PeriodicLocalization.periodize (cutPressure p)

/-- The periodized potential is smooth where the potential is. -/
private theorem periodicPotential_smoothOn {A : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ ∞ (periodicPotential A) (times ×ˢ (univ : Set ℝ^3)) :=
  PeriodicLocalization.contDiffOn_periodize (cutPotential_supported A)
    ((spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.smul hA)

/-- The periodized velocity is smooth where the potential is. -/
theorem periodicVelocity_smoothOn {A : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ ∞ (periodicVelocity A) (times ×ˢ (univ : Set ℝ^3)) :=
  SpatialCurl.contDiffOn_spatialCurl (periodicPotential_smoothOn hA) (by simp)

/-- The periodized pressure is smooth where the pressure is. -/
theorem periodicPressure_smoothOn {p : PressureField} {times : Set ℝ}
    (hp : ContDiffOn ℝ ∞ p (times ×ˢ (univ : Set ℝ^3))) :
    ContDiffOn ℝ ∞ (periodicPressure p) (times ×ˢ (univ : Set ℝ^3)) :=
  PeriodicLocalization.contDiffOn_periodize (cutPressure_supported p)
    ((spatialCutoff_contDiff.comp contDiff_snd).contDiffOn.mul hp)

/-- The periodized velocity has unit spatial periods. -/
theorem periodicVelocity_periodic (A : VelocityField) (times : Set ℝ) :
    UnitSpatialPeriodsOn times (periodicVelocity A) :=
  SpatialCurl.spatialCurl_periodic
    (PeriodicLocalization.unitSpatialPeriodsOn_periodize (cutPotential A) times)

/-- The periodized pressure has unit spatial periods. -/
theorem periodicPressure_periodic (p : PressureField) (times : Set ℝ) :
    UnitSpatialPeriodsOn times (periodicPressure p) :=
  PeriodicLocalization.unitSpatialPeriodsOn_periodize (cutPressure p) times

/-- The periodized velocity is divergence free. -/
theorem periodicVelocity_divergence_free {A : VelocityField} {times : Set ℝ}
    (hA : ContDiffOn ℝ ∞ A (times ×ˢ (univ : Set ℝ^3))) {t : ℝ}
    (ht : t ∈ times) (x : ℝ^3) : spatialDivergence (periodicVelocity A) t x = 0 :=
  SpatialCurl.spatialDivergence_spatialCurl_on
    ((periodicPotential_smoothOn hA).of_le (by simp)) ht x

/-- Throughout the central no-overlap cube, periodization agrees locally
with the cut field, including its cutoff derivative terms. -/
theorem periodicVelocity_eventuallyEq_cut (A : VelocityField) {z : SpaceTime}
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicVelocity A =ᶠ[𝓝 z] cutVelocity A :=
  SpatialCurl.spatialCurl_eventuallyEq
    (PeriodicLocalization.periodize_eventuallyEq (cutPotential_supported A) hz)

/-- Over the inner cube the periodized pressure equals the cut pressure. -/
theorem periodicPressure_eventuallyEq_cut (p : PressureField) {z : SpaceTime}
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicPressure p =ᶠ[𝓝 z] cutPressure p :=
  PeriodicLocalization.periodize_eventuallyEq (cutPressure_supported p) hz

/-- Near the plateau the cut potential equals the potential. -/
theorem cutPotential_eventuallyEq (A : VelocityField) {z : SpaceTime}
    (hz : z.2 ∈ plateau) : cutPotential A =ᶠ[𝓝 z] A := by
  have he := (spatialCutoff_eventually_one hz).comp_tendsto continuous_snd.continuousAt
  filter_upwards [he] with w hw
  change spatialCutoff w.2 = 1 at hw
  simp only [cutPotential, hw, one_smul]

/-- Near the plateau the cut pressure equals the pressure. -/
theorem cutPressure_eventuallyEq (p : PressureField) {z : SpaceTime}
    (hz : z.2 ∈ plateau) : cutPressure p =ᶠ[𝓝 z] p := by
  have he := (spatialCutoff_eventually_one hz).comp_tendsto continuous_snd.continuousAt
  filter_upwards [he] with w hw
  change spatialCutoff w.2 = 1 at hw
  simp only [cutPressure, hw, one_mul]

end

end NavierStokes.SpatialLocalization
