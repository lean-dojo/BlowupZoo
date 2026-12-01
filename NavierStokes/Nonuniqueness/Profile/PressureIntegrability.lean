/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PressureGradient
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import PDE.FDeriv.PartialDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PDE.Analysis.MeasureTheory.Lp.RadialPower.NearFar

/-!
# Finite pressure gradient energy

The punctured derivative bound is inverse-radius near the origin and inverse-cubic at
infinity, so it is square integrable in three dimensions. These are estimates for the
classical derivative representative. Identification with a weak derivative across the
origin is a separate obligation.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private theorem CandidateCoefficients.norm_fderiv_cartesianPressure_le_near {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ B.cartesianPressure x‖ ≤ (B.pressureGradientBudget / B.scale ^ 2) / ‖x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (B.norm_fderiv_cartesianPressure_le hscale hx).trans ?_
  calc
    _ ≤ B.pressureGradientBudget / (‖x‖ * B.scale ^ 2) :=
      div_le_div_of_nonneg_left B.pressureGradientBudget_nonneg (by positivity)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg ‖x‖)) hr.le)
    _ = _ := by ring

private theorem CandidateCoefficients.norm_fderiv_cartesianPressure_le_far {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ B.cartesianPressure x‖ ≤ B.pressureGradientBudget / ‖x‖ ^ 3 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine (B.norm_fderiv_cartesianPressure_le hscale hx).trans ?_
  apply div_le_div_of_nonneg_left B.pressureGradientBudget_nonneg (by positivity)
  nlinarith [mul_nonneg hr.le (sq_nonneg B.scale)]

/-- The classical pressure derivative representative belongs to whole-space `L²`. -/
theorem CandidateCoefficients.memLp_two_fderiv_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) :
    MemLp (fderiv ℝ B.cartesianPressure) 2 volume :=
  memLp_two_of_near_inv_radius_far_inv_cube
    (measurable_fderiv ℝ B.cartesianPressure).aestronglyMeasurable
    (by norm_num) (by norm_num) B.pressureGradientBudget_nonneg
    (fun _ hx _ ↦ B.norm_fderiv_cartesianPressure_le_near hscale hx)
    (fun _ hx _ ↦ B.norm_fderiv_cartesianPressure_le_far hscale hx)

/-- Every scalar pressure partial derivative has finite whole-space `L²` norm. -/
theorem CandidateCoefficients.memLp_two_partialDeriv_cartesianPressure {M L : ℕ}
    (B : CandidateCoefficients M L) (hscale : 0 < B.scale) (i : Fin 3) :
    MemLp (PDE.partialDeriv i B.cartesianPressure) 2 volume := by
  exact (B.memLp_two_fderiv_cartesianPressure hscale).continuousLinearMap_comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))

end NavierStokes.SpectralProfile
