module

public import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Removing a radial cutoff under an integral

## Motivation
Can a cutoff be removed after restricting the integral to a domain, without changing the radius?

## The idea
The cutoff is bounded by one and eventually equals one at each point. Apply dominated convergence.

## Main results
* `PDE.Analysis.tendsto_integral_radialCutoff_smul` (all): vector densities, arbitrary measures.

## Relations
Extends `PDE.Analysis.tendsto_integral_radialCutoff_mul` from volume and integral radii.

## What stays open
This says nothing about terms with derivatives of the cutoff.
-/

public section

open MeasureTheory Filter Topology SobolevSpace SobolevSpace.Approximation

namespace PDE.Analysis

/-- Removing a radial cutoff from an integrable vector density preserves its integral in the
limit along all real radii, also for a restricted measure. -/
theorem tendsto_integral_radialCutoff_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure (ℝ^n)} {g : ℝ^n → E} (hg : Integrable g μ) :
    Tendsto (fun R : ℝ ↦ ∫ y, radialCutoff R y • g y ∂μ) atTop (𝓝 (∫ y, g y ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
    (.of_forall fun R ↦ (radialCutoff_contDiff R).continuous.aestronglyMeasurable.smul
      hg.aestronglyMeasurable) ?_ hg.norm ?_
  · exact .of_forall fun R ↦ .of_forall fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (radialCutoff_mem_Icc R y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_mem_Icc R y).2
  · refine .of_forall fun y ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖y‖] with R hR
    rw [radialCutoff_eq_one ((norm_nonneg _).trans_lt hR) hR.le, one_smul]

end PDE.Analysis
