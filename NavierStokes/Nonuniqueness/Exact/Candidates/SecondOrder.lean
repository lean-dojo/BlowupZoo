/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.HessianWeakDerivatives
public import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.IsolatedPoint.SecondOrder

/-!
# `H²_loc` for fields that are `C²` away from the origin

## Motivation

Assumption 1 of arXiv:2509.25116v3 (p. 6) asks `Ū, v̄ ∈ C^∞_σ(ℝ³ ∖ {0}) ∩ H²_loc`. The fields of
the spectral basis are smooth away from the origin and only Lipschitz at the origin. Are they
in `H²_loc`?

## The idea

Yes, when their classical second derivatives are square integrable. A point is removable for
`W^{2,2}_loc` in dimension three: a continuous field that is `C²` off the origin, with its
classical gradient and Hessian in `L²(ℝ³)`, has every component in `H²_loc`. The scalar second
partial derivatives of a component are coordinates of the Hessian wherever the field is `C²`.

## Main results

* `isLocallyWkpOn_two_component_of_hessian` (scope: all continuous fields on `ℝ³` that are `C²`
  off the origin with gradient and Hessian in `L²`): every component is in `H²_loc(ℝ³)`.

## Relations

It is `SobolevSpace.isLocallyWkpOn_two_of_contDiffAt_off_zero` (staged in `Upstream/`) with
level 8's `memLp_partialDeriv_component_of_memLp_fderiv` and
`memLp_two_secondPartialDeriv_component_of_hessian`. Level 8 has the hypotheses for its three
layouts: `CandidateCoefficients.memLp_two_hessian_cartesianVelocity` for the profile, and
`DecayingFieldBounds` for the decaying fields. `Candidates/ApproximateSolution.lean` applies it to
the November profile and eigenfunction.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal

/-- The operator norm on `ℝ^3 →L[ℝ] ℝ^3`. -/
local instance secondOrderOpNormedAddCommGroup : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on `ℝ^3 →L[ℝ] ℝ^3`, for the operator norm. -/
local instance secondOrderOpNormedSpace : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The operator norm on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`, where Hessians live. -/
local instance secondOrderBilinNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The real scalar action on the bilinear maps `ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3`. -/
local instance secondOrderBilinNormedSpace :
    NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] ℝ^3) := inferInstance

/-- **`H²_loc` from a square integrable Hessian.** A continuous field on `ℝ³` that is `C²` away
from the origin, with its classical gradient and Hessian in `L²(ℝ³)`, has every component in
`H²_loc(ℝ³)`. -/
theorem isLocallyWkpOn_two_component_of_hessian {U : ℝ^3 → ℝ^3} (hc : Continuous U)
    (hU : ∀ {x : ℝ^3}, x ≠ 0 → ContDiffAt ℝ 2 U x) (hD : MemLp (fderiv ℝ U) 2 volume)
    (hH : MemLp (fderiv ℝ (fderiv ℝ U)) 2 volume) (i : Fin 3) :
    IsLocallyWkpOn 2 2 univ fun ξ ↦ U ξ i := by
  have hci : Continuous fun ξ ↦ U ξ i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hc
  refine isLocallyWkpOn_two_of_contDiffAt_off_zero (n := 2) (fun x hx ↦ ?_)
    (fun V hV hcompact ↦ ?_) (fun j V _ _ ↦ ?_) (fun j k V _ _ ↦ ?_)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (hU hx)
  · obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hci.continuousOn
    have hfin : IsFiniteMeasure (domainMeasure 3 V) :=
      ⟨by
        rw [domainMeasure, Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hcompact.measure_lt_top⟩
    exact MemLp.of_bound hci.aestronglyMeasurable C
      ((ae_restrict_iff' hV.measurableSet).2
        (Filter.Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)))
  · exact (memLp_partialDeriv_component_of_memLp_fderiv
      (fun hx ↦ (hU hx).differentiableAt (by norm_num)) hD i j).restrict V
  · exact (memLp_two_secondPartialDeriv_component_of_hessian hU hH i j k).restrict V

end NavierStokes.SpectralProfile
