/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureChecks
public import DeGregorio.Stability.Refined.Canonical.CurvatureReplay
public import DeGregorio.Stability.Refined.Canonical.ThirdJetChecks

/-!
# The canonical comparison nodes are ordered

The exact coarse-panel checks bound the weighted-curvature derivative
factor throughout each closed panel. Continuity across spline knots and
the mean value theorem then order every consecutive pair of fine nodes.
The comparison uses precisely the prescribed 360000 affine pieces.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open Profiles Set

/-- The weighted-curvature factor is nonnegative on every comparison panel. -/
private theorem weightedCurvatureFactor_nonneg (i : Fin 8000)
    (hi : 400 ≤ i.val) (hi' : i.val < 7600) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    0 ≤ weightedCurvatureFactor x :=
  weightedCurvatureFactor_nonneg_of_check third_jet_bound_check i hi hi'
    (curvature_factor_check i hi hi') hx

/-- All 360000 consecutive inequalities hold for the canonical comparison nodes. -/
theorem nodal_mono :
    ∀ i < 360000, Comparison.nodalValue i ≤ Comparison.nodalValue (i + 1) :=
  nodal_mono_of_coarse_factors fun i hi hi' _ hx ↦
    weightedCurvatureFactor_nonneg i hi hi' ⟨hx.1.le, hx.2.le⟩

end DeGregorio.Stability.Refined.Canonical
