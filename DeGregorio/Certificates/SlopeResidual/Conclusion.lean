/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.SlopeResidual.Checks
public import DeGregorio.Profiles.Data.Replay
public import DeGregorio.Profiles.Reconstruction.Spline
public import CAS.CEGA
public meta import DeGregorio.Certificates.SlopeResidual.Checks
public meta import DeGregorio.Profiles.Data.Replay
public meta import DeGregorio.Profiles.Reconstruction.Spline

/-!
# From all node certificates to the exact-mesh slope error

The hypothesis is a checked claim at each of the 8001 nodes; `Global` proves
them from the full FloatLib replay and the integer residual checks. The target
solve uses the source-order values on the exact rational mesh.
-/

@[expose] public section

namespace DeGregorio.Profiles.GlobalReplay

open FloatLib.Floats.Formats.BinaryInterchange CAS.Splines HermiteSlopeSystem

/-- All certified rows imply a global error bound against the exact construction from
the source-order smoothed values. -/
theorem slope_error_of_nodes (hnode : ∀ i, CertifiedNode i) :
    ‖candidateSlopes - exactSlopes‖ ≤ slopeError := by
  change ‖realVector denominator slopeInteger -
    slopes referenceMesh EndpointReplay.sourceRoundedValues
      (backwardDifference EndpointReplay.sourceRoundedValues (1 / 800))‖ ≤ _
  have hstep : (meshStepNumerator : ℝ) / meshStepDenominator = (1 : ℝ) / 800 := by
    norm_num [meshStepNumerator, meshStepDenominator]
  rw [← hstep]
  exact slope_error_of_integer_rows (n := 7998) referenceMesh meshStepNumerator meshStepDenominator
    denominator residualBudget (by cega [fast])
    (fun i ↦ by
      rw [HermiteSlopeSystem.width, referenceMesh_panel_width]
      norm_num [meshStepNumerator, meshStepDenominator])
    valueInteger slopeInteger EndpointReplay.sourceRoundedValues
    (fun i ↦ (hnode i).value_eq) (fun i ↦ (hnode i).residual_bound)

end DeGregorio.Profiles.GlobalReplay
