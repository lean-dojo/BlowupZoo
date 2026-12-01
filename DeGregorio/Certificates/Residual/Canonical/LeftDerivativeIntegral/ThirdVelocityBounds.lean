/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

import Mathlib.Analysis.Real.Pi.Bounds
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.SourceVariation
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.SupportVariation
public import DeGregorio.Certificates.Residual.Canonical.LeftDerivativeIntegral.VelocityPrimitive
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.Range

/-!
# Regular third-velocity control on the left half

The checked source values at the existing midpoints, a reflected source
translation estimate, and the exact support terms control the regular
third derivative. The spline jump logarithms remain separate.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral

open LeftNormalizedIntegral

/-- The regular third velocity changes by at most `1/1100` over a half cell. -/
theorem abs_candidateRegularThirdVelocity_sub_le {x m : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 5) (hm : m ∈ Icc (0 : ℝ) 5)
    (hxm : |x - m| ≤ 1 / 1600) :
    |candidateRegularThirdVelocity x - candidateRegularThirdVelocity m| ≤ 1 / 1100 := by
  have hs := abs_velocityThirdSource_sub_le hx hm hxm
  have hb := abs_candidateSupportThirdBoundary_sub_le hx hm
  unfold candidateRegularThirdVelocity
  rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).2
  have he :
      velocityThirdSource GlobalReplay.candidateSlopes x + candidateSupportThirdBoundary x -
        (velocityThirdSource GlobalReplay.candidateSlopes m + candidateSupportThirdBoundary m) =
      (velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes m) +
        (candidateSupportThirdBoundary x - candidateSupportThirdBoundary m) := by ring
  rw [he]
  have ht := abs_add_le
    (velocityThirdSource GlobalReplay.candidateSlopes x -
      velocityThirdSource GlobalReplay.candidateSlopes m)
    (candidateSupportThirdBoundary x - candidateSupportThirdBoundary m)
  linarith [Real.pi_gt_three]

private theorem abs_regular_third_le_interior {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 5) :
    |candidateRegularThirdVelocity x| ≤ 11 / 10 := by
  obtain ⟨i, hi⟩ := referenceMesh.exists_mem_panel_of_mem_Icc (by norm_num)
    (show x ∈ Icc (referenceMesh.knot 0) (referenceMesh.knot (Fin.last 8000)) by
      rw [referenceMesh_endpoints.1, referenceMesh_endpoints.2]
      exact ⟨hx.1.le, by linarith [hx.2]⟩)
  have hil : (i.val : ℝ) / 800 ≤ x := hi.1
  have hiv : i.val < 4000 := by exact_mod_cast (show (i.val : ℝ) < 4000 by linarith [hx.2])
  have hmid := referenceMidpoint_mem_panel i
  have hml : (0 : ℝ) ≤ (referenceMidpointQ i : ℝ) :=
    (mem_support_of_mem_referencePanel i ⟨hmid.1.le, hmid.2.le⟩).1
  have hmr : (referenceMidpointQ i : ℝ) ≤ 5 := by
    have hu : (referenceMidpointQ i : ℝ) ≤ (i.val + 1 : ℝ) / 800 := by
      simpa only [referenceMesh, StrictKnotMesh.panelRight, StrictKnotMesh.knot,
        Fin.val_succ, Nat.cast_add, Nat.cast_one] using hmid.2.le
    have hv : (i.val : ℝ) + 1 ≤ 4000 := by exact_mod_cast (show i.val + 1 ≤ 4000 by omega)
    linarith
  have hs := abs_velocityThirdSource_sub_le ⟨hx.1.le, hx.2.le⟩ ⟨hml, hmr⟩
    (abs_sub_referenceMidpoint_le i hi)
  have hm := ThirdSource.abs_thirdSource_midpoint_le i
  have hsabs : |velocityThirdSource GlobalReplay.candidateSlopes x| ≤ 21 / 10 := by
    have ht := abs_add_le
      (velocityThirdSource GlobalReplay.candidateSlopes x -
        velocityThirdSource GlobalReplay.candidateSlopes (referenceMidpointQ i))
      (velocityThirdSource GlobalReplay.candidateSlopes (referenceMidpointQ i))
    rw [sub_add_cancel] at ht
    linarith [abs_sub_referenceMidpoint_le i hi]
  have hb := abs_candidateSupportThirdBoundary_le ⟨hx.1.le, hx.2.le⟩
  unfold candidateRegularThirdVelocity
  rw [abs_div, abs_of_pos Real.pi_pos]
  apply (div_le_iff₀ Real.pi_pos).2
  have ht := abs_add_le (velocityThirdSource GlobalReplay.candidateSlopes x)
    (candidateSupportThirdBoundary x)
  linarith [Real.pi_gt_three]

/-- Continuity extends the regular third-velocity bound across all knots and the origin. -/
theorem abs_candidateRegularThirdVelocity_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 5) :
    |candidateRegularThirdVelocity x| ≤ 11 / 10 := by
  have hc : closure (Ioo (0 : ℝ) 5) = Icc (0 : ℝ) 5 :=
    closure_Ioo (by norm_num)
  apply le_on_closure (f := fun y ↦ |candidateRegularThirdVelocity y|)
    (g := fun _ ↦ (11 / 10 : ℝ)) (x := x)
    (fun y hy ↦ abs_regular_third_le_interior hy)
    (by rw [hc]; exact continuousOn_candidateRegularThirdVelocity_left_half.abs)
    continuousOn_const (by rwa [hc])

end DeGregorio.Certificates.Residual.Convolution.LeftDerivativeIntegral
