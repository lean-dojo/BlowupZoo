/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.CurvatureModulus
public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.Transfer

/-!
# A quadratic transport model for the normalized residual

The model keeps the candidate's three velocity jets at each midpoint. Its
residual is a quartic polynomial divided by the distance to ten, so its square
can be bounded using rational arithmetic. The curvature modulus controls the
difference from the candidate throughout each open panel.
-/

@[expose] public noncomputable section

open Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Curvature
  (referencePanel_ne_knot neg_referencePanel_ne_knot)
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

local notation "uc" => interpolatedVelocity GlobalReplay.candidateSlopes

/-- The quadratic Taylor polynomial of the normalized transport at a paper midpoint. -/
def transportModel (i : Fin 8000) (x : ℝ) : ℝ :=
  let m : ℝ := referenceMidpointQ i
  candidateNormalization * m + uc m +
    (candidateNormalization + deriv uc m) * (x - m) +
      deriv (deriv uc) m / 2 * (x - m) ^ 2

/-- The reaction model is the derivative of the quadratic transport model. -/
def reactionModel (i : Fin 8000) (x : ℝ) : ℝ :=
  let m : ℝ := referenceMidpointQ i
  candidateNormalization + deriv uc m + deriv (deriv uc) m * (x - m)

/-- The model uses the exact panel polynomial, preserving the residual cancellation. -/
def residualModel (i : Fin 8000) (x : ℝ) : ℝ :=
  reactionModel i x * (profilePanel GlobalReplay.candidateSlopes i).eval x -
    transportModel i x * (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x

/-- The rational model for the right-normalized residual on a panel before the last. -/
def normalizedResidualModel (i : Fin 8000) (x : ℝ) : ℝ :=
  residualModel i x / (x - 10)

/-- Differentiating the quadratic transport gives the affine reaction. -/
private theorem hasDerivAt_transportModel (i : Fin 8000) (x : ℝ) :
    HasDerivAt (transportModel i) (reactionModel i x) x := by
  unfold transportModel reactionModel
  dsimp only
  generalize deriv uc (referenceMidpointQ i) = a
  generalize deriv (deriv uc) (referenceMidpointQ i) = v
  generalize uc (referenceMidpointQ i) = b
  cas

/-- The affine reaction has the candidate's midpoint curvature as its slope. -/
private theorem hasDerivAt_reactionModel (i : Fin 8000) (x : ℝ) :
    HasDerivAt (reactionModel i) (deriv (deriv uc) (referenceMidpointQ i)) x := by
  unfold reactionModel
  dsimp only
  generalize deriv uc (referenceMidpointQ i) = a
  generalize deriv (deriv uc) (referenceMidpointQ i) = v
  cas

private theorem hasDerivAt_candidateReaction (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (fun y ↦ candidateNormalization + deriv uc y) (deriv (deriv uc) x) x := by
  have he : deriv uc =
      PDE.Analysis.hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun y ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).deriv
  have hd : DifferentiableAt ℝ (deriv uc) x := by
    rw [he]
    exact (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes x
      (referencePanel_ne_knot i hx) (neg_referencePanel_ne_knot i hx)).differentiableAt
  exact hd.hasDerivAt.const_add candidateNormalization

/-- Integrating the curvature error once controls the affine reaction error. -/
theorem abs_reaction_sub_model_le (i : Fin 8000)
    (hileft : 4000 ≤ i.val) (hiright : i.val < 7999) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |candidateNormalization + deriv uc x - reactionModel i x| ≤
      (curvatureRadius (7999 - i.val) : ℝ) * |x - (referenceMidpointQ i : ℝ)| := by
  let g := fun y ↦ candidateNormalization + deriv uc y - reactionModel i y
  have hg (y : ℝ) (hy : y ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
      HasDerivAt g (deriv (deriv uc) y - deriv (deriv uc) (referenceMidpointQ i)) y :=
    (hasDerivAt_candidateReaction i hy).sub (hasDerivAt_reactionModel i y)
  have hm := Convolution.referenceMidpoint_mem_panel i
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y hy ↦ (hg y hy).differentiableAt)
    (fun y hy ↦ show ‖deriv g y‖ ≤ (curvatureRadius (7999 - i.val) : ℝ) by
      rw [(hg y hy).deriv, Real.norm_eq_abs]
      exact abs_curvature_sub_midpoint_le i hileft hiright hy)
    (convex_Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) hm hx
  have hz : g (referenceMidpointQ i) = 0 := by simp [g, reactionModel]
  simpa only [hz, sub_zero, Real.norm_eq_abs] using h

/-- A second mean-value estimate controls the quadratic transport error.
The bound deliberately uses `E |x-m|²`, which suffices for the integral budget. -/
theorem abs_transport_sub_model_le (i : Fin 8000)
    (hileft : 4000 ≤ i.val) (hiright : i.val < 7999) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |candidateNormalization * x + uc x - transportModel i x| ≤
      (curvatureRadius (7999 - i.val) : ℝ) * (x - (referenceMidpointQ i : ℝ)) ^ 2 := by
  let m : ℝ := referenceMidpointQ i
  let E : ℝ := curvatureRadius (7999 - i.val)
  let g := fun y ↦ candidateNormalization * y + uc y - transportModel i y
  have hE : 0 ≤ E := by
    dsimp only [E, curvatureRadius]
    push_cast
    positivity
  have hm := Convolution.referenceMidpoint_mem_panel i
  have hsub : uIcc m x ⊆ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    intro y hy
    rcases le_total m x with hmx | hxm
    · rw [uIcc_of_le hmx] at hy
      exact ⟨hm.1.trans_le hy.1, hy.2.trans_lt hx.2⟩
    · rw [uIcc_of_ge hxm] at hy
      exact ⟨hx.1.trans_le hy.1, hy.2.trans_lt hm.2⟩
  have hg (y : ℝ) : HasDerivAt g
      (candidateNormalization + deriv uc y - reactionModel i y) y := by
    have hu := (contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes).differentiable_one y
    convert (((hasDerivAt_id y).const_mul candidateNormalization).fun_add hu.hasDerivAt).fun_sub
      (hasDerivAt_transportModel i y) using 1 <;> simp only [g, id_eq, mul_one]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hg y).differentiableAt)
    (fun y hy ↦ show ‖deriv g y‖ ≤ E * |x - m| by
      rw [(hg y).deriv, Real.norm_eq_abs]
      exact (abs_reaction_sub_model_le i hileft hiright (hsub hy)).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hy) hE))
    (convex_uIcc m x) left_mem_uIcc right_mem_uIcc
  have hz : g m = 0 := by simp [g, m, transportModel]
  rw [hz, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at h
  exact h

/-- The coefficient of the linear error bound after normalization by `x-10`. -/
def normalizedErrorSlope (k : ℕ) : ℚ :=
  (501 / 500) * curvatureRadius k * (1 + 1 / (2 * k))

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
