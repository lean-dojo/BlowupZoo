/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Convolution.CurvatureVariation
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.Curvature

/-!
# From midpoint controls to continuum residual variation

Differentiating the residual cancels the reaction and transport first-jet
terms. The remaining expression is `U'' P - (c x + U) P''`. Its variation
uses the source-weighted curvature bound, retaining the support endpoint's
vanishing factor and the checked transport-times-third-jet product.
-/

@[expose] public section

noncomputable section

open Set CAS.Splines CAS.Continuum RationalInterval
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Curvature
  (referencePanel_ne_knot neg_referencePanel_ne_knot)
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le candidateCenteredCoefficients_two)

namespace DeGregorio.Certificates.Residual.Convolution

private theorem remainder_check_spec (i : Fin 8000)
    (hi : remainderCheck i = true) :
    sharpSourceCheck i.val = true ∧
      (midpointReaction i).absMax ≤ 29 / 10 ∧
      (midpointTransport i).absMax ≤ 9 ∧
      (midpointResidualDeriv i).absMax ≤ 13 / 10000 ∧
      (midpointTransportThird i).absMax ≤ 3 / 5 := by
  simpa only [remainderCheck, Bool.and_eq_true, decide_eq_true_eq] using hi

/-- Midpoint reaction control extends over the whole closed panel. -/
theorem abs_candidate_reaction_le (i : Fin 8000)
    (hi : remainderCheck i = true) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x| ≤
      3 := by
  have hm := referenceMidpoint_mem_panel i
  have hd := abs_candidate_velocity_deriv_sub_le (mem_support_of_mem_referencePanel i hx)
    (mem_support_of_mem_referencePanel i ⟨hm.1.le, hm.2.le⟩) (abs_sub_referenceMidpoint_le i hx)
  have hmid := (abs_le_absMax (midpointReaction_sound i)).trans
    (show ((midpointReaction i).absMax : ℝ) ≤ 29 / 10 by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (remainder_check_spec i hi).2.1)
  have ht := abs_add_le
    (candidateNormalization +
      deriv (interpolatedVelocity GlobalReplay.candidateSlopes) (referenceMidpointQ i))
    (deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x -
      deriv (interpolatedVelocity GlobalReplay.candidateSlopes) (referenceMidpointQ i))
  rw [show ∀ a b c : ℝ, (a + b) + (c - b) = a + c by intros; cas] at ht
  linarith

/-- The transport displacement is controlled by the reaction on the closed panel. -/
theorem abs_candidate_transport_sub_le (i : Fin 8000)
    (hi : remainderCheck i = true) {x m : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i))
    (hm : m ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |(candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) -
      (candidateNormalization * m + interpolatedVelocity GlobalReplay.candidateSlopes m)| ≤
      3 * |x - m| := by
  let b (y : ℝ) := candidateNormalization * y +
    interpolatedVelocity GlobalReplay.candidateSlopes y
  have hb (y : ℝ) : HasDerivAt b
      (candidateNormalization + deriv (interpolatedVelocity GlobalReplay.candidateSlopes) y) y := by
    have huc := contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes
    have hu := (huc.differentiable_one y).hasDerivAt
    convert ((hasDerivAt_id y).const_mul candidateNormalization).fun_add hu using 1 <;>
      simp only [b, id_eq, mul_one]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hb y).differentiableAt)
    (fun y hy ↦ show ‖deriv b y‖ ≤ (3 : ℝ) by
      rw [(hb y).deriv, Real.norm_eq_abs]
      exact abs_candidate_reaction_le i hi hy)
    (convex_Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) hm hx
  simpa only [Real.norm_eq_abs] using h

/-- The affine second jet changes by its constant third jet times the displacement. -/
theorem candidate_second_jet_sub (i : Fin 8000) (x m : ℝ) :
    (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x -
      (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval m =
      (candidateCenteredCoefficients 3 i 0 : ℝ) * (x - m) := by
  have he (y : ℝ) := candidateCenteredCoefficients_sound 2 i (y - (referenceMidpointQ i : ℝ))
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sub_add_cancel,
    Fin.sum_univ_four, candidateCenteredCoefficients_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_zero, pow_zero, pow_one, mul_one, zero_mul, add_zero] at he
  have hthird : candidateCenteredCoefficients 3 i 0 =
      6 * candidateCenteredCoefficients 0 i 3 := by
    change differentiateCubicCoefficients (candidateCenteredCoefficients 2 i) 0 = _
    simp [differentiateCubicCoefficients, candidateCenteredCoefficients_two]
  rw [he x, he m, hthird, Rat.cast_mul, Rat.cast_ofNat]
  cas

/-- The classical derivative on an open panel is the cancellation expression. -/
theorem hasDerivAt_candidatePanelResidual (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (candidatePanelResidual i)
      (deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x *
          (profilePanel GlobalReplay.candidateSlopes i).eval x -
        (candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x) *
          (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval x) x := by
  have huc := contDiff_one_interpolatedVelocity GlobalReplay.candidateSlopes
  have hu := (huc.differentiable_one x).hasDerivAt
  have he : deriv (interpolatedVelocity GlobalReplay.candidateSlopes) =
      PDE.Analysis.hilbertPV (interpolatedProfile GlobalReplay.candidateSlopes) :=
    funext fun y ↦ (hasDerivAt_interpolatedVelocity GlobalReplay.candidateSlopes y).deriv
  have hdu : DifferentiableAt ℝ (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) x := by
    rw [he]
    exact (hasDerivAt_hilbertPV_interpolatedProfile GlobalReplay.candidateSlopes x
      (referencePanel_ne_knot i hx) (neg_referencePanel_ne_knot i hx)).differentiableAt
  have h := ((hdu.hasDerivAt.const_add candidateNormalization).mul
    ((profilePanel GlobalReplay.candidateSlopes i).hasDerivAt x)).fun_sub
    ((((hasDerivAt_id x).const_mul candidateNormalization).fun_add hu).mul
      ((profilePanel GlobalReplay.candidateSlopes i).derivative.hasDerivAt x))
  convert h using 1
  all_goals cas

/-- The checked midpoint controls and the source-weighted logarithmic modulus bound
the candidate residual derivative on every open panel, including the support panel. -/
theorem abs_deriv_candidatePanelResidual_le_of_checked
    (hc : ∀ i : Fin 8000, remainderCheck i = true) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |deriv (candidatePanelResidual i) x| ≤ (1 / 80 : ℝ) := by
  let p (y : ℝ) := (profilePanel GlobalReplay.candidateSlopes i).eval y
  let q (y : ℝ) := (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.eval y
  let b (y : ℝ) := candidateNormalization * y +
    interpolatedVelocity GlobalReplay.candidateSlopes y
  let v (y : ℝ) := deriv (deriv (interpolatedVelocity GlobalReplay.candidateSlopes)) y
  let m : ℝ := referenceMidpointQ i
  have hsource (j : Fin 8000) : sharpSourceCheck j.val = true :=
    (remainder_check_spec j (hc j)).1
  have hxc : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := ⟨hx.1.le, hx.2.le⟩
  have hm := referenceMidpoint_mem_panel i
  have hxm : |x - m| ≤ 1 / 1600 := abs_sub_referenceMidpoint_le i hxc
  have hd : |v m * p m - b m * q m| ≤ 13 / 10000 :=
    (abs_le_absMax (midpointResidualDeriv_sound i)).trans (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (remainder_check_spec i (hc i)).2.2.2.1)
  have hvp : |p x * (v x - v m)| ≤ 83 / 10000 := by
    rw [abs_mul]
    exact abs_candidate_jet_mul_curvature_sub_le hsource i hx
  have hv : |v m| ≤ 2 := by
    have h := Stability.Nonlocal.Canonical.Convolution.CurvatureBounds.candidateCurvature_mem i
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hp : |p x - p m| ≤ 501 / 800000 := by
    have h := abs_candidate_jet_sub_le i hxc ⟨hm.1.le, hm.2.le⟩
    linarith
  have hvdp : |v m * (p x - p m)| ≤ 501 / 400000 := by
    rw [abs_mul]
    have h := mul_le_mul hv hp (abs_nonneg _) (by norm_num)
    norm_num at h ⊢
    exact h
  have hq : |q x| ≤ 13 / 25 := abs_candidate_second_jet_le_of_checked i (hsource i) hxc
  have hb : |b x - b m| ≤ 3 / 1600 := by
    have h := abs_candidate_transport_sub_le i (hc i) hxc ⟨hm.1.le, hm.2.le⟩
    linarith
  have hqdb : |q x * (b x - b m)| ≤ 39 / 40000 := by
    rw [abs_mul]
    have h := mul_le_mul hq hb (abs_nonneg _) (by norm_num)
    norm_num at h ⊢
    exact h
  have hbt : |b m * (candidateCenteredCoefficients 3 i 0 : ℝ)| ≤ 3 / 5 :=
    (abs_le_absMax (midpointTransportThird_sound i)).trans (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr (remainder_check_spec i (hc i)).2.2.2.2)
  have hbdq : |b m * (q x - q m)| ≤ 3 / 8000 := by
    dsimp only [q]
    rw [candidate_second_jet_sub, ← mul_assoc, abs_mul]
    have h := mul_le_mul hbt hxm (abs_nonneg _) (by norm_num)
    norm_num at h ⊢
    exact h
  have ht : |v x * p x - b x * q x| ≤
      |v m * p m - b m * q m| +
        (|p x * (v x - v m)| + |v m * (p x - p m)|) +
        (|q x * (b x - b m)| + |b m * (q x - q m)|) := by
    have he : v x * p x - b x * q x =
        ((v m * p m - b m * q m) +
          (p x * (v x - v m) + v m * (p x - p m))) -
          (q x * (b x - b m) + b m * (q x - q m)) := by cas
    rw [he]
    calc
      _ ≤ |(v m * p m - b m * q m) +
          (p x * (v x - v m) + v m * (p x - p m))| +
          |q x * (b x - b m) + b m * (q x - q m)| := abs_sub _ _
      _ ≤ _ := by
        grw [abs_add_le, abs_add_le, abs_add_le]
  rw [(hasDerivAt_candidatePanelResidual i hx).deriv]
  change |v x * p x - b x * q x| ≤ _
  linarith

end DeGregorio.Certificates.Residual.Convolution
