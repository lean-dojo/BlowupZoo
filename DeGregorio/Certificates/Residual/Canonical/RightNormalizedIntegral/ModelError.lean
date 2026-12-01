/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Canonical.RightNormalizedIntegral.QuadraticModel
public import CAS.Continuum.Quadrature.MidpointSquare

/-!
# Error of the normalized quadratic residual model

The profile vanishes linearly at ten. Keeping this factor cancels the
normalizing denominator in the reaction error. The transport error has one
extra midpoint displacement, leaving a reciprocal panel-distance factor.
The resulting error is linear in the midpoint displacement, whose square has
an exact integral.
-/

@[expose] public noncomputable section

open MeasureTheory Set CAS.Splines
open DeGregorio.Profiles
open DeGregorio.Certificates.Residual.Convolution
open DeGregorio.Stability.Nonlocal.Canonical.Convolution
  (abs_sub_referenceMidpoint_le)

namespace DeGregorio.Certificates.Residual.RightNormalizedIntegral

/-- A panel before the last has a positive, explicitly known distance from ten. -/
private theorem panel_distance_le (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    ((7999 - i.val : ℕ) : ℝ) / 800 ≤ 10 - x := by
  have hi : i.val ≤ 7999 := by omega
  rw [Nat.cast_sub hi]
  rw [← panelLeftQ_cast, ← panelRightQ_cast] at hx
  simp only [panelLeftQ, panelRightQ] at hx
  push_cast at hx ⊢
  linarith [hx.2]

/-- The normalized error is bounded by a linear function of the midpoint displacement. -/
theorem abs_normalizedResidual_sub_model_le (i : Fin 8000)
    (hileft : 4000 ≤ i.val) (hiright : i.val < 7999) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    |candidateRightNormalizedResidual x - normalizedResidualModel i x| ≤
      (normalizedErrorSlope (7999 - i.val) : ℝ) * |x - (referenceMidpointQ i : ℝ)| := by
  let E : ℝ := curvatureRadius (7999 - i.val)
  let k : ℝ := (7999 - i.val : ℕ)
  let t : ℝ := x - (referenceMidpointQ i : ℝ)
  let r : ℝ := 10 - x
  let a : ℝ := candidateNormalization +
    deriv (interpolatedVelocity GlobalReplay.candidateSlopes) x
  let b : ℝ := candidateNormalization * x + interpolatedVelocity GlobalReplay.candidateSlopes x
  let p : ℝ := (profilePanel GlobalReplay.candidateSlopes i).eval x
  let q : ℝ := (profilePanel GlobalReplay.candidateSlopes i).derivative.eval x
  have hxc := Ioo_subset_Icc_self hx
  have hk : 0 < k := by
    dsimp only [k]
    exact_mod_cast (show 0 < 7999 - i.val by omega)
  have hdist : k / 800 ≤ r := panel_distance_le i hxc
  have hr : 0 < r := (by positivity : (0 : ℝ) < k / 800).trans_le hdist
  have hE : 0 ≤ E := by
    dsimp only [E, curvatureRadius]
    push_cast
    positivity
  have ht : |t| ≤ 1 / 1600 := abs_sub_referenceMidpoint_le i hxc
  have ht' : |t| ≤ r / (2 * k) := by
    apply ht.trans
    apply (le_div_iff₀ (by positivity : 0 < 2 * k)).mpr
    linarith
  have ha : |a - reactionModel i x| ≤ E * |t| :=
    abs_reaction_sub_model_le i hileft hiright hx
  have hb : |b - transportModel i x| ≤ E * t ^ 2 :=
    abs_transport_sub_model_le i hileft hiright hx
  have hp : |p| ≤ (501 / 500) * r := abs_candidate_jet_le_endpoint i hxc
  have hq : |q| ≤ 501 / 500 := abs_candidate_first_jet_le i hxc
  have hap := mul_le_mul ha hp (abs_nonneg _) (by positivity : 0 ≤ E * |t|)
  have hbq := mul_le_mul hb hq (abs_nonneg _) (by positivity : 0 ≤ E * t ^ 2)
  have hsecond :
      E * t ^ 2 * (501 / 500) ≤ (501 / 500) * E * (1 / (2 * k)) * |t| * r := by
    calc
      _ = (501 / 500) * E * |t| * |t| := by rw [← sq_abs t]; ring
      _ ≤ (501 / 500) * E * |t| * (r / (2 * k)) :=
        mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := by ring
  have hnum :
      |candidatePanelResidual i x - residualModel i x| ≤
        (501 / 500) * E * (1 + 1 / (2 * k)) * |t| * r := by
    have he : candidatePanelResidual i x - residualModel i x =
        (a - reactionModel i x) * p - (b - transportModel i x) * q := by
      dsimp only [candidatePanelResidual, residualModel, a, b, p, q]
      cas
    rw [he]
    have htriangle := abs_sub ((a - reactionModel i x) * p)
      ((b - transportModel i x) * q)
    simp only [abs_mul] at htriangle
    calc
      _ ≤ _ := htriangle
      _ ≤ E * |t| * ((501 / 500) * r) + E * t ^ 2 * (501 / 500) :=
        add_le_add hap hbq
      _ ≤ E * |t| * ((501 / 500) * r) +
          (501 / 500) * E * (1 / (2 * k)) * |t| * r := add_le_add le_rfl hsecond
      _ = _ := by ring
  rw [candidateRightNormalizedResidual_eq_panel i hx, normalizedResidualModel,
    ← sub_div, abs_div, abs_of_neg (by dsimp only [r] at hr; linarith : x - 10 < 0),
    neg_sub]
  apply (div_le_iff₀ hr).mpr
  have hs : (normalizedErrorSlope (7999 - i.val) : ℝ) =
      (501 / 500) * E * (1 + 1 / (2 * k)) := by
    simp only [normalizedErrorSlope, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_add, Rat.cast_one, Rat.cast_natCast, E, k]
  rw [hs]
  exact hnum

/-- Before the last panel, the model has no singular denominator on the closed panel. -/
theorem continuousOn_normalizedResidualModel (i : Fin 8000) (hi : i.val < 7999) :
    ContinuousOn (normalizedResidualModel i)
      (Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) := by
  apply ContinuousOn.div
    (show ContinuousOn (residualModel i) _ by
      unfold residualModel transportModel reactionModel
      fun_prop)
    (by fun_prop)
  intro x hx
  have hk : (0 : ℝ) < ((7999 - i.val : ℕ) : ℝ) / 800 := by
    have : 0 < (7999 - i.val : ℕ) := by omega
    positivity
  have hd := panel_distance_le i hx
  linarith

end DeGregorio.Certificates.Residual.RightNormalizedIntegral
