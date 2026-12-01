/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict

public import BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity
import CAS.CEGA
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# Repacking a local solution as a partial run

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `Cdot_rigid`: The rigid part drops out: adding the same rotation `a x^⊥` to both velocity
  gradients `S₁` and `S₀` leaves `-ξ · S₁ η - S₀ ξ · η` and `ξ · S₁ η^⊥ - S₀ ξ^⊥ · η` unchanged.
* `crossed_unique`: There is at most one crossing: two slow times at which the over-tilt first
  reaches `1` are equal.
* `local_step_repack_core_aux_truncField`: `truncField` at time `t` depends on the velocity only
  through its value at `t`.
* `local_step_repack_core_aux_fderivU`: The derivative at the origin of `a ∇^⊥H + ∑ gᵢ` is `a` times
  the rotation plus the sum of the derivatives, since `∇^⊥H` is `x ↦ x^⊥` near the origin.
* `local_step_repack_core_aux_coef`: The amplitude coefficients `aCoef` and `bCoef` at time `t` only
  depend on the phase at `t`, the gradient `G` at `t` and `Aflat`.
* `local_step_repack_core_aux_bgG`: Backgrounds with the same temperature at `t` have the same
  gradient `G` at `t`, and with the same initial temperature they have the same `Aflat` and `σ`.
* `local_step_repack_core_aux_units`: For invertible `a` and `b`, `a b⁻¹` is invertible with inverse
  `b a⁻¹`.
* `local_step_repack_core_aux_cocy`: The cocycle identity `(a b⁻¹)(c b⁻¹)⁻¹ = a c⁻¹` for invertible
  `b` and `c`.
* `hasDerivAt_of_glued_angle`: Derivatives of an angle glued from `ψ₀`, a solution `q` of rate `υ`
  and its tangent line.
* `base_drive_Strue_zero`: The base layer feels no strain, `Strue 0 = 0`: beneath it there is only
  the rotating stirrer.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution
namespace Tower

open Layer ReducedSystem

/-- The rigid part drops out: adding the same rotation `a x^⊥` to both velocity gradients `S₁` and
`S₀` leaves `-ξ · S₁ η - S₀ ξ · η` and `ξ · S₁ η^⊥ - S₀ ξ^⊥ · η` unchanged. -/
theorem Cdot_rigid (a : ℝ) (ξ η : R2) (S₁ S₀ : R2 →L[ℝ] R2) :
    -inner ℝ ξ (a • perp η + S₁ η) - inner ℝ (a • perp ξ + S₀ ξ) η = -inner ℝ ξ (S₁ η) -
      inner ℝ (S₀ ξ) η ∧
    inner ℝ ξ (a • perp (perp η) + S₁ (perp η)) - inner ℝ (a • perp (perp ξ) + S₀ (perp ξ)) η =
      inner ℝ ξ (S₁ (perp η)) - inner ℝ (S₀ (perp ξ)) η := by
  constructor
  · rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
        inner_perp_left]
    simp; ring
  · rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left,
        perp_perp,
      perp_perp]
    simp

/-- There is at most one crossing: two slow times at which the over-tilt first reaches `1` are
equal. -/
theorem crossed_unique {κ : ℝ} {Pr : Profiles} (T'' : Tower.TowerData κ Pr) (k : ℕ) {sv sv' : ℝ}
    (h : Crossed T'' k sv)
    (h' : Crossed T'' k sv') : sv = sv' := by
  rcases lt_trichotomy sv sv' with hlt | heq | hgt
  · exact absurd h.2.2 (ne_of_lt (h'.2.1 sv ⟨h.1.le, hlt⟩))
  · exact heq
  · exact absurd h'.2.2 (ne_of_lt (h.2.1 sv' ⟨h'.1.le, hgt⟩))

/-- `truncField` at time `t` depends on the velocity only through its value at `t`. -/
theorem local_step_repack_core_aux_truncField (k l : ℕ) (u u' : ℝ → R2 → R2) (t : ℝ)
    (G : Analysis.Poly l) (h : u t = u' t) :
    Analysis.truncField k l u t G = Analysis.truncField k l u' t G := by
  unfold Analysis.truncField; rw [h]

/-- The derivative at the origin of `a ∇^⊥H + ∑ gᵢ` is `a` times the rotation plus the sum of the
derivatives, since `∇^⊥H` is `x ↦ x^⊥` near the origin. -/
theorem local_step_repack_core_aux_fderivU (Pr : Profiles) (a : ℝ) (k : ℕ) (g : ℕ → R2 → R2)
    (hg : ∀ i ∈ Finset.range k, DifferentiableAt ℝ (g i) 0) (v : R2) :
    fderiv ℝ (fun x ↦ a • perpGrad Pr.H x + ∑ i ∈ Finset.range k, g i x) 0 v =
      a • perp v + ∑ i ∈ Finset.range k, fderiv ℝ (g i) 0 v := by
  obtain ⟨hcore, hJ, -, -⟩ := steeringProfile_core_jets (Pr := Pr)
  have hpg : DifferentiableAt ℝ (perpGrad Pr.H) 0 := by
    have hev : (fun x ↦ perpGrad Pr.H x) =ᶠ[𝓝 0] fun x ↦ perp x :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))
        fun y hy ↦ (hcore y hy).1
    have hlin : DifferentiableAt ℝ (fun x : R2 ↦ perp x) 0 := by
      have : (fun x : R2 ↦ perp x) = fun x ↦
          (-((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0)) +
          (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1)) x := by
        funext x; simp [perp]
      rw [this]; exact (ContinuousLinearMap.differentiableAt _)
    exact (hev.differentiableAt_iff).2 hlin
  have h1 : HasFDerivAt (fun x ↦ a • perpGrad Pr.H x) (a • fderiv ℝ (perpGrad Pr.H) 0) 0 :=
    hpg.hasFDerivAt.const_smul a
  have h2 : HasFDerivAt (fun x ↦ ∑ i ∈ Finset.range k, g i x)
      (∑ i ∈ Finset.range k, fderiv ℝ (g i) 0) 0 :=
    HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt
  have h3 : HasFDerivAt (fun x ↦ a • perpGrad Pr.H x + ∑ i ∈ Finset.range k, g i x)
      (a • fderiv ℝ (perpGrad Pr.H) 0 + ∑ i ∈ Finset.range k, fderiv ℝ (g i) 0) 0 := h1.add h2
  rw [h3.fderiv]
  simp [hJ v]

/-- The amplitude coefficients `aCoef` and `bCoef` at time `t` only depend on the phase at `t`, the
gradient `G` at `t` and `Aflat`. -/
theorem local_step_repack_core_aux_coef {M : ℕ} (B B' : Background)
    (Xt Xt' : ℝ → Analysis.Poly M) (t : ℝ)
    (hX : Xt t = Xt' t) (hG : B.G t = B'.G t) (hA : B.Aflat = B'.Aflat) :
    aCoef B Xt t = aCoef B' Xt' t ∧ bCoef Xt t = bCoef Xt' t := by
  unfold aCoef bCoef Layer.xiN; rw [hX, hG, hA]; exact ⟨rfl, rfl⟩

/-- Backgrounds with the same temperature at `t` have the same gradient `G` at `t`, and with the
same initial temperature they have the same `Aflat` and `σ`. -/
theorem local_step_repack_core_aux_bgG (κ : ℝ) (B B' : Background) :
    (∀ t, B.Th t = B'.Th t → B.G t = B'.G t) ∧
    (B.Th B.tIn = B'.Th B'.tIn → B.Aflat = B'.Aflat ∧ B.sigma κ = B'.sigma κ) := by
  refine ⟨fun t h ↦ by simp only [Background.G, h], fun h ↦ ?_⟩
  have hA : B.Aflat = B'.Aflat := by simp only [Background.Aflat, Background.G, h]
  exact ⟨hA, by simp only [Background.sigma, hA]⟩

/-- For invertible `a` and `b`, `a b⁻¹` is invertible with inverse `b a⁻¹`. -/
theorem local_step_repack_core_aux_units (a b : R2 →L[ℝ] R2) (ha : IsUnit a) (hb : IsUnit b) :
    IsUnit (a.comp (Ring.inverse b)) ∧ Ring.inverse (a.comp (Ring.inverse b)) =
      b.comp (Ring.inverse a) ∧
    (a.comp (Ring.inverse b)).comp (b.comp (Ring.inverse a)) = ContinuousLinearMap.id ℝ R2 := by
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨ub, rfl⟩ := hb
  have h1 : (↑ua : R2 →L[ℝ] R2).comp (Ring.inverse (↑ub : R2 →L[ℝ] R2)) =
      ((ua * ub⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2) := by
    rw [Ring.inverse_unit, Units.val_mul]; rfl
  have h2 : (↑ub : R2 →L[ℝ] R2).comp (Ring.inverse (↑ua : R2 →L[ℝ] R2)) =
      ((ub * ua⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2) := by
    rw [Ring.inverse_unit, Units.val_mul]; rfl
  refine ⟨by rw [h1]; exact Units.isUnit _, ?_, ?_⟩
  · rw [h1, h2, Ring.inverse_unit, mul_inv_rev, inv_inv]
  · rw [h1, h2, ← ContinuousLinearMap.mul_def, ← Units.val_mul]; simp; rfl

/-- The cocycle identity `(a b⁻¹)(c b⁻¹)⁻¹ = a c⁻¹` for invertible `b` and `c`. -/
theorem local_step_repack_core_aux_cocy (a b c : R2 →L[ℝ] R2) (hb : IsUnit b) (hc : IsUnit c) :
    (a.comp (Ring.inverse b)).comp (Ring.inverse (c.comp (Ring.inverse b))) =
      a.comp (Ring.inverse c) := by
  rw [(local_step_repack_core_aux_units c b hc hb).2.1, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (Ring.inverse b) b,
      ← ContinuousLinearMap.mul_def (Ring.inverse b) b,
    Ring.inverse_mul_cancel b hb]
  rfl

/-- Derivatives of an angle glued from `ψ₀`, a solution `q` of rate `υ` and its tangent line. -/
theorem hasDerivAt_of_glued_angle {ψ ψ₀ q υ : ℝ → ℝ} {t₀ t₁ : ℝ} (h0 : 0 < t₀)
    (h01 : t₀ < t₁) (hle : ∀ t ≤ t₀, ψ t = ψ₀ t) (hon : ∀ t ∈ Icc 0 t₁, ψ t = q t)
    (haff : ∀ t, t₁ ≤ t → ψ t = q t₁ + υ t₁ * (t - t₁)) (hC : ContDiffOn ℝ ∞ q (Icc 0 t₁))
    (hq : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt q (υ t) (Icc t₀ t₁) t)
    (hψ₀ : DifferentiableAt ℝ ψ₀ t₀) :
    (∀ t ∈ Icc t₀ t₁, HasDerivAt ψ (υ t) t) ∧ ∀ t ≤ t₀, deriv ψ t = deriv ψ₀ t := by
  have hwin : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt ψ (υ t) (Icc t₀ t₁) t := fun t ht ↦
    (hq t ht).congr (fun s hs ↦ hon s ⟨h0.le.trans hs.1, hs.2⟩) (hon t ⟨h0.le.trans ht.1, ht.2⟩)
  have hrate : ∀ t ∈ Icc t₀ t₁, HasDerivAt ψ (υ t) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hgt
    · have hD := ((hC.congr hon).differentiableOn (by simp) t₀ ⟨h0.le, h01.le⟩).differentiableAt
        (Icc_mem_nhds h0 h01)
      exact ((uniqueDiffOn_Ici t₀ t₀ self_mem_Ici).eq_deriv _ hD.hasDerivAt.hasDerivWithinAt
        ((hwin t₀ ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE h01))) ▸ hD.hasDerivAt
    rcases ht.2.eq_or_lt with rfl | hlt
    · have hlin : HasDerivAt (fun r ↦ q t + υ t * (r - t)) (υ t) t := by
        simpa using (((hasDerivAt_id t).sub_const t).const_mul (υ t)).const_add (q t)
      exact glue_hasDerivAt ψ _ ψ t _ ((hwin t ht).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hgt))
        hlin.hasDerivWithinAt (haff t le_rfl) (fun _ _ ↦ rfl) haff
    · exact (hwin t ht).hasDerivAt (Icc_mem_nhds hgt hlt)
  refine ⟨hrate, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | hlt
  · exact (uniqueDiffOn_Iic t t self_mem_Iic).eq_deriv _
      (hrate t ⟨le_rfl, h01.le⟩).differentiableAt.hasDerivAt.hasDerivWithinAt
      (hψ₀.hasDerivAt.hasDerivWithinAt.congr (fun s hs ↦ hle s hs) (hle t le_rfl))
  · exact Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds hlt).mono fun s hs ↦ hle s hs.le)

end Tower
end Evolution

namespace Tower

open Layer ReducedSystem

/-- The base layer feels no strain, `Strue 0 = 0`: beneath it there is only the rotating
stirrer. -/
theorem base_drive_Strue_zero {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (t' : ℝ) :
    T'.Strue 0 t' = 0 := by
  have hD : ∀ v, T'.Dlt 0 t' v = deriv T'.ψ t' • perp v := fun v ↦ by
    have hU : T'.Ult 0 (min t' t') = fun x ↦ deriv T'.ψ t' • perpGrad Pr.H x +
        ∑ i ∈ Finset.range 0, (fun _ _ ↦ (0 : R2)) i x := by
      funext x; simp [TowerData.Ult, TowerData.uSt]
    change fderiv ℝ (T'.Ult 0 (min t' t')) 0 v = _
    rw [hU, Evolution.Tower.local_step_repack_core_aux_fderivU Pr _ 0 _
      (fun i hi ↦ by simp at hi) v]
    simp
  simp [TowerData.Strue, hD]

end Tower

end BoussinesqBlowup
