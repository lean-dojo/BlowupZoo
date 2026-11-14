/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.ReducedSystem.Prufer
import EulerBlowup.StageStep.GainPair
import EulerBlowup.StageStep.GrowthTail
import EulerBlowup.StageStep.OverTiltTail
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.StageStep.GrowthTailRing.DressedCoeffs
import CAS.CEGA

/-!
# Monotonicity of the selected member

Along a flat manoeuvre `Theta` stays positive (`manoeuvre_theta_pos`), and for the member that lands
`Theta` is monotone while the tilt stays positive until the landing (`selected_member_monotone`).
The gain of the child is bounded a priori by its coefficients (`gain_le_apriori`), and a partial run
can be relabelled so that its stage ends at an earlier time (`relabelR_run`).
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- Along a flat manoeuvre from a box point, with dressing in the realized big box for stage 1 and
the small box later and excursion length within the certified range, the growth `Θ` stays
positive. -/
private theorem manoeuvre_theta_pos (hW : LandingWindowsW) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : ReducedSystem.Dressing} (hd : d.IsC1)
    (k : ℕ) (hk : 1 ≤ k) (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (M : ReducedSystem.FlatManoeuvre ψ₀ c₀ Θ₀ w d) (hD : M.D ≤ if k = 1 then rbD2 else rsD2) :
    ∀ s ∈ Icc 0 M.SD, 0 < (M.traj s).Θ := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < ψ₀ := hB.ψ₀_pos
  have hψ1 : ψ₀ ≤ 1 / 100 := hB.ψ₀_le
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  obtain ⟨hxc, hxd⟩ := M.R.solves
  have hΘc : ContinuousOn (fun s ↦ (M.R.x s).Θ) (Icc 0 M.R.sv) :=
    (continuous_apply 2).comp_continuousOn hxc
  have hVc : ContinuousOn (fun s ↦ (M.R.x s).V) (Icc 0 M.R.sv) :=
    (continuous_apply 3).comp_continuousOn hxc
  have hΘd : ∀ t ∈ Ioo (0 : ℝ) M.R.sv,
      HasDerivAt (fun s ↦ (M.R.x s).Θ) (((1 + d.ε₂ t) / feedDen ψ₀ (M.R.x t).C) * (M.R.x t).V) t :=
    fun t ht ↦
      (((hasDerivAt_pi.1 (hxd t ht)) 2).congr_deriv
        (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (M.R.x t)).2.2.1).congr_deriv
          (by ring)
  have hVd : ∀ t ∈ Ioo (0 : ℝ) M.R.sv,
      HasDerivAt (fun s ↦ (M.R.x s).V)
      (((1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (flatStep t) (M.R.x t).C) * (M.R.x t).Θ) t :=
    fun t ht ↦
      (((hasDerivAt_pi.1 (hxd t ht)) 3).congr_deriv
        (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (M.R.x t)).2.2.2).congr_deriv
          (by ring)
  have hP : ∀ t ∈ Ioo (0 : ℝ) M.R.sv, 0 ≤ (1 + d.ε₂ t) / feedDen ψ₀ (M.R.x t).C := fun t _ ↦ by
    refine div_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1]) ?_
    simp only [feedDen]; positivity
  have hQ : ∀ t ∈ Ioo (0 : ℝ) M.R.sv, 0 ≤
      (1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (flatStep t) (M.R.x t).C := fun t ht ↦ by
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
    have htq : 0 < BoussinesqBlowup.torque ψ₀ (flatStep t) (M.R.x t).C :=
      ReducedSystem.torque_pos hψ (mul_nonneg hψ.le h0) (by nlinarith [Real.pi_gt_three])
        (by simpa [flatControl] using M.R.before t ⟨ht.1.le, ht.2⟩)
    exact mul_nonneg (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2]) htq.le
  have hΘ0 : 0 < (M.R.x 0).Θ := by rw [M.R.init]; simpa [rsInit, St.Θ] using hΘ₀
  have hV0 : 0 ≤ (M.R.x 0).V := by
    rw [M.R.init]; simp only [St.V, rsInit, Fin.isValue, Matrix.cons_val]; have :=
      hB.w_mem.1; positivity
  have hpre := pairLaw_pos (fun s ↦ (M.R.x s).Θ) (fun s ↦ (M.R.x s).V) (fun t ↦
      (1 + d.ε₂ t) / feedDen ψ₀ (M.R.x t).C)
    (fun t ↦ (1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (flatStep t) (M.R.x t).C) 0 M.R.sv
      M.R.sv_pos.le hΘc hVc hΘd hVd hP hQ hΘ0 hV0
  have hot : ∀ s ∈ Icc M.R.sv (M.R.sv + M.D), 0 < (M.y s).Θ := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have hk1 : k = 1 := by omega
      rw [ite_eq_left hk1] at hD
      exact (realized_firstRoot_exists_transfer_aux hW.dressedBig ⟨hB, hΘ₀⟩ hd (hbig hk1) M.R
          ⟨M.D_pos, hD⟩ M.overTilt).1
    · rw [ite_eq_right (by omega)] at hD
      exact (realized_firstRoot_exists_small_transfer_aux hW.dressedSmall ⟨hB, hΘ₀⟩ hd (hsmall h)
          M.R ⟨M.D_pos, hD⟩ M.overTilt).1
  intro s hs
  rcases le_or_gt s M.R.sv with hle | hgt
  · have : M.traj s = M.R.x s := by simp [ReducedSystem.FlatManoeuvre.traj, hle]
    rw [this]; exact hΘ0.trans_le (hpre s ⟨hs.1, hle⟩).1
  · have hsD : s ≤ M.R.sv + M.D := hs.2
    have : M.traj s = M.y s := by simp [ReducedSystem.FlatManoeuvre.traj, not_le.2 hgt, hsD]
    rw [this]; exact hot s ⟨hgt.le, hsD⟩

/-- The smooth step `flatStep x` is below 1 for `x < 1`. -/
private theorem selected_member_monotone_aux_step_lt_one {x : ℝ} (hx : x < 1) : flatStep x < 1 := by
  have h := ReducedSystem.flatStep_symm x
  have hpos : 0 < flatStep (1 - x) :=
    ReducedSystem.flatOverTiltField_lipschitz_step_pos_aux (by linarith)
  linarith

/-- Inside the over-tilt segment (`0 < u < D`) with `C tan ψ₀ / ψ₀ ≥ 1` and `σ_v > 0`, the flat
factor `flatBeta` exceeds 1. -/
theorem selected_member_monotone_aux_beta_gt {ψ₀ σv D u C : ℝ} (hσ : 0 < σv)
    (hu : 0 < u) (huD : u < D) (hC : 1 ≤ C * Real.tan ψ₀ / ψ₀) :
      1 < ReducedSystem.flatBeta ψ₀ σv D u C := by
  obtain ⟨_, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (u / ReducedSystem.u0)
  have hb : 0 < bProfile σv D u := bProfile_pos hσ hu huD
  have hu0 : (0 : ℝ) < ReducedSystem.u0 := by unfold ReducedSystem.u0; norm_num
  have hH : 0 < flatStep (u / ReducedSystem.u0) :=
    ReducedSystem.flatOverTiltField_lipschitz_step_pos_aux (div_pos hu hu0)
  have hH' : flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0) < 1 :=
    selected_member_monotone_aux_step_lt_one (by rw [div_lt_one hu0]; linarith)
  unfold ReducedSystem.flatBeta ReducedSystem.flatHump
  have hhump : 0 < bProfile σv D u *
      (1 - flatStep ((u - D + ReducedSystem.u0) / ReducedSystem.u0)) :=
    mul_pos hb (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hC) (sub_nonneg.2 h1), mul_pos hhump hH]

/-- For the selected member of the flat manoeuvre, the one that lands with `V = 0` at its end, the
growth `Θ` is monotone over the whole manoeuvre, the drive `V` is positive inside it, and it starts
at `V = ψ₀ w Θ₀`. -/
theorem selected_member_monotone (hW : LandingWindowsW) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : ReducedSystem.Dressing} (hd : d.IsC1)
    (k : ℕ) (hk : 1 ≤ k) (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (M : ReducedSystem.FlatManoeuvre ψ₀ c₀ Θ₀ w d) (hD : M.D ≤ if k = 1 then rbD2 else rsD2)
    (hland : (M.y M.SD).V = 0) :
    MonotoneOn (fun s ↦ (M.traj s).Θ) (Icc 0 M.SD) ∧ (∀ s ∈ Ioo 0 M.SD, 0 < (M.traj s).V) ∧
    (M.traj 0).V = ψ₀ * (w * Θ₀) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < ψ₀ := hB.ψ₀_pos
  have hψ1 : ψ₀ ≤ 1 / 100 := hB.ψ₀_le
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hRB.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  have hΘpos := manoeuvre_theta_pos hW ⟨hB, hΘ₀⟩ hd k hk hbig hsmall M hD
  have hSD : M.SD = M.R.sv + M.D := rfl
  have hsv := M.R.sv_pos
  have hD0 := M.D_pos
  have htrajR : ∀ s, s ≤ M.R.sv → M.traj s = M.R.x s := fun s hs ↦ by
    simp [ReducedSystem.FlatManoeuvre.traj, hs]
  have htrajY : ∀ s, M.R.sv < s → s ≤ M.R.sv + M.D → M.traj s = M.y s := fun s h1 h2 ↦ by
    simp [ReducedSystem.FlatManoeuvre.traj, not_le.2 h1, h2]
  have hy0 : M.y M.R.sv = M.R.x M.R.sv := M.overTilt.1
  obtain ⟨⟨hsv1, _⟩, ⟨hσ1, _⟩, -, -⟩ := hW.realizedBig.crossing ψ₀ c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd hRB M.R
  have hσpos : 0 < ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv) := by linarith
  obtain ⟨hxc, hxd⟩ := M.R.solves
  have hΘcR : ContinuousOn (fun s ↦ (M.R.x s).Θ) (Icc 0 M.R.sv) :=
    (continuous_apply 2).comp_continuousOn hxc
  have hVcR : ContinuousOn (fun s ↦ (M.R.x s).V) (Icc 0 M.R.sv) :=
    (continuous_apply 3).comp_continuousOn hxc
  have hΘR : ∀ s ∈ Icc 0 M.R.sv, 0 < (M.R.x s).Θ := fun s hs ↦ by grind
  have hΘdR : ∀ t ∈ Ioo (0 : ℝ) M.R.sv,
      HasDerivAt (fun s ↦ (M.R.x s).Θ) ((1 + d.ε₂ t) * ((M.R.x t).V / feedDen ψ₀ (M.R.x t).C)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hxd t ht)) 2).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (M.R.x t)).2.2.1
  have hVdR : ∀ t ∈ Ioo (0 : ℝ) M.R.sv,
      HasDerivAt (fun s ↦ (M.R.x s).V)
      ((1 + d.ε₃ t) * (BoussinesqBlowup.torque ψ₀ (flatStep t) (M.R.x t).C * (M.R.x t).Θ)) t :=
    fun t ht ↦ ((hasDerivAt_pi.1 (hxd t ht)) 3).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (M.R.x t)).2.2.2
  have hVstrict : StrictMonoOn (fun s ↦ (M.R.x s).V) (Icc 0 M.R.sv) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 M.R.sv) hVcR ?_
    rw [interior_Icc]; intro t ht; rw [(hVdR t ht).deriv]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
    have htq : 0 < BoussinesqBlowup.torque ψ₀ (flatStep t) (M.R.x t).C :=
      ReducedSystem.torque_pos hψ (mul_nonneg hψ.le h0) (by nlinarith [Real.pi_gt_three])
        (by simpa [flatControl] using M.R.before t ⟨ht.1.le, ht.2⟩)
    exact mul_pos (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2])
        (mul_pos htq (hΘR t (Ioo_subset_Icc_self ht)))
  have hV0 : (M.R.x 0).V = ψ₀ * (w * Θ₀) := by rw [M.R.init]; simp [rsInit, St.V]
  have hV0nn : 0 ≤ (M.R.x 0).V := by rw [hV0]; have := hB.w_mem.1; positivity
  have hVposR : ∀ s ∈ Ioc 0 M.R.sv, 0 < (M.R.x s).V := fun s hs ↦
    hV0nn.trans_lt (hVstrict (left_mem_Icc.2 hsv.le) ⟨hs.1.le, hs.2⟩ hs.1)
  have hΘmonoR : MonotoneOn (fun s ↦ (M.R.x s).Θ) (Icc 0 M.R.sv) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 M.R.sv) hΘcR ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hΘdR t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hΘdR t ht).deriv]
      refine mul_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1])
          (div_nonneg (hVposR t ⟨ht.1, ht.2.le⟩).le ?_)
      simp only [feedDen]; positivity
  obtain ⟨-, hyc, hyd⟩ := M.overTilt
  have hΘY : ∀ s ∈ Icc M.R.sv (M.R.sv + M.D), 0 < (M.y s).Θ := fun s hs ↦ by grind
  have hΘcY : ContinuousOn (fun s ↦ (M.y s).Θ) (Icc M.R.sv (M.R.sv + M.D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hVcY : ContinuousOn (fun s ↦ (M.y s).V) (Icc M.R.sv (M.R.sv + M.D)) :=
    (continuous_apply 3).comp_continuousOn hyc
  have hΘdY : ∀ t ∈ Ioo M.R.sv (M.R.sv + M.D),
      HasDerivAt (fun s ↦ (M.y s).Θ) ((1 + d.ε₂ t) * ((M.y t).V / feedDen ψ₀ (M.y t).C)) t := by
    intro t ht; have :=
      (hasDerivAt_pi.mp (hyd t ht)) 2;
        simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  have hVdY : ∀ t ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun s ↦ (M.y s).V)
      ((1 + d.ε₃ t) *
        (((M.y t).C * (1 - ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
          (t - M.R.sv) (M.y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
          (t - M.R.sv) (M.y t).C - 1) (M.y t).C) * (M.y t).Θ)) t := by
    intro t ht; have :=
      (hasDerivAt_pi.mp (hyd t ht)) 3;
        simpa [ReducedSystem.flatOverTiltField, St.Θ, St.V, St.C] using this
  have hflat1 : flatControl M.R.sv = 1 := by
    change flatStep M.R.sv = 1; exact ReducedSystem.flatStep_of_one_le M.R.sv (by linarith)
  have htan : 0 < Real.tan ψ₀ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have hCv : (M.R.x M.R.sv).C = ψ₀ / Real.tan ψ₀ := by
    have h :=
      M.R.crossing; rw [hflat1] at h; unfold BoussinesqBlowup.overTilt at h; rw [mul_one] at h
    field_simp at h; field_simp; linarith
  obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ hψ1
  have hΦv : 1 ≤ (M.R.x M.R.sv).Φ := by
    have hσ : 1.3965 ≤ ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) * Real.tan ψ₀ / ψ₀ := hσ1
    have hratio : Real.tan ψ₀ / ψ₀ ≤ 1 / 0.9999 := by
      rw [div_le_div_iff₀ hψ (by norm_num), one_mul]; have :=
        hC0; rw [le_div_iff₀ htan] at this; linarith
    have hηv : |d.η M.R.sv (M.R.x M.R.sv).C| ≤ 0.00032 * 1 + 0.002 := by
      unfold ReducedSystem.Dressing.η
      have hCle : |(M.R.x M.R.sv).C| ≤ 1 := by rw [hCv, abs_of_nonneg (by linarith)]; exact hC1.le
      calc |d.Λ M.R.sv * (M.R.x M.R.sv).C + d.ηadd M.R.sv| ≤ |d.Λ M.R.sv * (M.R.x M.R.sv).C| +
            |d.ηadd M.R.sv| := abs_add_le _ _
        _ ≤ 0.00032 * 1 + 0.002 := by
          rw [abs_mul]; exact add_le_add
              (mul_le_mul (hΛ _) hCle (abs_nonneg _) (by norm_num)) (hη _)
    have hpos : 0 < Real.tan ψ₀ / ψ₀ := div_pos htan hψ
    have h2 : (M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C ≥ 1.3965 * 0.9999 := by
      by_contra hcon; push Not at hcon
      have : ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) * (Real.tan ψ₀ / ψ₀) <
          1.3965 * 0.9999 * (1 / 0.9999) := by
        rcases le_or_gt 0 ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) with hnn | hneg
        · calc _ ≤ ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) *
                (1 / 0.9999) := mul_le_mul_of_nonneg_left hratio hnn
            _ < _ := mul_lt_mul_of_pos_right hcon (by norm_num)
        · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hneg.le hpos.le) (by norm_num)
      have : 1.3965 ≤ ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) * (Real.tan ψ₀ / ψ₀) := by
        rwa [← mul_div_assoc]
      linarith
    linarith [le_abs_self (d.η M.R.sv (M.R.x M.R.sv).C)]
  have hmono := ReducedSystem.flatOverTilt_C_Phi_monotone ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv))
      M.D M.R.sv hψ (by linarith) hσpos.le
    d heps hΛ hη (M.R.x M.R.sv) (by rw [hCv]; linarith) (by rw [hCv]; exact hC1.le) hΦv M.y
      ⟨hy0, hyc, hyd⟩
  have hCτ : ∀ t ∈ Icc M.R.sv (M.R.sv + M.D), 1 ≤ (M.y t).C * Real.tan ψ₀ / ψ₀ := fun t ht ↦ by
    obtain ⟨hCt, -⟩ := hmono t ht
    rw [le_div_iff₀ hψ]
    have : (M.R.x M.R.sv).C * Real.tan ψ₀ = ψ₀ := by rw [hCv]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right hCt htan.le]
  have hVd' : ∀ t ∈ Ioo M.R.sv (M.R.sv + M.D), deriv (fun s ↦ (M.y s).V) t < 0 := by
    intro t ht
    rw [(hVdY t ht).deriv]
    have hβ : 1 < ReducedSystem.flatBeta ψ₀
        (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
        (t - M.R.sv) (M.y t).C :=
      selected_member_monotone_aux_beta_gt hσpos (by linarith [ht.1]) (by linarith [ht.2])
        (hCτ t (Ioo_subset_Icc_self ht))
    have hCt : 0 < (M.y t).C := by linarith [(hmono t (Ioo_subset_Icc_self ht)).1]
    have hden :
        0 <
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
        (t - M.R.sv) (M.y t).C - 1) (M.y t).C := by
      unfold otDen; apply Real.sqrt_pos.2;
          nlinarith [sq_nonneg (ψ₀ *
            (1 +
              (ReducedSystem.flatBeta ψ₀
                (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
              (t - M.R.sv) (M.y t).C - 1)))]
    have hnum :
        (M.y t).C * (1 - ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv))
        M.D (t - M.R.sv) (M.y t).C) < 0 := mul_neg_of_pos_of_neg hCt (by linarith)
    have hq :
        (M.y t).C * (1 - ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
        (t - M.R.sv) (M.y t).C) /
        otDen ψ₀ (ReducedSystem.flatBeta ψ₀
          (ReducedSystem.dressedCoastSigma ψ₀ d M.R.sv (M.R.x M.R.sv)) M.D
          (t - M.R.sv) (M.y t).C - 1) (M.y t).C < 0 := div_neg_of_neg_of_pos hnum hden
    have h3 : 0 < 1 + d.ε₃ t := by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2]
    exact mul_neg_of_pos_of_neg h3 (mul_neg_of_neg_of_pos hq (hΘY t (Ioo_subset_Icc_self ht)))
  have hVstrictY : StrictAntiOn (fun s ↦ (M.y s).V) (Icc M.R.sv (M.R.sv + M.D)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hVcY (by rw [interior_Icc]; exact hVd')
  have hVposY : ∀ s ∈ Ico M.R.sv (M.R.sv + M.D), 0 < (M.y s).V := fun s hs ↦ by
    have h := hVstrictY ⟨hs.1, hs.2.le⟩ (right_mem_Icc.2 (by linarith)) hs.2
    have : (M.y (M.R.sv + M.D)).V = 0 := hland
    linarith
  have hΘmonoY : MonotoneOn (fun s ↦ (M.y s).Θ) (Icc M.R.sv (M.R.sv + M.D)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hΘcY ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hΘdY t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hΘdY t ht).deriv]
      refine mul_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1])
          (div_nonneg (hVposY t ⟨ht.1.le, ht.2⟩).le ?_)
      simp only [feedDen]; positivity
  refine ⟨?_, ?_, by rw [htrajR 0 hsv.le, hV0]⟩
  · intro a ha b hb hab
    simp only
    rcases le_or_gt b M.R.sv with hb' | hb'
    · rw [htrajR a (hab.trans hb'), htrajR b hb']; exact hΘmonoR ⟨ha.1, hab.trans hb'⟩
          ⟨hb.1, hb'⟩ hab
    · rw [htrajY b hb' (by rw [← hSD]; exact hb.2)]
      rcases le_or_gt a M.R.sv with ha' | ha'
      · rw [htrajR a ha']
        calc (M.R.x a).Θ ≤ (M.R.x M.R.sv).Θ := hΘmonoR ⟨ha.1, ha'⟩ ⟨hsv.le, le_rfl⟩ ha'
          _ = (M.y M.R.sv).Θ := by rw [hy0]
          _ ≤ (M.y b).Θ := hΘmonoY ⟨le_rfl, by linarith⟩ ⟨hb'.le, by rw [← hSD]; exact hb.2⟩ hb'.le
      · rw [htrajY a ha' (by rw [← hSD]; exact hab.trans hb.2)]
        exact hΘmonoY ⟨ha'.le, by rw [← hSD]; exact hab.trans hb.2⟩ ⟨hb'.le,
            by rw [← hSD]; exact hb.2⟩ hab
  · intro s hs
    rcases le_or_gt s M.R.sv with hs' | hs'
    · rw [htrajR s hs']; exact hVposR s ⟨hs.1, hs'⟩
    · rw [htrajY s hs' (by rw [← hSD]; exact hs.2.le)]; exact hVposY s ⟨hs'.le,
          by rw [← hSD]; exact hs.2⟩

/-- The growth and drive of layer `m` solve the recipe pair `growth' = σ a_c whatD`,
`whatD' = σ b_c growth` on the build window, start at `(1, 0)`, and are continuous. -/
theorem gain_le_apriori_aux_ode (T' : TowerData g κc Pr) (m : ℕ) (τ : ℝ)
    (R : Layer.NodeRecipeKin κc (T'.pl.P m).M (T'.nbg m τ))
    (hKR : T'.IsKinOnRing m τ R) (hμ : ContinuousOn (T'.nbg m τ).mu (Icc (T'.pl.tIn m) τ))
    (hτ : T'.pl.tIn m ≤ τ) :
    ContinuousOn (T'.pl.growth m) (Icc (T'.pl.tIn m) τ) ∧
    ContinuousOn (T'.pl.whatD m) (Icc (T'.pl.tIn m) τ) ∧
    (∀ t ∈ Ioo (T'.pl.tIn m) τ,
      HasDerivAt (T'.pl.growth m) ((T'.nbg m τ).sigma κc * R.ac t * T'.pl.whatD m t) t) ∧
    (∀ t ∈ Ioo (T'.pl.tIn m) τ,
      HasDerivAt (T'.pl.whatD m) ((T'.nbg m τ).sigma κc * R.bc t * T'.pl.growth m t) t) ∧
    T'.pl.growth m (T'.pl.tIn m) = 1 ∧ T'.pl.whatD m (T'.pl.tIn m) = 0 := by
  have hprop := Layer.Rtil_prop R hμ
  have htInI : (T'.pl.tIn m) ∈ Icc (T'.pl.tIn m) τ := ⟨le_rfl, hτ⟩
  set Y : ℝ → R2 := fun t ↦ R.Rtil t (T'.pl.tIn m) (e 0) with hYdef
  have hY : ∀ t ∈ Icc (T'.pl.tIn m) τ, T'.pl.Rhat m t (T'.pl.tIn m) (e 0) = Y t := fun t ht ↦ by
    rw [hYdef, ← hKR.Rtil_eq (T'.pl.tIn m) htInI t ht]
  have hGdef : ∀ t, T'.pl.growth m t = T'.pl.Rhat m t (T'.pl.tIn m) (e 0) 0 := fun t ↦ rfl
  have hWdef : ∀ t, T'.pl.whatD m t = T'.pl.Rhat m t (T'.pl.tIn m) (e 0) 1 := fun t ↦ rfl
  have hRc : ContinuousOn (fun t ↦ R.Rtil t (T'.pl.tIn m)) (Icc (T'.pl.tIn m) τ) := fun t ht ↦
    (hprop.eqn _ htInI t ht).continuousWithinAt
  have hYc : ContinuousOn Y (Icc (T'.pl.tIn m) τ) := hRc.clm_apply continuousOn_const
  have hcoordc : ∀ i : Fin 2, ContinuousOn (fun t ↦ Y t i) (Icc (T'.pl.tIn m) τ) := fun i ↦
    (PiLp.continuous_apply 2 _ i).comp_continuousOn hYc
  have hGc : ContinuousOn (T'.pl.growth m) (Icc (T'.pl.tIn m) τ) := (hcoordc 0).congr fun t ht ↦ by
    rw [hGdef, hY t ht]
  have hWc : ContinuousOn (T'.pl.whatD m) (Icc (T'.pl.tIn m) τ) := (hcoordc 1).congr fun t ht ↦ by
    rw [hWdef, hY t ht]
  have hYd : ∀ t ∈ Ioo (T'.pl.tIn m) τ,
      HasDerivAt Y (((T'.nbg m τ).sigma κc • Layer.ampGen (R.ac t) (R.bc t)) (Y t)) t := by
    intro t ht
    have h1 := (hprop.eqn _ htInI t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h2 := ((ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt).comp_hasDerivAt t h1
    simpa [Function.comp_def, hYdef] using h2
  have hcoord : ∀ {u : ℝ → R2} {u' : R2} {x : ℝ} (_ : HasDerivAt u u' x) (i : Fin 2),
      HasDerivAt (fun t ↦ u t i) (u' i) x := fun hu i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt _ hu
  have hamp := fun t ↦ ampGen_opNorm_apply_aux (R.ac t) (R.bc t) (Y t)
  have hval0 : ∀ t, (((T'.nbg m τ).sigma κc • Layer.ampGen (R.ac t) (R.bc t)) (Y t)) 0 =
      (T'.nbg m τ).sigma κc * R.ac t * Y t 1 := by
    intro t; rw [smul_apply, PiLp.smul_apply, (hamp t).1, smul_eq_mul, mul_assoc]
  have hval1 : ∀ t, (((T'.nbg m τ).sigma κc • Layer.ampGen (R.ac t) (R.bc t)) (Y t)) 1 =
      (T'.nbg m τ).sigma κc * R.bc t * Y t 0 := by
    intro t; rw [smul_apply, PiLp.smul_apply, (hamp t).2, smul_eq_mul, mul_assoc]
  have hGd : ∀ t ∈ Ioo (T'.pl.tIn m) τ,
      HasDerivAt (T'.pl.growth m) ((T'.nbg m τ).sigma κc * R.ac t * T'.pl.whatD m t) t := by
    intro t ht
    have h := hcoord (hYd t ht) 0
    rw [hval0] at h
    have hev : T'.pl.growth m =ᶠ[nhds t] fun τ' ↦ Y τ' 0 := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ' hτ'
      rw [hGdef, hY τ' hτ']
    rw [hWdef, hY t ⟨ht.1.le, ht.2.le⟩]
    exact h.congr_of_eventuallyEq hev
  have hWd : ∀ t ∈ Ioo (T'.pl.tIn m) τ,
      HasDerivAt (T'.pl.whatD m) ((T'.nbg m τ).sigma κc * R.bc t * T'.pl.growth m t) t := by
    intro t ht
    have h := hcoord (hYd t ht) 1
    rw [hval1] at h
    have hev : T'.pl.whatD m =ᶠ[nhds t] fun τ' ↦ Y τ' 1 := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ' hτ'
      rw [hWdef, hY τ' hτ']
    rw [hGdef, hY t ⟨ht.1.le, ht.2.le⟩]
    exact h.congr_of_eventuallyEq hev
  have hinit : R.Rtil (T'.pl.tIn m) (T'.pl.tIn m) = ContinuousLinearMap.id ℝ R2 :=
    hprop.init _ htInI
  have hY0 : Y (T'.pl.tIn m) = e 0 := by rw [hYdef]; simp only [hinit, ContinuousLinearMap.id_apply]
  refine ⟨hGc, hWc, hGd, hWd, ?_, ?_⟩
  · rw [hGdef, hY _ htInI, hY0]; simp [e]
  · rw [hWdef, hY _ htInI, hY0]; simp [e]

/-- A priori gain bound: if the recipe coefficients of layer `k + 1` are at most `K` in size, its
growth and drive stay below `exp(K σ (u - t_k))` on `[t_k, t₁]`. -/
theorem gain_le_apriori {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T T' : TowerData g κc Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k) (t₁ : ℝ) (ht : T.pl.t k < t₁)
    (R : Layer.NodeRecipeKin κc (T'.pl.P (k + 1)).M (T'.nbg (k + 1) t₁))
    (hK : T'.IsKinOnRing (k + 1) t₁ R)
    (hμ : ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T'.nbg (k + 1) t₁).tIn (T'.nbg (k + 1) t₁).τ))
    (hσB : 0 ≤ (T'.nbg (k + 1) t₁).sigma κc)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hcoef : ∀ u ∈ Icc (T.pl.t k) t₁, |R.ac u| ≤ K ∧ |R.bc u| ≤ K) :
    ∀ u ∈ Icc (T.pl.t k) t₁,
      |T'.pl.growth (k + 1) u| ≤ Real.exp (K * (T'.nbg (k + 1) t₁).sigma κc * (u - T.pl.t k)) ∧
      |T'.pl.whatD (k + 1) u| ≤ Real.exp (K * (T'.nbg (k + 1) t₁).sigma κc * (u - T.pl.t k)) := by
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := (hA.pl.times k le_rfl).1
  have hμ' : ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T'.pl.tIn (k + 1)) t₁) := hμ
  obtain ⟨hGc, hWc, hGd, hWd, hG0, hW0⟩ :=
    gain_le_apriori_aux_ode T' (k + 1) t₁ R hK hμ' (by rw [htIn]; exact ht.le)
  rw [htIn] at hGc hWc hGd hWd hG0 hW0
  set σ := (T'.nbg (k + 1) t₁).sigma κc
  have hKσ : 0 ≤ K * σ := mul_nonneg hK0 hσB
  have hP : ∀ t ∈ Ioo (T.pl.t k) t₁, |σ * R.ac t| ≤ K * σ := fun t ht' ↦ by
    rw [abs_mul, abs_of_nonneg hσB, mul_comm]; exact mul_le_mul_of_nonneg_right
        (hcoef t ⟨ht'.1.le, ht'.2.le⟩).1 hσB
  have hQ : ∀ t ∈ Ioo (T.pl.t k) t₁, |σ * R.bc t| ≤ K * σ := fun t ht' ↦ by
    rw [abs_mul, abs_of_nonneg hσB, mul_comm]; exact mul_le_mul_of_nonneg_right
        (hcoef t ⟨ht'.1.le, ht'.2.le⟩).2 hσB
  have h1 := pairLaw_abs_le_exp (T'.pl.growth (k + 1)) (T'.pl.whatD (k + 1)) (fun t ↦ σ * R.ac t)
      (fun t ↦ σ * R.bc t)
    (T.pl.t k) t₁ (K * σ) hKσ hGc hWc (fun t ht' ↦ by
      simpa [mul_assoc] using hGd t ht') (fun t ht' ↦ by simpa [mul_assoc] using hWd t ht') hP hQ
  have h2 := pairLaw_abs_le_exp (T'.pl.whatD (k + 1)) (T'.pl.growth (k + 1)) (fun t ↦ σ * R.bc t)
      (fun t ↦ σ * R.ac t)
    (T.pl.t k) t₁ (K * σ) hKσ hWc hGc (fun t ht' ↦ by
      simpa [mul_assoc] using hWd t ht') (fun t ht' ↦ by simpa [mul_assoc] using hGd t ht') hQ hP
  rw [hG0, hW0] at h1 h2
  intro u hu
  have e1 : Real.sqrt (1 ^ 2 + 0 ^ 2) = 1 := by norm_num
  have e2 : Real.sqrt (0 ^ 2 + 1 ^ 2) = 1 := by norm_num
  have h1u := h1 u hu
  have h2u := h2 u hu
  rw [e1, one_mul] at h1u
  rw [e2, one_mul] at h2u
  exact ⟨h1u, h2u⟩

section

open MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- Near the centre the base steering velocity of a frame is the rotation `rc/(rc + x₁) · x^⊥`. -/
private theorem denEpsK_exists_slit32_aux_vSt_core {g : RingGeom} (F : Evolution.Frame g)
    (rc : ℝ) (x : R2)
    (hx : ‖x‖ < g.R₀ / 2) :
    Evolution.vSt F 1 rc x = ((rc + x 1)⁻¹ * rc) • perp x := by
  have hev : (fun y : R2 ↦ -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) =ᶠ[𝓝 x] fun y ↦
      (-(rc / 2)) * ‖y‖ ^ 2 := by
    have hopen : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
    refine Filter.eventuallyEq_of_mem (hopen.mem_nhds (mem_ball_zero_iff.2 hx)) fun y hy ↦ ?_
    have h1 : F.rbase.η ‖y‖ = 1 := F.rbase.η_one _ (le_of_lt (mem_ball_zero_iff.1 hy))
    simp only [h1]; ring
  have hq := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-(rc / 2))
  have hpd : ∀ i : Fin 2, pd i (fun y : R2 ↦ -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) x =
      -rc * x i := by
    intro i
    unfold pd
    rw [hev.fderiv_eq, hq.fderiv]
    simp [e, two_smul, EuclideanSpace.inner_single_right]
    ring
  have e1 : Evolution.vSt F 1 rc x =
      -((rc + x 1)⁻¹ • (-(pd 1 (fun y : R2 ↦ -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) x) • e 0 +
      (pd 0 (fun y : R2 ↦ -(1 * rc * F.rbase.η ‖y‖ * ‖y‖ ^ 2 / 2)) x) • e 1)) := rfl
  rw [e1, hpd 0, hpd 1]
  ext j
  fin_cases j <;> simp [perp, e] <;> ring

/-- At the centre the gradient of the base steering velocity is the rotation `Jop`. -/
theorem denEpsK_exists_slit32_aux_vStGrad_zero {g : RingGeom} (F : Evolution.Frame g) (rc : ℝ)
    (hrc : rc ≠ 0) : Evolution.vStGrad F rc 0 = Evolution.Jop := by
  have hR := g.R₀_pos
  have hev : Evolution.vSt F 1 rc =ᶠ[𝓝 (0 : R2)] fun x ↦ ((rc + x 1)⁻¹ * rc) • Evolution.Jop x := by
    refine Filter.eventuallyEq_of_mem
        (Metric.isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0 : ℝ) < g.R₀ / 2)))
      fun x hx ↦ ?_
    rw [denEpsK_exists_slit32_aux_vSt_core F rc x (mem_ball_zero_iff.1 hx),
        Evolution.Cof_deriv_along_aux_Jop_apply]
  have hφ : DifferentiableAt ℝ (fun x : R2 ↦ (rc + x 1)⁻¹ * rc) 0 := by cas
  have hG : HasFDerivAt (fun x : R2 ↦ ((rc + x 1)⁻¹ * rc) • Evolution.Jop x)
      (((rc + (0 : R2) 1)⁻¹ * rc) • Evolution.Jop +
        (fderiv ℝ (fun x : R2 ↦ (rc + x 1)⁻¹ * rc) 0).smulRight (Evolution.Jop 0)) 0 :=
    hφ.hasFDerivAt.smul Evolution.Jop.hasFDerivAt
  have hG' : HasFDerivAt (fun x : R2 ↦ ((rc + x 1)⁻¹ * rc) • Evolution.Jop x) Evolution.Jop 0 := by
    have e1 : ((rc + (0 : R2) 1)⁻¹ * rc) • Evolution.Jop +
        (fderiv ℝ (fun x : R2 ↦ (rc + x 1)⁻¹ * rc) 0).smulRight (Evolution.Jop 0) =
          Evolution.Jop := by
      cas
    rw [e1] at hG; exact hG
  unfold Evolution.vStGrad
  exact (hG'.congr_of_eventuallyEq hev).fderiv

/-- The steering gradient is Lipschitz near the centre, uniformly over frames with the given base
and over `rc ∈ [r₀/2, 2 r₀]`: `‖vStGrad δ - vStGrad 0‖ ≤ M ‖δ‖` for `‖δ‖ ≤ r₀/8`. -/
theorem denEpsK_exists_slit32_aux_vStGrad_lipU (g : RingGeom) (b : RingBaseParams g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : Evolution.Frame g), F.rbase = b →
    ∀ rc ∈ Icc (g.r₀ / 2) (2 * g.r₀), ∀ δ : R2,
      ‖δ‖ ≤ g.r₀ / 8 →
      ‖Evolution.vStGrad F rc δ - Evolution.vStGrad F rc 0‖ ≤ M * ‖δ‖ := by
  have hr0 := g.r₀_pos
  set P : ℝ × R2 → (R2 →L[ℝ] R2) := fun p ↦ fderiv ℝ (fun x : R2 ↦ -((p.1 + x 1)⁻¹ •
      perpGrad (fun y : R2 ↦ -(1 * p.1 * b.η ‖y‖ * ‖y‖ ^ 2 / 2)) x)) p.2 with hP
  set Kc : Set (ℝ × R2) := Icc (g.r₀ / 2) (2 * g.r₀) ×ˢ Metric.closedBall (0 : R2)
      (g.r₀ / 8) with hKc
  set M₀ : ℝ := sSup ((fun p : ℝ × R2 ↦ ‖fderiv ℝ P p‖) '' Kc) with hM₀
  refine ⟨max M₀ 0, le_max_right _ _, fun F hF rc hrc δ hδ ↦ ?_⟩
  subst hF
  set U : Set (ℝ × R2) := {p : ℝ × R2 | 0 < p.1 + p.2 1} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const
    (continuous_fst.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd))
  have hPF : P = fun p : ℝ × R2 ↦ Evolution.vStGrad F p.1 p.2 := by rfl
  have hPs : ContDiffOn ℝ ∞ P U := by rw [hPF]; exact Evolution.lawV_reg_aux_vStGrad_smooth F
  have hKU : Kc ⊆ U := by
    rintro ⟨a, y⟩ ⟨ha, hy⟩
    change 0 < a + y 1
    have h1 : |y 1| ≤ g.r₀ / 8 := by
      have := PiLp.norm_apply_le y 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 hy)
    have := ha.1
    linarith [abs_le.1 h1]
  have hKcpt : IsCompact Kc := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKconv : Convex ℝ Kc := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hcont : ContinuousOn (fun p : ℝ × R2 ↦ fderiv ℝ P p) U :=
    hPs.continuousOn_fderiv_of_isOpen hUo (by simp)
  have hn : ContinuousOn (fun p : ℝ × R2 ↦ ‖fderiv ℝ P p‖) Kc :=
    ContinuousOn.norm (f := fun p : ℝ × R2 ↦ fderiv ℝ P p) (s := Kc) (hcont.mono hKU)
  have hbdd : BddAbove ((fun p : ℝ × R2 ↦ ‖fderiv ℝ P p‖) '' Kc) := hKcpt.bddAbove_image hn
  have hM : ∀ p ∈ Kc, ‖fderiv ℝ P p‖ ≤ max M₀ 0 := fun p hp ↦
    (le_csSup hbdd (Set.mem_image_of_mem _ hp)).trans (le_max_left _ _)
  have hdiff : ∀ p ∈ Kc, DifferentiableAt ℝ P p := fun p hp ↦
    (hPs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds (hKU hp))
  have hp : ((rc, δ) : ℝ × R2) ∈ Kc := ⟨hrc, mem_closedBall_zero_iff.2 hδ⟩
  have hq : ((rc, (0 : R2)) : ℝ × R2) ∈ Kc := ⟨hrc, mem_closedBall_self (by positivity)⟩
  have h : ‖P (rc, δ) - P (rc, (0 : R2))‖ ≤ max M₀ 0 * ‖((rc, δ) : ℝ × R2) - (rc, (0 : R2))‖ :=
    hKconv.norm_image_sub_le_of_norm_fderiv_le (C := max M₀ 0) hdiff (fun p hp ↦ hM p hp) hq hp
  have hn2 : ‖((rc, δ) : ℝ × R2) - (rc, (0 : R2))‖ = ‖δ‖ := by simp [Prod.norm_def]
  rw [hn2, hPF] at h
  exact h

/-- The centre and node coordinates of a frame state are 1-Lipschitz in the state. -/
theorem denEpsK_exists_slit32_aux_coord_lip {g : RingGeom} (F : Evolution.Frame g)
    (z w : Evolution.E F)
    (j : Fin (F.k + 2)) :
    ‖z.2.2.2.1 - w.2.2.2.1‖ ≤ ‖z - w‖ ∧ ‖z.2.2.2.2.1 j - w.2.2.2.2.1 j‖ ≤ ‖z - w‖ := by
  have h3 : ‖(z - w).2.2.2‖ ≤ ‖z - w‖ :=
    (norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))
  refine ⟨(norm_fst_le _).trans h3, ?_⟩
  have h4 : ‖(z - w).2.2.2.2.1‖ ≤ ‖z - w‖ := (norm_fst_le _).trans ((norm_snd_le _).trans h3)
  exact (norm_le_pi_norm ((z - w).2.2.2.2.1) j).trans h4

/-- Relabelling a partial run: from a run `T'` that is regular up to `t₁` and reaches its landing
time `tD ≤ t₁`, one builds a tower `Tf` with stage end `t_{k+1} = tD` and `D_sel = c.D` that is a
regular partial run up to `tD` (and up to `t₁` once the landing condition holds), keeps the base
conditions, and has all other data of `T'`. -/
theorem relabelR_run {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cn : ℝ → ℝ) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ)
    (T T' : TowerData g κc Pr) (b : RingBaseParams g) (k : ℕ)
    (β Λ a : ℝ) (c : Tower.ControlMember Tower.flatScheme) (tD t₁ : ℝ) (hDt : tD ≤ t₁)
    (htkDlt : T.pl.t k < tD)
    (hrunD : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c β Λ a tD)
    (hregD : T'.RunRegular k tD)
    (hrun₁ : T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c β Λ a t₁)
    (hreg₁ : T'.RunRegular k t₁)
    (hB : T'.BaseOKRing Cn b)
    (hrest : k = 0 → derivWithin T'.pl.ψ (Icc 0 tD) 0 = 0) :
    ∃ Tf : TowerData g κc Pr, T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      Tf k c β Λ a tD ∧
      Tf.RunRegular k tD ∧
      (Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ Tf.pl) c.D = 0 →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop Tf k c β Λ a t₁ ∧
        Tf.RunRegular k t₁) ∧
      Tf.BaseOKRing Cn b ∧ Tf.pl.t (k + 1) = tD ∧ Tf.pl.Dsel k = c.D ∧
      (∀ m, m ≠ k + 1 → Tf.pl.t m = T'.pl.t m) ∧
      Tf.pl.base = T'.pl.base ∧ Tf.pl.P = T'.pl.P ∧ Tf.pl.manStart = T'.pl.manStart ∧
      Tf.pl.ψ = T'.pl.ψ ∧
      Tf.pl.θL = T'.pl.θL ∧ Tf.pl.omL = T'.pl.omL ∧ Tf.pl.uL = T'.pl.uL ∧ Tf.pl.X = T'.pl.X ∧
      Tf.pl.Phi = T'.pl.Phi ∧
      Tf.pl.Rhat = T'.pl.Rhat ∧ Tf.GamBar = T'.GamBar ∧ Tf.vSt = T'.vSt ∧ Tf.omSt = T'.omSt ∧
      Tf.xc = T'.xc ∧ Tf.node = T'.node := by
  classical
  have htkD : T.pl.t k ≤ tD := hrunD.2.2.2.1
  have htk' : T'.pl.t k = T.pl.t k := (hrunD.1.pl.times k le_rfl).1
  let Tpl : BoussinesqBlowup.Tower.TowerData κc Pr := ⟨T'.pl.base, T'.pl.P,
      Function.update T'.pl.t (k + 1) tD,
      T'.pl.manStart, T'.pl.ψ,
    Function.update T'.pl.Dsel k c.D, T'.pl.θL, T'.pl.omL, T'.pl.uL, T'.pl.X, T'.pl.Phi, T'.pl.Rhat⟩
  let Tf : TowerData g κc Pr := ⟨Tpl, T'.GamBar, T'.vSt, T'.omSt, T'.xc, T'.node⟩
  have rl_t : ∀ {m : ℕ}, m ≠ k + 1 → Tf.pl.t m = T'.pl.t m := fun {m} hm ↦ by grind
  have rl_t_same : Tf.pl.t (k + 1) = tD := by grind
  have rl_Dsel : ∀ {m : ℕ}, m ≠ k → Tf.pl.Dsel m = T'.pl.Dsel m := fun {m} hm ↦ by grind
  have rl_Dsel_same : Tf.pl.Dsel k = c.D := by grind
  have rl_tIn : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.tIn m = T'.pl.tIn m := fun {m} hm ↦ by
    unfold Tower.TowerData.tIn; exact rl_t (by omega)
  have rl_ramp : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.ramp m = T'.pl.ramp m := fun {m} hm ↦ by
    funext t; unfold Tower.TowerData.ramp; rw [rl_tIn hm]; rfl
  have rl_growth : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.growth m = T'.pl.growth m := fun {m} hm ↦ by
    funext t; unfold Tower.TowerData.growth; rw [rl_tIn hm]
  have rl_whatD : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.whatD m = T'.pl.whatD m := fun {m} hm ↦ by
    funext t; unfold Tower.TowerData.whatD; rw [rl_tIn hm]
  have rl_Theta : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.Theta m = T'.pl.Theta m := fun {m} hm ↦ by
    funext t; unfold Tower.TowerData.Theta; rw [rl_ramp hm, rl_growth hm]
  have rl_Agrad : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.Agrad m = T'.pl.Agrad m := fun {m} hm ↦ by
    funext t; unfold Tower.TowerData.Agrad; rw [rl_Theta hm]; rfl
  have rl_slow' : ∀ {j : ℕ}, j ≤ k → Tf.pl.slow j = T'.pl.slow j := fun {j} hj ↦ by
    funext t; unfold Tower.TowerData.slow; rw [rl_Agrad (by omega)]; rfl
  have rl_slow : Tf.pl.slow k = T'.pl.slow k := rl_slow' le_rfl
  have rl_cwt : ∀ {m : ℕ}, m ≤ k + 1 → ∀ t, Tf.cwt m t = T'.cwt m t := fun {m} hm t ↦
    TowerData.cwt_congr_of_slow Tf T' m t fun _ ↦ by rw [rl_slow' (by omega)]
  have rl_frameAt : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.frameAt m = T'.pl.frameAt m := fun {m} hm ↦ by
    unfold Tower.TowerData.frameAt; rw [rl_tIn hm]
  have rl_bg : ∀ {m : ℕ}, m ≤ k + 1 → ∀ τ, Tf.pl.bg m τ = T'.pl.bg m τ := fun {m} hm τ ↦ by
    unfold Tower.TowerData.bg; rw [rl_tIn hm, rl_frameAt hm]; rfl
  have rl_nu : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.nu m = T'.pl.nu m := fun {m} hm ↦ by
    unfold Tower.TowerData.nu Tower.TowerData.Aflat4 Tower.TowerData.Glt;
        rw [rl_tIn hm, rl_bg hm]; rfl
  have rl_Omega : ∀ {m : ℕ}, m ≤ k + 1 → Tf.pl.Omega m = T'.pl.Omega m := fun {m} hm ↦ by
    funext t; unfold Tower.TowerData.Omega; rw [rl_nu hm, rl_ramp hm, rl_whatD hm]; rfl
  have rl_sigmaFlat : ∀ {m : ℕ}, m ≤ k → Tf.pl.sigmaFlat m = T'.pl.sigmaFlat m := fun {m} hm ↦ by
    unfold Tower.TowerData.sigmaFlat Tower.TowerData.Aflat;
        rw [rl_Agrad (by omega), rl_t (by omega)]
  have rl_nbg : ∀ {m : ℕ}, m ≤ k + 1 → ∀ τ, Tf.nbg m τ = T'.nbg m τ := fun {m} hm τ ↦ by
    unfold TowerData.nbg; rw [rl_tIn hm, rl_frameAt hm]; rfl
  have hsum : ∀ t' : ℝ, (∑ m ∈ Finset.range (k + 2), if Tf.pl.tIn m ≤
      t' then Tf.cwt m t' • Tf.pl.uL m t' 0 else 0) =
      ∑ m ∈ Finset.range (k + 2), if T'.pl.tIn m ≤
        t' then T'.cwt m t' • T'.pl.uL m t' 0 else 0 := fun t' ↦
    Finset.sum_congr rfl fun m hm ↦ by
      rw [rl_tIn (by simp at hm; omega), rl_cwt (by simp at hm; omega)]
  have transport : ∀ s : ℝ, tD ≤ s →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c β Λ a s →
      T'.RunRegular k s → (Tf.pl.t (k + 1) < s →
        Tower.TowerData.landingFn Tower.flatScheme k (fun _ ↦ Tf.pl) c.D = 0) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop Tf k c β Λ a s ∧
      Tf.RunRegular k s := by
    intro s hDs hrunS hreg hhon
    obtain ⟨hA, hβ, hst, htk, htm, -, hΛ, ha, hpin, hlt, hout, hwin, hψs, hends, hkc, hman,
        hsteer, hreal, hNK, hUK⟩ := hrunS
    have hA' : T.AgreesUpTo Tf k :=
      ⟨⟨hA.pl.base, fun m hm ↦ ⟨(hA.pl.params m hm).1, fun hmk ↦ by
        rw [rl_Dsel (by omega)]; exact (hA.pl.params m hm).2 hmk⟩,
        fun m hm ↦ ⟨by rw [rl_t (by omega)]; exact (hA.pl.times m hm).1, (hA.pl.times m hm).2⟩,
          hA.pl.control, hA.pl.control_deriv,
        hA.pl.fields, hA.pl.kin⟩, hA.gamBar, hA.steer, hA.site, hA.site_deriv, hA.nodes,
          hA.nodes_deriv, hA.node_succ⟩
    have hreal' : ∀ m, 1 ≤ m → m ≤ k + 1 →
        (PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b).realised Tf m s := by
      intro m hm1 hm
      obtain ⟨R', hK', hθ, hom, hu, hσ, hΩ, hsm⟩ := hreal m hm1 hm
      obtain ⟨R, hX, hΦ, hRt, -, -, -, hxi, hsig, hOm, hEx, -, -, -, -, hlay, -⟩ :=
        isKinOnRing_transport_aux_cast (κ := κc) (p := Tf.pl.P m) (p' := T'.pl.P m)
          (B := Tf.nbg m s) (B' := T'.nbg m s)
          rfl (rl_nbg hm s) R'
      have hKf : Tf.IsKinOnRing m s R :=
        (isKinOnRing_transport_aux_kin Tf T' m s R' R hX.symm hΦ.symm hRt.symm hxi.symm hEx.symm
          (rl_tIn hm).symm
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)).1 hK'
      obtain ⟨hlg, hlo, hlv⟩ := hlay Kop Pr (Tf.pl.N (m - 1)) χ₀
      refine ⟨R, hKf, fun t' ht' x ↦ ?_, fun t' ht' x ↦ ?_, fun t' ht' x ↦
          ?_, ?_, fun hm1' t' ht' ↦ ?_, fun t' ht' ↦ ?_⟩
      · rw [hlg]; exact hθ t' (by rwa [rl_tIn hm] at ht') x
      · rw [hlo]; exact hom t' (by rwa [rl_tIn hm] at ht') x
      · rw [hlv]; exact hu t' (by rwa [rl_tIn hm] at ht') x
      · rcases eq_or_lt_of_le hm with hmk | hmk
        · intro _
          subst hmk
          exact R1primeRowRing_above_s_pot_0_aux_sigma Tf (k + 1) hm1 s R hKf
            ⟨by rw [rl_tIn le_rfl, rl_t_same]; change T'.pl.t (k + 1 - 1) ≤
                 tD; rw [Nat.add_sub_cancel, htk']; exact htkD,
              by rw [rl_t_same]; exact hDs⟩
        · intro hle
          have hmk' : m ≤ k := by omega
          rw [rl_t (by omega), hsig, rl_sigmaFlat hmk']
          rw [rl_t (by omega)] at hle
          exact hσ hle
      · rw [rl_Omega hm, hOm, rl_nbg hm s]
        exact hΩ hm1' t' (by rwa [rl_tIn hm] at ht')
      · rw [hlg, hlo, hlv, rl_nbg hm s]
        exact hsm t' (by rwa [rl_tIn hm] at ht')
    refine ⟨⟨hA', hβ, hst, htk, htm, hhon, hΛ, ha, hpin, hlt, hout, hwin, hψs, hends, fun m hm1 hm ↦
        ?_, fun h ↦ ?_,
      hsteer, hreal', ?_, ?_⟩, ?_⟩
    · rw [rl_tIn hm]; exact hkc m hm1 hm
    · rw [rl_slow]; exact hman h
    · exact ⟨fun t' ht' ↦ by rw [hsum]; exact hNK.centre t' ht',
        fun j hj t' ht' h0 ↦ by rw [rl_tIn hj] at ht' ⊢; exact hNK.nodes j hj t' ht' h0,
        fun j hj1 hj h ↦ by rw [rl_tIn hj] at h ⊢; exact hNK.insert j hj1 hj h, hNK.centre_cont,
        fun j hj ↦ by rw [rl_tIn hj]; exact hNK.nodes_cont j hj, fun j hj ↦ by
          rw [rl_tIn hj]; exact hNK.nodes_C1 j hj,
        by rw [hsum]; exact hNK.centre_at, fun j hj h ↦ by
          rw [rl_tIn hj] at h; exact hNK.nodes_at j hj h⟩
    · exact ⟨fun m hm t ht htin y hy ↦ hUK.1 m hm t ht (by rwa [rl_tIn hm] at htin) y hy, hUK.2⟩
    · refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm ↦ ?_, hreg.vSt, hreg.omSt, hreg.gamBar,
          hreg.site, hreg.siteOK,
        fun m hm ↦ ?_, fun m hm ↦ ?_, fun m hm1 hm ↦ ?_, fun i hi ↦ ?_, fun i j hij hj ↦
          ?_, ?_, fun m hm ↦ ?_, hreg.admSt,
        fun m hm1 hm ↦ ?_⟩
      · rw [rl_tIn hm]; exact hreg.uL m hm
      · rw [rl_tIn hm]; exact hreg.omL m hm
      · rw [rl_tIn hm]; exact hreg.thL m hm
      · rw [rl_tIn hm]; exact hreg.nodes m hm
      · rw [rl_tIn hm]; exact hreg.nodesOK m hm
      · rw [rl_tIn hm]; exact hreg.xi m hm1 hm
      · rw [rl_tIn hi]; exact hreg.tIn_nonneg i hi
      · rw [rl_tIn (hij.trans hj), rl_tIn hj]; exact hreg.tIn_mono i j hij hj
      · show Tf.pl.t k < Tf.pl.t (k + 1)
        rw [rl_t (by omega), rl_t_same, htk']; exact htkDlt
      · rw [rl_tIn hm]; exact hreg.adm m hm
      · rw [rl_tIn hm]; exact hreg.X2 m hm1 hm
  have hBf : Tf.BaseOKRing Cn b := by
    refine ⟨by rw [rl_t (by omega)]; exact hB.t_zero, ⟨hB.rest.1, ?_⟩, hB.free_window, hB.kapC_eq,
      hB.normalisation, hB.N0_ge, hB.N0r0, hB.GamBar_eq, hB.xc_zero, hB.node_zero, hB.gam0_init,
        hB.om0_init, hB.v0_init,
      hB.layer0, hB.beta1, hB.steer1, hB.units1, hB.manStart1, fun t' ht' ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos k with hk0 | hkp
      · subst hk0
        have e1 : Tf.pl.t 1 = tD := rl_t_same
        change derivWithin T'.pl.ψ (Icc 0 (Tf.pl.t 1)) 0 = 0
        rw [e1]; exact hrest rfl
      · change derivWithin T'.pl.ψ (Icc 0 (Tf.pl.t 1)) 0 = 0
        rw [rl_t (by omega)]; exact hB.rest.2
    · rw [rl_growth (by omega), rl_whatD (by omega)]; exact hB.free_growth t' ht'
  obtain ⟨hrunfD, hregfD⟩ := transport tD le_rfl hrunD hregD
    (fun h ↦ by rw [rl_t_same] at h; exact absurd h (lt_irrefl _))
  exact ⟨Tf, hrunfD, hregfD, fun hland ↦ transport t₁ hDt hrun₁ hreg₁ (fun _ ↦ hland), hBf,
      rl_t_same, rl_Dsel_same,
    fun m hm ↦ rl_t hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
end EulerBlowup.Ring.Tower
