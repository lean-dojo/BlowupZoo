/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Prufer
import BoussinesqBlowup.StageStep.Landing.Selection.SlopeFloor
import EulerBlowup.StageStep.GrowthTail
import EulerBlowup.StageStep.OverTiltTail
import EulerBlowup.StageStep.PreCrossTail
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

import EulerBlowup.StageStep.GrowthTailRing.DipFloor
public import EulerBlowup.StageStep.GrowthTailRing.DressedCoeffs
import CAS.CEGA

/-!
# The growth tail and the propagator along the flat manoeuvre

After slow time 8/5 the log growth of the child rises by at most 9/20, and it does not fall while
the tilt stays nonnegative (`growth_tail_ring`). The flat over-tilt trajectory is unique
(`flatOverTilt_unique_upTo`), and a dressed prefix keeps the ratio `V/Θ` in a band
(`ratio_band_prefix`). The recipe propagator is a cocycle, and a Grönwall bound with the bounds on
the over-tilt segment gives the propagator bound of a growing layer up to the end of the window
(`growing_H1R_along_s_bh_1_aux_core3`).
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- The growth component of the reduced run `zOf k` at slow time `s` is the growth of layer `k + 1`
at the corresponding time. -/
theorem growth_tail_ring_aux_zOf (T' : TowerData g κc Pr) (k : ℕ) (s : ℝ) :
    (T'.pl.zOf k s).Θ = T'.pl.growth (k + 1) (T'.pl.ofSlow k s) := by rfl

/-- Growth tail before the crossing on the ring: for a dressed pre-crossing run in the realized box
with `ψ₀ ≤ 1/800` and `Θ > 0` up to `S`, the log of the growth of layer `k + 1` rises by at most
`9/20` from slow time `8/5` to any `s ≤ S`, and the growth does not drop below its value at
`8/5`. -/
theorem growth_tail_ring_aux_pre (hW : LandingWindowsW) (T' : TowerData g κc Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ w)
    (hψpos : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1)) c₀ Θ₀ w flatControl d) (S : ℝ)
    (htraj : ∀ s ∈ Icc 0 S, R.x s = T'.pl.zOf k s) (hS : S ≤ R.sv)
    (hΘpos : ∀ s ∈ Icc 0 S, 0 < (R.x s).Θ) :
    ∀ s ∈ Icc (8 / 5 : ℝ) S,
      Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + 9 / 20 ∧
      T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ T'.pl.growth (k + 1) (T'.pl.ofSlow k s) := by
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψpos : 0 < (T'.pl.psi0 (k + 1)) := hB.ψ₀_pos
  have hψ1 : (T'.pl.psi0 (k + 1)) ≤ 1 / 100 := hB.ψ₀_le
  have hc₀ := hB.c₀_mem
  have hw := hB.w_mem
  obtain ⟨⟨_, hsv2⟩, -, -, hr⟩ :=
    hW.realizedBig.crossing (T'.pl.psi0 (k + 1)) c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd hRB R
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hRB.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  rcases lt_or_ge S (8 / 5) with hS85 | hS85
  · intro s hs; exact absurd (hs.1.trans hs.2) (not_le.2 hS85)
  have hS91 : S ≤ 1.91 := hS.trans (by linarith)
  have hpre := preCross_tail (T'.pl.psi0 (k + 1)) c₀ Θ₀ w S hψpos hψ1 ⟨hc₀.1, hc₀.2⟩ hΘ₀ hw.1 d heps
      hΛ hη hS85 hS91
    R.x R.init (R.solves.1.mono (Icc_subset_Icc_right hS)) (fun t ht ↦
      R.solves.2 t ⟨ht.1, ht.2.trans_le hS⟩)
    (fun t ht ↦ R.before t ⟨ht.1.le, ht.2.trans_le hS⟩) hΘpos
    (fun t ht ↦ (hr t ⟨ht.1, ht.2.trans hS⟩).trans (by norm_num))
  have hgr : ∀ s ∈ Icc 0 S, T'.pl.growth (k + 1) (T'.pl.ofSlow k s) = (R.x s).Θ := fun s hs ↦ by
    rw [← growth_tail_ring_aux_zOf, ← htraj s hs]
  intro s hs
  rw [hgr s ⟨by linarith [hs.1], hs.2⟩, hgr (8 / 5) ⟨by norm_num, hS85⟩]
  have h := hpre s hs
  exact ⟨by linarith [h.1], h.2⟩

/-- Along a dressed pre-crossing run with `Θ > 0`, the growth of layer `k + 1` increases in slow
time. -/
theorem growth_tail_ring_aux_preMono (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ w)
    (d : ReducedSystem.Dressing) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (R : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 (k + 1)) c₀ Θ₀ w flatControl d) (S : ℝ)
    (htraj : ∀ s ∈ Icc 0 S, R.x s = T'.pl.zOf k s) (hS : S ≤ R.sv)
    (hΘpos : ∀ s ∈ Icc 0 S, 0 < (R.x s).Θ) :
    MonotoneOn (fun s ↦ T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) (Icc 0 S) := by
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < T'.pl.psi0 (k + 1) := hB.ψ₀_pos
  have hψ1 : T'.pl.psi0 (k + 1) ≤ 1 / 100 := hB.ψ₀_le
  obtain ⟨hw0, -⟩ := hB.w_mem
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  rcases lt_or_ge S 0 with hS0 | hS0
  · intro a ha b _ _; exact absurd (ha.1.trans ha.2) (not_le.2 hS0)
  have hgc : ContinuousOn R.x (Icc 0 S) := R.solves.1.mono (Icc_subset_Icc_right hS)
  have hIoo : ∀ t ∈ Ioo 0 S, t ∈ Ioo 0 R.sv := fun t ht ↦ ⟨ht.1, ht.2.trans_le hS⟩
  have hΘc : ContinuousOn (fun s ↦ (R.x s).Θ) (Icc 0 S) :=
    (continuous_apply 2).comp_continuousOn hgc
  have hVc : ContinuousOn (fun s ↦ (R.x s).V) (Icc 0 S) :=
    (continuous_apply 3).comp_continuousOn hgc
  have hΘd : ∀ t ∈ Ioo (0 : ℝ) S, HasDerivAt (fun s ↦ (R.x s).Θ)
      ((1 + d.ε₂ t) * ((R.x t).V / feedDen (T'.pl.psi0 (k + 1)) (R.x t).C)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (R.solves.2 t (hIoo t ht))) 2).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux (T'.pl.psi0 (k + 1)) d t (R.x t)).2.2.1
  have hVd : ∀ t ∈ Ioo (0 : ℝ) S, HasDerivAt (fun s ↦ (R.x s).V)
      ((1 + d.ε₃ t) * (BoussinesqBlowup.torque (T'.pl.psi0 (k + 1)) (flatStep t)
        (R.x t).C * (R.x t).Θ)) t := fun t ht ↦
    ((hasDerivAt_pi.1 (R.solves.2 t (hIoo t ht))) 3).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux (T'.pl.psi0 (k + 1)) d t (R.x t)).2.2.2
  have hV0 : 0 ≤ (R.x 0).V := by
    rw [R.init]; simp only [St.V, rsInit, Fin.isValue, Matrix.cons_val]; positivity
  have hVmono : MonotoneOn (fun s ↦ (R.x s).V) (Icc 0 S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 S) hVc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hVd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hVd t ht).deriv]
      obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
      have htq : 0 < BoussinesqBlowup.torque (T'.pl.psi0 (k + 1)) (flatStep t) (R.x t).C :=
        ReducedSystem.torque_pos hψ (mul_nonneg hψ.le h0) (by nlinarith [Real.pi_gt_three])
          (by simpa [flatControl] using R.before t ⟨ht.1.le, ht.2.trans_le hS⟩)
      exact mul_nonneg (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2])
          (mul_nonneg htq.le (hΘpos t (Ioo_subset_Icc_self ht)).le)
  have hVnn : ∀ t ∈ Icc (0 : ℝ) S, 0 ≤ (R.x t).V :=
    fun t ht ↦ hV0.trans (hVmono (left_mem_Icc.2 hS0) ht ht.1)
  have hΘmono : MonotoneOn (fun s ↦ (R.x s).Θ) (Icc 0 S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 S) hΘc ?_ ?_
    · rw [interior_Icc]; intro t ht; exact (hΘd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hΘd t ht).deriv]
      refine mul_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1])
          (div_nonneg (hVnn t (Ioo_subset_Icc_self ht)) ?_)
      simp only [feedDen]; positivity
  exact hΘmono.congr (fun s hs ↦ by
    change (R.x s).Θ = T'.pl.growth (k + 1) (T'.pl.ofSlow k s)
    rw [htraj s hs, growth_tail_ring_aux_zOf])

/-- Growth tail along a flat manoeuvre up to slow time `S`: the log of the growth rises by at most
`9/20` after slow time `8/5`, and the growth stays at least its value at `8/5` while `V ≥ 0` after
the crossing. -/
theorem growth_tail_ring_aux_at (hW : LandingWindowsW) (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ w)
    (hψpos : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (M : ReducedSystem.FlatManoeuvre (T'.pl.psi0 (k + 1)) c₀ Θ₀ w d) (hMD : M.D = c.D) (S : ℝ)
    (htraj : ∀ s ∈ Icc 0 S, M.traj s = T'.pl.zOf k s)
    (hS : S ≤ M.SD)
    (hΘpos : ∀ s ∈ Icc 0 S, 0 < (M.traj s).Θ) :
    (∀ s ∈ Icc (8 / 5 : ℝ) S,
      Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + 9 / 20) ∧
    (∀ s ∈ Icc (8 / 5 : ℝ) S, (∀ u ∈ Icc M.R.sv s, 0 ≤ (M.traj u).V) →
      T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) := by
  have hRB : d.InRealizedBigBox := by
    rcases Nat.lt_or_ge k 2 with h | h
    · exact hbig (by omega)
    · exact growth_tail_ring_aux_box (hsmall h)
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψpos : 0 < (T'.pl.psi0 (k + 1)) := hB.ψ₀_pos
  have hψ1 : (T'.pl.psi0 (k + 1)) ≤ 1 / 100 := hB.ψ₀_le
  have hc₀ := hB.c₀_mem
  have hw := hB.w_mem
  obtain ⟨⟨hsv1, hsv2⟩, ⟨hσ1, _⟩, ⟨-, hrv⟩, hr⟩ :=
    hW.realizedBig.crossing (T'.pl.psi0 (k + 1)) c₀ Θ₀ w ⟨hB, hΘ₀⟩ d hd hRB M.R
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hRB.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  have hD1 : M.D ≤ 8 / 5 := by rw [hMD]; have := c.le; simp [Tower.flatScheme] at this; linarith
  have hSD : M.SD = M.R.sv + M.D := rfl
  have hgr : ∀ s ∈ Icc 0 S, T'.pl.growth (k + 1) (T'.pl.ofSlow k s) = (M.traj s).Θ := fun s hs ↦ by
    rw [← growth_tail_ring_aux_zOf, ← htraj s hs]
  have htrajR : ∀ s, s ≤ M.R.sv → M.traj s = M.R.x s := fun s hs ↦ by
    simp [ReducedSystem.FlatManoeuvre.traj, hs]
  have htrajY : ∀ s, M.R.sv < s → s ≤ M.R.sv + M.D → M.traj s = M.y s := fun s h1 h2 ↦ by
    simp [ReducedSystem.FlatManoeuvre.traj, not_le.2 h1, h2]
  set T₀ := min S M.R.sv with hT₀def
  have hT₀S : T₀ ≤ S := by rw [hT₀def]; exact min_le_left _ _
  have hT₀v : T₀ ≤ M.R.sv := by rw [hT₀def]; exact min_le_right _ _
  have hleT₀ : ∀ s, s ≤ S → s ≤ M.R.sv → s ≤ T₀ := fun s h1 h2 ↦ by rw [hT₀def]; exact le_min h1 h2
  have hΘR : ∀ s ∈ Icc 0 T₀, 0 < (M.R.x s).Θ := fun s hs ↦ by grind
  have hy0 : M.y M.R.sv = M.R.x M.R.sv := M.overTilt.1
  have hΘY : ∀ s ∈ Icc M.R.sv (M.R.sv + M.D), s ≤ S → 0 < (M.y s).Θ := fun s hs hsS ↦ by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hy0]; rw [← h] at hsS; exact hΘR M.R.sv ⟨M.R.sv_pos.le, hleT₀ _ hsS le_rfl⟩
    · have := hΘpos s ⟨M.R.sv_pos.le.trans hs.1, hsS⟩; rwa [htrajY s h hs.2] at this
  rcases lt_or_ge S (8 / 5) with hS85 | hS85
  · exact ⟨fun s hs ↦ absurd (hs.1.trans hs.2) (not_le.2 hS85), fun s hs ↦
        absurd (hs.1.trans hs.2) (not_le.2 hS85)⟩
  have hT₀85 : 8 / 5 ≤ T₀ := hleT₀ _ hS85 (by linarith)
  have hT₀91 : T₀ ≤ 1.91 := hT₀v.trans (by linarith)
  have hpre := preCross_tail (T'.pl.psi0 (k + 1)) c₀ Θ₀ w T₀ hψpos hψ1 ⟨hc₀.1, hc₀.2⟩ hΘ₀ hw.1 d
      heps hΛ hη hT₀85 hT₀91
    M.R.x M.R.init (M.R.solves.1.mono (Icc_subset_Icc_right hT₀v)) (fun t ht ↦
      M.R.solves.2 t ⟨ht.1, ht.2.trans_le hT₀v⟩)
    (fun t ht ↦ M.R.before t ⟨ht.1.le, ht.2.trans_le hT₀v⟩) hΘR
    (fun t ht ↦ (hr t ⟨ht.1, ht.2.trans hT₀v⟩).trans (by norm_num))
  have hflat1 : flatControl M.R.sv = 1 := by
    change flatStep M.R.sv = 1; exact ReducedSystem.flatStep_of_one_le M.R.sv (by linarith)
  have htan : 0 < Real.tan (T'.pl.psi0 (k + 1)) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψpos (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  have hCv : (M.R.x M.R.sv).C = (T'.pl.psi0 (k + 1)) / Real.tan (T'.pl.psi0 (k + 1)) := by
    have h := M.R.crossing
    rw [hflat1] at h
    unfold BoussinesqBlowup.overTilt at h
    rw [mul_one] at h
    field_simp at h
    field_simp
    linarith
  obtain ⟨hC0, hC1⟩ := crossC_bounds (T'.pl.psi0 (k + 1)) hψpos hψ1
  have hΦv : 1.39 ≤ (M.R.x M.R.sv).Φ := by
    have hσ : 1.3965 ≤ ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) *
        Real.tan (T'.pl.psi0 (k + 1)) / (T'.pl.psi0 (k + 1)) := hσ1
    have hratio : Real.tan (T'.pl.psi0 (k + 1)) / (T'.pl.psi0 (k + 1)) ≤ 1 / 0.9999 := by
      rw [div_le_div_iff₀ hψpos (by norm_num), one_mul]
      have := hC0; rw [le_div_iff₀ htan] at this; linarith
    have hηv : |d.η M.R.sv (M.R.x M.R.sv).C| ≤ 0.00032 * 1 + 0.002 := by
      unfold ReducedSystem.Dressing.η
      have hCle : |(M.R.x M.R.sv).C| ≤ 1 := by rw [hCv, abs_of_nonneg (by linarith)]; exact hC1.le
      calc |d.Λ M.R.sv * (M.R.x M.R.sv).C + d.ηadd M.R.sv| ≤ |d.Λ M.R.sv * (M.R.x M.R.sv).C| +
            |d.ηadd M.R.sv| := abs_add_le _ _
        _ ≤ 0.00032 * 1 + 0.002 := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul (hΛ M.R.sv) hCle (abs_nonneg _) (by norm_num)) (hη M.R.sv)
    have hpos : 0 < Real.tan (T'.pl.psi0 (k + 1)) / (T'.pl.psi0 (k + 1)) := div_pos htan hψpos
    have h1 : 1.3965 ≤ ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) *
        (Real.tan (T'.pl.psi0 (k + 1)) / (T'.pl.psi0 (k + 1))) := by rwa [← mul_div_assoc]
    have h2 : (M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C ≥ 1.3965 * 0.9999 := by
      by_contra hcon; push Not at hcon
      have : ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) *
          (Real.tan (T'.pl.psi0 (k + 1)) / (T'.pl.psi0 (k + 1))) <
          1.3965 * 0.9999 * (1 / 0.9999) := by
        rcases le_or_gt 0 ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) with hnn | hneg
        · calc _ ≤ ((M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C) *
                (1 / 0.9999) := mul_le_mul_of_nonneg_left hratio hnn
            _ < _ := mul_lt_mul_of_pos_right hcon (by norm_num)
        · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hneg.le hpos.le) (by norm_num)
      linarith
    linarith [le_abs_self (d.η M.R.sv (M.R.x M.R.sv).C)]
  have hmain_ot : ∀ S', S' ∈ Icc M.R.sv (M.R.sv + M.D) → S' ≤ S →
      (∀ s ∈ Icc M.R.sv S', Real.log (M.y s).Θ ≤ Real.log (M.y M.R.sv).Θ + 17 / 100) ∧
      (∀ s ∈ Icc M.R.sv S', (∀ u ∈ Icc M.R.sv s, 0 ≤ (M.y u).V) → (M.y M.R.sv).Θ ≤ (M.y s).Θ) :=
        fun S' hS' hS'S ↦
    overTilt_tail (T'.pl.psi0 (k + 1)) M.σv M.D M.R.sv S' hψpos hψ1
      (by change 0 ≤ ReducedSystem.dressedCoastSigma (T'.pl.psi0 (k + 1)) d M.R.sv
           (M.R.x M.R.sv); linarith)
      hD1 d heps hΛ hη
      (M.R.x M.R.sv) hCv hΦv (hrv.trans (by norm_num)) M.y M.overTilt hS' (fun s hs ↦
        hΘY s ⟨hs.1, hs.2.trans hS'.2⟩ (hs.2.trans hS'S))
  refine ⟨fun s hs ↦ ?_, fun s hs hV ↦ ?_⟩
  · have hs0 : s ∈ Icc 0 S := ⟨by linarith [hs.1], hs.2⟩
    have h85 : (8/5 : ℝ) ∈ Icc 0 S := ⟨by norm_num, hS85⟩
    rw [hgr s hs0, hgr (8/5) h85, htrajR (8/5) (by linarith)]
    rcases le_or_gt s M.R.sv with hle | hgt
    · rw [htrajR s hle]
      have := (hpre s ⟨hs.1, hleT₀ s hs.2 hle⟩).1; linarith
    · have hsD : s ≤ M.R.sv + M.D := by rw [← hSD]; exact hs.2.trans hS
      have hvS : M.R.sv ≤ S := hgt.le.trans hs.2
      rw [htrajY s hgt hsD]
      have h1 := (hmain_ot s ⟨hgt.le, hsD⟩ hs.2).1 s ⟨hgt.le, le_rfl⟩
      have h2 := (hpre M.R.sv ⟨by linarith, hleT₀ _ hvS le_rfl⟩).1
      rw [hy0] at h1; linarith
  · have hs0 : s ∈ Icc 0 S := ⟨by linarith [hs.1], hs.2⟩
    have h85 : (8/5 : ℝ) ∈ Icc 0 S := ⟨by norm_num, hS85⟩
    rw [hgr s hs0, hgr (8/5) h85, htrajR (8/5) (by linarith)]
    rcases le_or_gt s M.R.sv with hle | hgt
    · rw [htrajR s hle]; exact (hpre s ⟨hs.1, hleT₀ s hs.2 hle⟩).2
    · have hsD : s ≤ M.R.sv + M.D := by rw [← hSD]; exact hs.2.trans hS
      have hvS : M.R.sv ≤ S := hgt.le.trans hs.2
      rw [htrajY s hgt hsD]
      have hV' : ∀ u ∈ Icc M.R.sv s, 0 ≤ (M.y u).V := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with h | h
        · rw [← h, hy0]; have := hV M.R.sv ⟨le_rfl, hgt.le⟩; rwa [htrajR M.R.sv le_rfl] at this
        · have := hV u hu; rwa [htrajY u h (hu.2.trans hsD)] at this
      have h1 := (hmain_ot s ⟨hgt.le, hsD⟩ hs.2).2 s ⟨hgt.le, le_rfl⟩ hV'
      have h2 := (hpre M.R.sv ⟨by linarith, hleT₀ _ hvS le_rfl⟩).2
      rw [hy0] at h1; linarith

/-- The growth tail of a ring stage: along the selected flat manoeuvre, from slow time `8/5` until
landing the logarithm of the growth of layer `k + 1` rises by at most `9/20`, and the growth stays
at least its value at `8/5` as long as the drive has been nonnegative since the crossing. -/
theorem growth_tail_ring (hW : LandingWindowsW) (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : Tower.ControlMember Tower.flatScheme)
    (c₀ Θ₀ w : ℝ) (hbox : IsBoxPoint (T'.pl.psi0 (k + 1)) c₀ Θ₀ w)
    (hψpos : T'.pl.psi0 (k + 1) ≤ 1 / 800)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hbig : k = 1 → d.InRealizedBigBox)
    (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (M : ReducedSystem.FlatManoeuvre (T'.pl.psi0 (k + 1)) c₀ Θ₀ w d) (hMD : M.D = c.D)
    (htraj : ∀ s ∈ Icc 0 M.SD, M.traj s = T'.pl.zOf k s)
    (hS : T'.pl.slow k (T'.pl.t (k + 1)) ≤ M.SD)
    (hΘpos : ∀ s ∈ Icc 0 M.SD, 0 < (M.traj s).Θ) :
    (∀ s ∈ Icc (8 / 5 : ℝ) (T'.pl.slow k (T'.pl.t (k + 1))),
      Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) ≤
        Real.log (T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5))) + 9 / 20) ∧
    (∀ s ∈ Icc (8 / 5 : ℝ) (T'.pl.slow k (T'.pl.t (k + 1))),
      (∀ u ∈ Icc M.R.sv s, 0 ≤ (M.traj u).V) →
      T'.pl.growth (k + 1) (T'.pl.ofSlow k (8 / 5)) ≤ T'.pl.growth (k + 1) (T'.pl.ofSlow k s)) := by
  exact growth_tail_ring_aux_at hW T' k hk c c₀ Θ₀ w hbox hψpos d hd hbig hsmall M hMD
      (T'.pl.slow k (T'.pl.t (k + 1)))
    (fun s hs ↦ htraj s ⟨hs.1, hs.2.trans hS⟩) hS (fun s hs ↦ hΘpos s ⟨hs.1, hs.2.trans hS⟩)

/-- Before the crossing a dressed reduced run under the flat control, started at `rsInit` and
staying under tilt, keeps `Θ ≥ Θ₀` and `V ≥ 0`. -/
theorem preCross_theta_pos (ψ₀ c₀ Θ₀ w T : ℝ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hΘ₀ : 0 < Θ₀)
    (hw : 0 ≤ w) (hT : 0 ≤ T)
    (d : ReducedSystem.Dressing)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (g : ℝ → St) (hg0 : g 0 = rsInit ψ₀ c₀ Θ₀ (w * Θ₀)) (hgc : ContinuousOn g (Icc 0 T))
    (hgd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt g (ReducedSystem.dressedRsField ψ₀ d t (flatControl t) (g t)) t)
    (hβ : ∀ t ∈ Ioo (0 : ℝ) T, BoussinesqBlowup.overTilt ψ₀ (flatControl t) (g t).C < 1) :
    ∀ s ∈ Icc (0 : ℝ) T, Θ₀ ≤ (g s).Θ ∧ 0 ≤ (g s).V := by
  have hΘc : ContinuousOn (fun s ↦ (g s).Θ) (Icc 0 T) := (continuous_apply 2).comp_continuousOn hgc
  have hVc : ContinuousOn (fun s ↦ (g s).V) (Icc 0 T) := (continuous_apply 3).comp_continuousOn hgc
  have hΘd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (g s).Θ) (((1 + d.ε₂ t) / feedDen ψ₀ (g t).C) * (g t).V) t :=
    fun t ht ↦
      (((hasDerivAt_pi.1 (hgd t ht)) 2).congr_deriv
        (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.1).congr_deriv
          (by ring)
  have hVd : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun s ↦ (g s).V)
      (((1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (flatStep t) (g t).C) * (g t).Θ) t :=
    fun t ht ↦
      (((hasDerivAt_pi.1 (hgd t ht)) 3).congr_deriv
        (ReducedSystem.flat_preCrossingRun_exists_field_aux ψ₀ d t (g t)).2.2.2).congr_deriv
          (by ring)
  have hP : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤ (1 + d.ε₂ t) / feedDen ψ₀ (g t).C := fun t _ ↦ by
    refine div_nonneg (by linarith [neg_abs_le (d.ε₂ t), (heps t).2.1]) ?_
    simp only [feedDen]; positivity
  have hQ : ∀ t ∈ Ioo (0 : ℝ) T, 0 ≤
      (1 + d.ε₃ t) * BoussinesqBlowup.torque ψ₀ (flatStep t) (g t).C :=
    fun t ht ↦ by
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux t
    have htq : 0 < BoussinesqBlowup.torque ψ₀ (flatStep t) (g t).C :=
      ReducedSystem.torque_pos hψ (mul_nonneg hψ.le h0) (by nlinarith [Real.pi_gt_three])
        (by simpa [flatControl] using hβ t ht)
    exact mul_nonneg (by linarith [neg_abs_le (d.ε₃ t), (heps t).2.2]) htq.le
  have hΘ0 : (g 0).Θ = Θ₀ := by rw [hg0]; simp [rsInit, St.Θ]
  have hV0 : 0 ≤ (g 0).V := by
    rw [hg0]; simp only [St.V, rsInit, Fin.isValue, Matrix.cons_val]; positivity
  have h := pairLaw_pos (fun s ↦ (g s).Θ) (fun s ↦ (g s).V) _ _ 0 T hT hΘc hVc hΘd hVd hP hQ
      (by rw [hΘ0]; exact hΘ₀) hV0
  intro s hs
  obtain ⟨h1, h2⟩ := h s hs
  exact ⟨by rw [hΘ0] at h1; exact h1, hV0.trans h2⟩

/-- Solutions of the flat over-tilt equation on `[sv, c]` with `C` bounded below are bounded. -/
private theorem flatOverTilt_unique_upTo_aux_bound {ψ₀ σv D sv c : ℝ} {d : ReducedSystem.Dressing}
    {xv : St} {f : ℝ → St}
    (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 2) (hσ : 0 ≤ σv) (hD : 0 < D) (hc : c ∈ Icc sv (sv + D))
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (hf0 : f sv = xv) (hfc : ContinuousOn f (Icc sv c))
    (hfd : ∀ t ∈ Ioo sv c, HasDerivAt f (ReducedSystem.flatOverTiltField ψ₀ σv D sv d t (f t)) t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc sv c, ‖f t‖ ≤ M := by
  have hτ0 : 0 ≤ Real.tan ψ₀ / ψ₀ :=
    div_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ.le
      (by linarith [Real.pi_gt_three])) hψ.le
  have hE : ∀ s ∈ Icc sv (sv + D), |1 + d.ε₁ s| ≤ 1.0015 ∧ |1 + d.ε₂ s| ≤ 1.0015 ∧
      |1 + d.ε₃ s| ≤ 1.0015 ∧
      |d.Λ s| ≤ 0.00032 ∧ |d.ηadd s| ≤ 0.002 := by
    intro s _
    refine ⟨(abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_,
      (abs_add_le _ _).trans ?_, hΛ s, hη s⟩
    · rw [abs_one]; linarith only [(heps s).1]
    · rw [abs_one]; linarith only [(heps s).2.1]
    · rw [abs_one]; linarith only [(heps s).2.2]
  have h := ReducedSystem.flatOverTilt_endState_continuous_apriori_aux (N := ‖xv‖)
      (Dhi := D) hψ hτ0 hσ hD le_rfl le_rfl hc hE
    (by norm_num) (by norm_num) (by norm_num) le_rfl hf0 hfc hfd
  obtain ⟨ΦB, CB, EB, hB⟩ : ∃ ΦB CB EB : ℝ, ∀ t ∈ Icc sv c, |(f t).Φ| ≤ ΦB ∧ |(f t).C| ≤ CB ∧
      (f t).Θ ^ 2 + (f t).V ^ 2 ≤ EB :=
    ⟨_, _, _, fun t ht ↦ let ⟨a, b, e, _⟩ := h t ht; ⟨a, b, e⟩⟩
  refine ⟨|ΦB| + |CB| + Real.sqrt |EB|, by positivity, fun t ht ↦ ?_⟩
  obtain ⟨a, b, e⟩ := hB t ht
  have hΘ : |(f t).Θ| ≤ Real.sqrt |EB| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f t).V, le_abs_self EB])
  have hV : |(f t).V| ≤ Real.sqrt |EB| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (f t).Θ, le_abs_self EB])
  have hs0 : 0 ≤ Real.sqrt |EB| := Real.sqrt_nonneg _
  exact ReducedSystem.flatOverTilt_endState_continuous_norm4_aux (by positivity)
    (b.trans (by linarith [le_abs_self CB, abs_nonneg ΦB]))
    (a.trans (by linarith [le_abs_self ΦB, abs_nonneg CB]))
    (hΘ.trans (by linarith [abs_nonneg ΦB, abs_nonneg CB]))
    (hV.trans (by linarith [abs_nonneg ΦB, abs_nonneg CB]))

/-- Uniqueness for the flat over-tilt equation: two solutions with the same value at the crossing
whose `C` stays at least `m > 0` agree on `[sv, c]`, for a `C¹` dressing. -/
theorem flatOverTilt_unique_upTo (ψ₀ σv D sv c : ℝ) (d : ReducedSystem.Dressing)
    (hd : d.IsC1) (hψ : 0 < ψ₀)
    (hψ' : ψ₀ ≤ 1 / 100)
    (hσ : 0 ≤ σv) (hD : 0 < D) (hc : c ∈ Icc sv (sv + D))
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (xv : St) (f g : ℝ → St) (hf0 : f sv = xv) (hg0 : g sv = xv)
    (hfc : ContinuousOn f (Icc sv c)) (hgc : ContinuousOn g (Icc sv c))
    (hfd : ∀ t ∈ Ioo sv c, HasDerivAt f (ReducedSystem.flatOverTiltField ψ₀ σv D sv d t (f t)) t)
    (hgd : ∀ t ∈ Ioo sv c, HasDerivAt g (ReducedSystem.flatOverTiltField ψ₀ σv D sv d t (g t)) t)
    (m : ℝ) (hm : 0 < m) (hfC : ∀ t ∈ Ioo sv c, m ≤ (f t).C) (hgC : ∀ t ∈ Ioo sv c, m ≤ (g t).C) :
    EqOn f g (Icc sv c) := by
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  have hψpi : ψ₀ < π / 2 := by linarith [Real.pi_gt_three]
  obtain ⟨Mf, -, hMf⟩ :=
    flatOverTilt_unique_upTo_aux_bound hψ hψ2 hσ hD hc heps hΛ hη hf0 hfc hfd
  obtain ⟨Mg, _, hMg⟩ := flatOverTilt_unique_upTo_aux_bound hψ hψ2 hσ hD hc heps hΛ hη hg0 hgc hgd
  obtain ⟨hden, -, -⟩ := ReducedSystem.flatOverTiltField_lipschitz ψ₀ σv D sv d hd hψ hψpi hσ hD
  have hE : ∀ s ∈ Icc sv (sv + D), |1 + d.ε₁ s| ≤ 1.0015 ∧ |1 + d.ε₂ s| ≤ 1.0015 ∧
      |1 + d.ε₃ s| ≤ 1.0015 ∧
      |d.Λ s| ≤ 0.00032 ∧ |d.ηadd s| ≤ 0.002 := by
    intro s _
    refine ⟨(abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_,
      (abs_add_le _ _).trans ?_, hΛ s, hη s⟩
    · rw [abs_one]; linarith only [(heps s).1]
    · rw [abs_one]; linarith only [(heps s).2.1]
    · rw [abs_one]; linarith only [(heps s).2.2]
  have hdenC : ∀ (x : St) (t : ℝ), m ≤ x.C →
      m ≤ otDen ψ₀ (ReducedSystem.flatBeta ψ₀ σv D (t - sv) x.C - 1) x.C :=
    fun x t hx ↦ (hx.trans (le_abs_self _)).trans (hden _ _)
  exact ReducedSystem.flatOverTilt_endState_continuous_uniq_aux (M := max Mf Mg) hψ hψpi
      hσ hD le_rfl hc.2 hm hE
    hfc hgc hfd hgd
    (fun t ht ↦ ⟨(hMf t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _), hdenC _ _ (hfC t ht)⟩)
    (fun t ht ↦ ⟨(hMg t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _), hdenC _ _ (hgC t ht)⟩)
    (hf0.trans hg0.symm)

/-- Facts along a dressed prefix up to slow time `S`: the flat control keeps the angle in `[0, 1/2]`
before the crossing, the over-tilt control does after it with `flatBeta ≥ 1`, and at the crossing
`C = ψ₀ / tan ψ₀ ≥ 0.9999`, `Φ ≥ 1.39`, `σ_v ∈ [1.3965, 1.4112]` and `s_v ∈ [1.8990, 1.9087]`. After
the crossing the run is the flat over-tilt trajectory, with `C` and `Φ` above their crossing
values. -/
theorem dressedPrefix_facts_at (hW : LandingWindowsW) (ψ₀ X Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ X Θ₀ w)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hRB : d.InRealizedBigBox)
    (z : ℝ → St) (S sv σv D : ℝ) (hS : 0 ≤ S) (hsv0 : 0 < sv) (hD : 0 < D) (hD2 : D ≤ rbD2)
    (hz0 : z 0 = rsInit ψ₀ X Θ₀ (w * Θ₀))
    (hsolpre : ReducedSystem.SolvesDressedRs ψ₀ d flatControl z 0 (min S sv))
    (hbefore : ∀ s ∈ Ico 0 (min S sv), BoussinesqBlowup.overTilt ψ₀ (flatControl s) (z s).C < 1)
    (hpost : sv ≤ S →
      BoussinesqBlowup.overTilt ψ₀ (flatControl sv) (z sv).C = 1 ∧ 1 ≤ sv ∧
      σv = ReducedSystem.dressedCoastSigma ψ₀ d sv (z sv) ∧
      (∃ R : ReducedSystem.DressedPreCrossingRun ψ₀ X Θ₀ w flatControl d, R.x = z ∧ R.sv = sv) ∧
      ReducedSystem.SolvesDressedRs ψ₀ d (fun s ↦
        ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (z s).C) z sv
        (min S (sv + D)))
    (hland : sv ≤ S → S ≤ sv + D)
    (hCpost : ∀ s ∈ Icc sv S, ψ₀ / Real.tan ψ₀ ≤ (z s).C) :
    (∀ s ∈ Icc 0 S, 0 < (z s).Θ) ∧
    (∀ s ∈ Icc 0 (min S sv), Θ₀ ≤ (z s).Θ ∧ 0 ≤ (z s).V) ∧
    (∀ s ∈ Icc 0 (min S sv), 0 ≤ ψ₀ * flatControl s ∧ ψ₀ * flatControl s ≤ 1 / 2) ∧
    (sv ≤ S → ∀ s ∈ Ioc sv S,
      0 ≤ ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (z s).C ∧
      ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (z s).C ≤ 1 / 2 ∧
      BoussinesqBlowup.overTilt ψ₀ (ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (z s).C)
        (z s).C =
        ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C ∧
      1 ≤ ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C) ∧
    (sv ≤ S → (z sv).C = ψ₀ / Real.tan ψ₀ ∧ 0.9999 ≤ ψ₀ / Real.tan ψ₀ ∧ 1.39 ≤ (z sv).Φ ∧
      σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧ sv ∈ Icc (1.8990 : ℝ) 1.9087 ∧
      ∀ s ∈ Icc sv S, ψ₀ / Real.tan ψ₀ ≤ (z s).C ∧ (z sv).Φ ≤ (z s).Φ) ∧
    (sv ≤ S → ∃ y : ℝ → St, ReducedSystem.IsFlatOverTiltTrajectory ψ₀ σv D sv d (z sv) y ∧
      EqOn z y (Icc sv S) ∧
      (∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ ∧ (z sv).C ≤ (y s).C ∧ (z sv).Φ ≤ (y s).Φ)) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < ψ₀ := hB.ψ₀_pos
  have hψ1 : ψ₀ ≤ 1 / 100 := hB.ψ₀_le
  have hw := hB.w_mem
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hRB.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  set Tp := min S sv
  have hTp0 : 0 ≤ Tp := le_min hS hsv0.le
  have hpre := preCross_theta_pos ψ₀ X Θ₀ w Tp hψ hψ1 hΘ₀ hw.1 hTp0 d heps z hz0 hsolpre.1 hsolpre.2
      (fun t ht ↦ hbefore t ⟨ht.1.le, ht.2⟩)
  have hctl : ∀ s ∈ Icc 0 Tp, 0 ≤ ψ₀ * flatControl s ∧ ψ₀ * flatControl s ≤ 1 / 2 := fun s _ ↦ by
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux s
    exact ⟨by change 0 ≤ ψ₀ * flatStep s; exact mul_nonneg hψ.le h0,
        by change ψ₀ * flatStep s ≤ 1 / 2; nlinarith⟩
  have htan : 0 < Real.tan ψ₀ := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  obtain ⟨hC0, hC1⟩ := crossC_bounds ψ₀ hψ hψ1
  have hpostAll : sv ≤ S →
      ((z sv).C = ψ₀ / Real.tan ψ₀ ∧ 1.39 ≤ (z sv).Φ ∧ σv ∈ Icc (1.3965 : ℝ) 1.4112 ∧
        sv ∈ Icc (1.8990 : ℝ) 1.9087) ∧
      (∃ y : ℝ → St, ReducedSystem.IsFlatOverTiltTrajectory ψ₀ σv D sv d (z sv) y ∧
        EqOn z y (Icc sv S) ∧
        (∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ ∧ (z sv).C ≤ (y s).C ∧ (z sv).Φ ≤ (y s).Φ)) := by
    intro hsvS
    obtain ⟨hcross, hsv1, hσv, ⟨R, hRx, hRsv⟩, hsolpost⟩ := hpost hsvS
    have hSD : S ≤ sv + D := hland hsvS
    have hmin : min S (sv + D) = S := min_eq_left hSD
    rw [hmin] at hsolpost
    have hflat1 : flatControl sv = 1 := by
      change flatStep sv = 1; exact ReducedSystem.flatStep_of_one_le sv hsv1
    have hCsv : (z sv).C = ψ₀ / Real.tan ψ₀ := by
      have h := hcross; rw [hflat1] at h; unfold BoussinesqBlowup.overTilt at h; rw [mul_one] at h
      have h2 : (z sv).C * Real.tan ψ₀ = ψ₀ := (div_eq_one_iff_eq hψ.ne').1 h
      rw [eq_div_iff htan.ne']; exact h2
    obtain ⟨⟨hsvR1, hsvR2⟩, ⟨hσR1, hσR2⟩, -, -⟩ :=
      hW.realizedBig.crossing ψ₀ X Θ₀ w ⟨hB, hΘ₀⟩ d hd hRB R
    rw [hRx, hRsv] at hσR1 hσR2
    rw [hRsv] at hsvR1 hsvR2
    have hσvpos : 0 < σv := by rw [hσv]; linarith
    have hΦsv : 1.39 ≤ (z sv).Φ := crossing_Phi_ge hψ hψ1 hΛ hη hCsv hσR1
    obtain ⟨Y, _, hyex⟩ := ReducedSystem.flatOverTilt_endState_continuous ψ₀ σv sv d hd (z sv)
        hψ (by linarith)
        (by rw [hCsv]; linarith) hσvpos
    obtain ⟨y, hy, -⟩ := hyex D hD
    have hc' : S ∈ Icc sv (sv + D) := ⟨hsvS, hSD⟩
    have hfd : ∀ t ∈ Ioo sv S,
        HasDerivAt z (ReducedSystem.flatOverTiltField ψ₀ σv D sv d t (z t)) t := by
      intro t ht
      have h := hsolpost.2 t ht
      rw [ReducedSystem.flat_bridge ψ₀ σv D sv t d (z t) hψ
          (by linarith [hCpost t (Ioo_subset_Icc_self ht)])] at h
      exact h
    have hmono := ReducedSystem.flatOverTilt_C_Phi_monotone ψ₀ σv D sv hψ (by linarith) hσvpos.le d
        heps hΛ hη (z sv)
      (by rw [hCsv]; linarith) (by rw [hCsv]; exact hC1.le) (by linarith) y hy
    have heq := flatOverTilt_unique_upTo ψ₀ σv D sv S d hd hψ hψ1 hσvpos.le hD hc' heps hΛ hη (z sv)
        z y rfl hy.1 hsolpost.1
      (hy.2.1.mono (Icc_subset_Icc_right hc'.2)) hfd (fun t ht ↦
        hy.2.2 t ⟨ht.1, lt_of_lt_of_le ht.2 hc'.2⟩) 0.9999 (by norm_num)
      (fun t ht ↦ hC0.trans (hCpost t (Ioo_subset_Icc_self ht)))
      (fun t ht ↦ by
        have hm := hmono t ⟨ht.1.le, (ht.2.trans_le hc'.2).le⟩
        rw [hCsv] at hm
        exact hC0.trans hm.1)
    have hy' : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
        (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) D R.sv d
        (R.x R.sv) y := by
      grind
    have hΘy : ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ := by
      have :=
        (realized_firstRoot_exists_transfer_aux hW.dressedBig ⟨hB, hΘ₀⟩ hd hRB R ⟨hD, hD2⟩ hy').1
      rw [hRsv] at this; exact this
    refine ⟨⟨hCsv, hΦsv, ⟨by rw [hσv]; exact hσR1, by rw [hσv]; exact hσR2⟩, ⟨hsvR1, hsvR2⟩⟩, y, hy,
        heq, fun s hs ↦ ⟨hΘy s hs, (hmono s hs).1, (hmono s hs).2⟩⟩
  refine ⟨?_, hpre, hctl, ?_, ?_, fun h ↦ (hpostAll h).2⟩
  · intro s hs
    rcases le_or_gt s sv with hle | hgt
    · exact hΘ₀.trans_le (hpre s ⟨hs.1, le_min hs.2 hle⟩).1
    · have hsvS : sv ≤ S := hgt.le.trans hs.2
      obtain ⟨-, y, _, heq, hyf⟩ := hpostAll hsvS
      rw [heq ⟨hgt.le, hs.2⟩]
      exact (hyf s ⟨hgt.le, hs.2.trans (hland hsvS)⟩).1
  · intro hsvS s hs
    obtain ⟨⟨hCsv, -, ⟨hσ1, -⟩, -⟩, y, _, _, _⟩ := hpostAll hsvS
    have hCs : 0 < (z s).C := by linarith [hCpost s ⟨hs.1.le, hs.2⟩]
    have hσvpos : 0 ≤ σv := by linarith
    have hCge : (z sv).C ≤ (z s).C := by rw [hCsv]; exact hCpost s ⟨hs.1.le, hs.2⟩
    have hcoast : 1 ≤ (z s).C * Real.tan ψ₀ / ψ₀ := by
      rw [le_div_iff₀ hψ]
      have : (z sv).C * Real.tan ψ₀ = ψ₀ := by rw [hCsv]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hCge htan.le]
    have hβ : 1 ≤ ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C := by
      obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
          ((s - sv) / ReducedSystem.u0)
      obtain ⟨_, h1'⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
          ((s - sv - D + ReducedSystem.u0) / ReducedSystem.u0)
      have hhump : 0 ≤ ReducedSystem.flatHump σv D (s - sv) := by
        unfold ReducedSystem.flatHump
        exact mul_nonneg (bProfile_nonneg hσvpos (by linarith [hs.1])) (by linarith)
      unfold ReducedSystem.flatBeta
      nlinarith [mul_nonneg (sub_nonneg.2 hcoast) (sub_nonneg.2 h1), mul_nonneg hhump h0]
    have hid : BoussinesqBlowup.overTilt ψ₀
        (ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (z s).C)
        (z s).C = ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C := by
      unfold BoussinesqBlowup.overTilt ReducedSystem.flatOverTiltControl
      rw [mul_div_cancel₀ _ hψ.ne', Real.tan_arctan]
      field_simp
    have hx0 : 0 ≤ ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C / (z s).C := by positivity
    have hψP : ψ₀ * ReducedSystem.flatOverTiltControl ψ₀ σv D (s - sv) (z s).C =
        Real.arctan (ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C / (z s).C) := by
      unfold ReducedSystem.flatOverTiltControl; field_simp
    have hβub : ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C ≤ (z s).C * Real.tan ψ₀ / ψ₀ +
        (1 + 4 * σv * D / 27) := by
      have hsD : s - sv ≤ D := by linarith [hs.2, hland hsvS]
      have h := (stretch_bound_beta_aux hψ hψ1 hσvpos hD (by linarith [hs.1]) hsD hCs.le).2.1
      have ha : 0 ≤ (z s).C * (Real.tan ψ₀ / ψ₀) := mul_nonneg hCs.le (div_pos htan hψ).le
      have hb : 0 ≤ 1 + 4 * σv * D / 27 := by positivity
      calc ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C ≤
            max ((z s).C * (Real.tan ψ₀ / ψ₀)) (1 + 4 * σv * D / 27) := h
        _ ≤ (z s).C * (Real.tan ψ₀ / ψ₀) + (1 + 4 * σv * D / 27) :=
          max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
        _ = _ := by ring
    have hτ : Real.tan ψ₀ / ψ₀ ≤ 1 / 0.9999 := by
      rw [div_le_div_iff₀ hψ (by norm_num), one_mul]
      have := hC0
      rw [le_div_iff₀ htan] at this
      linarith
    obtain ⟨⟨-, -, ⟨-, hσ2⟩, -⟩, -⟩ := hpostAll hsvS
    have hrbD2 : D ≤ 1.6 := hD2.trans (by unfold rbD2; norm_num)
    have hx : ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C / (z s).C ≤ 1 / 2 := by
      rw [div_le_iff₀ hCs]
      have h1 : ψ₀ * ReducedSystem.flatBeta ψ₀ σv D (s - sv) (z s).C ≤
          ψ₀ * ((z s).C * Real.tan ψ₀ / ψ₀ + (1 + 4 * σv * D / 27)) :=
        mul_le_mul_of_nonneg_left hβub hψ.le
      have h2 : ψ₀ * ((z s).C * Real.tan ψ₀ / ψ₀) = (z s).C * ψ₀ * (Real.tan ψ₀ / ψ₀) := by
        field_simp
      have h3 : (z s).C * ψ₀ * (Real.tan ψ₀ / ψ₀) ≤ (z s).C * ψ₀ * (1 / 0.9999) :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      have h4 : ψ₀ * (1 + 4 * σv * D / 27) ≤ (1 / 100) * (1 + 4 * 1.4112 * 1.6 / 27) := by cega
      nlinarith
    have harctan_le : ∀ x : ℝ, 0 ≤ x → Real.arctan x ≤ x := fun x hx ↦ by
      rcases eq_or_lt_of_le (Real.arctan_nonneg.2 hx) with h | h
      · rw [← h]; exact hx
      · have := Real.lt_tan h (Real.arctan_lt_pi_div_two x)
        rw [Real.tan_arctan] at this; exact this.le
    refine ⟨by rw [hψP]; exact Real.arctan_nonneg.2 hx0, ?_, hid, hβ⟩
    rw [hψP]; exact (harctan_le _ hx0).trans hx
  · intro hsvS
    obtain ⟨⟨hCsv, hΦsv, hσI, hsvI⟩, y, _, heq, hyf⟩ := hpostAll hsvS
    refine ⟨hCsv, hC0, hΦsv, hσI, hsvI, fun s hs ↦ ⟨hCpost s hs, ?_⟩⟩
    rcases eq_or_lt_of_le hs.1 with h | _
    · rw [h]
    · rw [heq ⟨hs.1, hs.2⟩]; exact (hyf s ⟨hs.1, hs.2.trans (hland hsvS)⟩).2.2

/-- Along a dressed prefix in the realized big box the ratio `V/Θ` stays in
`[min(ψ₀ w, 0.63 ψ₀), 0.3015]`. -/
theorem ratio_band_prefix (hW : LandingWindowsW) (ψ₀ X Θ₀ w : ℝ) (hbox : IsBoxPoint ψ₀ X Θ₀ w)
    (d : ReducedSystem.Dressing) (hd : d.IsC1) (hRB : d.InRealizedBigBox)
    (z : ℝ → St) (T : ℝ) (hz0 : z 0 = rsInit ψ₀ X Θ₀ (w * Θ₀))
    (hsol : ReducedSystem.SolvesDressedRs ψ₀ d flatControl z 0 T)
    (hbefore : ∀ s ∈ Ico 0 T, BoussinesqBlowup.overTilt ψ₀ (flatControl s) (z s).C < 1) :
    ∀ s ∈ Icc 0 T, (z s).V / (z s).Θ ≤ 0.3015 ∧ min (ψ₀ * w) (0.63 * ψ₀) ≤ (z s).V / (z s).Θ := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ : 0 < ψ₀ := hB.ψ₀_pos
  have hψ1 : ψ₀ ≤ 1 / 100 := hB.ψ₀_le
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
    fun s ↦ ⟨hRB.eps1 s, hRB.eps2 s, hRB.eps3 s⟩
  have hΛ : ∀ s, |d.Λ s| ≤ 0.00032 := hRB.lam
  have hη : ∀ s, |d.ηadd s| ≤ 0.002 := fun s ↦ (hRB.eta s).trans (by norm_num)
  obtain ⟨Rf, _, hRfC, _, _, _, hRfσ⟩ :=
    ReducedSystem.flat_preCrossingRun_exists_dressed ψ₀ X Θ₀ w hB hΘ₀ d hd heps hΛ hη
  have heq : EqOn z Rf.x (Icc 0 (min T Rf.sv)) := by
    set T2 := min T Rf.sv
    have h1 : T2 ≤ T := min_le_left _ _
    have h2 : T2 ≤ Rf.sv := min_le_right _ _
    have hc : ContinuousOn z (Icc 0 T2) := hsol.1.mono (Icc_subset_Icc le_rfl h1)
    have hc₀ : ContinuousOn Rf.x (Icc 0 T2) := Rf.solves.1.mono (Icc_subset_Icc le_rfl h2)
    obtain ⟨r₁, hr₁⟩ := (isCompact_Icc.image_of_continuousOn hc).isBounded.subset_closedBall 0
    obtain ⟨r₂, hr₂⟩ := (isCompact_Icc.image_of_continuousOn hc₀).isBounded.subset_closedBall 0
    set M := max (max r₁ r₂) 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hs₁ : ∀ t ∈ Ioo 0 T2, z t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
      have := hr₁ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hs₂ : ∀ t ∈ Ioo 0 T2, Rf.x t ∈ {x : St | ‖x‖ ≤ M} := fun t ht ↦ by
      have := hr₂ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans ((le_max_right _ _).trans (le_max_left _ _))
    exact BoussinesqBlowup.Kit.ode_unique_of_eq_left (v := fun t x ↦
        ReducedSystem.dressedRsField ψ₀ d t (flatControl t) x)
      (s := fun _ ↦ {x : St | ‖x‖ ≤ M})
      (fun t _ ↦ ReducedSystem.flat_preCrossingRun_exists_lip_aux hψ hM0
        (heps t).2.1 (heps t).2.2 (hΛ t))
      hc hc₀ (fun t ht ↦ hsol.2 t ⟨ht.1, ht.2.trans_le h1⟩)
      (fun t ht ↦ Rf.solves.2 t ⟨ht.1, ht.2.trans_le h2⟩) hs₁ hs₂ (by rw [hz0, Rf.init])
  have hTRf : T ≤ Rf.sv := by
    by_contra hlt; push Not at hlt
    have hmem : Rf.sv ∈ Icc 0 (min T Rf.sv) := ⟨Rf.sv_pos.le, by rw [min_eq_right hlt.le]⟩
    have hb := hbefore Rf.sv ⟨Rf.sv_pos.le, hlt⟩
    rw [heq hmem] at hb
    exact absurd Rf.crossing (ne_of_lt hb)
  have hminT : min T Rf.sv = T := min_eq_left hTRf
  obtain ⟨-, -, -, hr⟩ := hW.realizedBig.crossing ψ₀ X Θ₀ w ⟨hB, hΘ₀⟩ d hd hRB Rf
  obtain ⟨Y, -, hyex⟩ :=
    ReducedSystem.flatOverTilt_endState_continuous ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d Rf.sv (Rf.x Rf.sv)) Rf.sv d
        hd (Rf.x Rf.sv)
    hψ (by linarith) (by rw [hRfC]; exact div_pos hψ (by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)))
          hRfσ
  obtain ⟨y, hy, -⟩ := hyex 1 one_pos
  have hD1 : (1 : ℝ) ∈ Ioc 0 rbD2 := ⟨one_pos, by unfold rbD2; norm_num⟩
  obtain ⟨Cfun, R', hx', hsv', hm1, hm2, -, -⟩ :=
    realized_firstRoot_exists_fold_aux ⟨hB, hΘ₀⟩ hd heps hΛ hRB.eta
    (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (0.00032 : ℝ) * 6 + 1e-10 ≤ 0.002) Rf hD1 hy
  have hfloor := flat_dressed_slope_floor ψ₀ X Θ₀ w ⟨hB, hΘ₀⟩ (d.fold Cfun) hm1 0.0015 0.002 hm2
      le_rfl le_rfl R'
  rw [hx', hsv'] at hfloor
  have hr0 : (Rf.x 0).V / (Rf.x 0).Θ = ψ₀ * w := by
    rw [Rf.init]; simp [rsInit, St.V, St.Θ]; field_simp
  rw [hr0] at hfloor
  intro s hs
  have hsf : s ∈ Icc 0 Rf.sv := ⟨hs.1, hs.2.trans hTRf⟩
  rw [heq ⟨hs.1, by rw [hminT]; exact hs.2⟩]
  exact ⟨hr s hsf, hfloor s hsf⟩

/-- Cooperative propagator bound before the crossing:
`‖R̃(t, s)‖ growth(s) ≤ √2 (C_W / c_W) growth(t)` for `t₀ ≤ s ≤ t ≤ tv`, from a two-sided comparison
of the propagator with the growth. -/
private theorem growing_H1R_along_s_pot_2_aux_coop {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (tv t0 cW CW : ℝ) (htv : tv ≤ B.τ) (ht0 : B.tIn ≤ t0)
    (hσ : 0 ≤ B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ))
    (ha : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.ac t) (hb : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.bc t)
    (hac : ContinuousOn R.ac (Icc B.tIn tv)) (hbc : ContinuousOn R.bc (Icc B.tIn tv))
    (hcW : 0 < cW) (hcW1 : cW ≤ 1) (hCW : 1 ≤ CW)
    (hg : ∀ t ∈ Icc t0 tv, 0 < R.growth t)
    (hfloor : ∀ t ∈ Icc t0 tv, cW * R.growth t ≤ R.whatDc t)
    (hcap : ∀ t ∈ Icc t0 tv, R.whatDc t ≤ CW * R.growth t) :
    ∀ s t : ℝ, t0 ≤ s → s ≤ t → t ≤ tv → ‖R.Rtil t s‖ * R.growth s ≤
      Real.sqrt 2 * (CW / cW) * R.growth t := by
  intro s t hs hst htv'
  have hsIn : B.tIn ≤ s := ht0.trans hs
  have hnn := Layer.rtil_apply_nonneg R tv htv hσ hμ ha hb hac hbc
  have hW0 : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.whatDc t := fun t ht ↦ by
    rw [← (Layer.Rtil_design R t).2]; exact hnn B.tIn t le_rfl ht.1 ht.2 1 0
  have hgs0 : 0 < R.growth s := hg s ⟨hs, hst.trans htv'⟩
  have hgt0 : 0 < R.growth t := hg t ⟨hs.trans hst, htv'⟩
  have hws : cW * R.growth s ≤ R.whatDc s := hfloor s ⟨hs, hst.trans htv'⟩
  have hmn0 : 0 < cW * R.growth s := mul_pos hcW hgs0
  have hws0 : 0 < R.whatDc s := lt_of_lt_of_le hmn0 hws
  have hmn : cW * R.growth s ≤ min (R.growth s) (R.whatDc s) := le_min (by nlinarith) hws
  have hwt : R.whatDc t ≤ CW * R.growth t := hcap t ⟨hs.trans hst, htv'⟩
  have hgt' : R.growth t ≤ CW * R.growth t := by nlinarith
  have hcb := Layer.abs_rtil_apply_le R tv htv hσ hμ ha hb hac hbc s t hsIn hst htv' hgs0 hws0
  set C := Real.sqrt 2 * CW / (cW * R.growth s) * R.growth t with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hop : ‖R.Rtil t s‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC0
    intro Y
    obtain ⟨c0, c1⟩ := hcb Y
    have hsNY : Layer.supNorm2 Y ≤ ‖Y‖ := (Layer.supNorm2_le_norm_le_sqrt_two_mul Y).1
    have hq : Layer.supNorm2 Y / min (R.growth s) (R.whatDc s) ≤ ‖Y‖ / (cW * R.growth s) :=
      div_le_div₀ (norm_nonneg _) hsNY hmn0 hmn
    have hq0 : 0 ≤ ‖Y‖ / (cW * R.growth s) := by positivity
    have b0 : |R.Rtil t s Y 0| ≤ ‖Y‖ / (cW * R.growth s) * (CW * R.growth t) :=
      c0.trans (mul_le_mul hq hgt' hgt0.le hq0)
    have b1 : |R.Rtil t s Y 1| ≤ ‖Y‖ / (cW * R.growth s) * (CW * R.growth t) :=
      c1.trans (mul_le_mul hq hwt (hW0 t ⟨hsIn.trans hst, htv'⟩) hq0)
    have hsup : Layer.supNorm2 (R.Rtil t s Y) ≤ ‖Y‖ / (cW * R.growth s) * (CW * R.growth t) :=
      max_le b0 b1
    calc ‖R.Rtil t s Y‖ ≤ Real.sqrt 2 *
          Layer.supNorm2 (R.Rtil t s Y) := (Layer.supNorm2_le_norm_le_sqrt_two_mul _).2
      _ ≤ Real.sqrt 2 * (‖Y‖ / (cW * R.growth s) * (CW * R.growth t)) := by gcongr
      _ = C * ‖Y‖ := by rw [hC]; ring
  calc ‖R.Rtil t s‖ * R.growth s ≤ C * R.growth s := mul_le_mul_of_nonneg_right hop hgs0.le
    _ = Real.sqrt 2 * (CW / cW) * R.growth t := by rw [hC]; field_simp

/-- Propagator bound on the over-tilt segment: `‖R̃(u, v)‖ ≤ exp(max(A_a/ψ₀², A_b) L) / ψ₀` for
`tv ≤ v ≤ u ≤ T`. -/
private theorem growing_H1R_along_s_asm_5_aux_overtiltSegK {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ M B)
    (ψ0 tv T : ℝ) (htv : B.tIn ≤ tv) (hT : T ≤ B.τ) (hψ0 : 0 < ψ0) (hψ1 : ψ0 ≤ 0.01)
    (hσ : 0 < B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ))
    (Aa Ab L : ℝ) (hAb : 0 ≤ Ab)
    (hsize : ∀ τ ∈ Icc tv T, R.ac τ ≤ Aa ∧ |R.bc τ| ≤ Ab) (ha0 : ∀ τ ∈ Icc tv T, 0 ≤ R.ac τ)
    (hdur : B.sigma κ * ψ0 * (T - tv) ≤ L) :
    ∀ v u : ℝ, tv ≤ v → v ≤ u → u ≤ T →
    ‖R.Rtil u v‖ ≤ Real.exp (max (Aa / ψ0 ^ 2) Ab * L) / ψ0 := by
  intro v u hv hvu huT
  have hvI : v ∈ Icc B.tIn B.τ := ⟨htv.trans hv, hvu.trans (huT.trans hT)⟩
  have hsub : Icc v u ⊆ Icc B.tIn B.τ := Icc_subset_Icc (htv.trans hv) (huT.trans hT)
  have hsubT : Icc v u ⊆ Icc tv T := Icc_subset_Icc hv huT
  set Kc : ℝ := max (Aa / ψ0 ^ 2) Ab
  have hKc0 : 0 ≤ Kc := le_trans hAb (le_max_right _ _)
  have hC0 : 0 ≤ Real.exp (Kc * L) / ψ0 := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro y
  set Y : ℝ → R2 := fun τ ↦ R.Rtil τ v y with hY
  have hYd : ∀ τ ∈ Icc v u, HasDerivWithinAt Y
      ((B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)) (Y τ)) (Icc v u) τ := by
    intro τ hτ
    have h := (Layer.Rtil_prop R hμ).eqn v hvI τ (hsub hτ)
    exact ((ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ h).mono hsub
  have hY0d : ∀ τ ∈ Icc v u, HasDerivWithinAt (fun τ ↦ Y τ 0) (B.sigma κ * (R.ac τ * Y τ 1))
      (Icc v u) τ := by
    intro τ hτ
    have h := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ (hYd τ hτ)
    have e1 : (EuclideanSpace.proj (0 : Fin 2))
        ((B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)) (Y τ)) =
        B.sigma κ * (R.ac τ * Y τ 1) := by
      rw [smul_apply, EuclideanSpace.coe_proj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [(Layer.ampGen_opNorm_apply_aux (R.ac τ) (R.bc τ) (Y τ)).1]
    rw [e1] at h; exact h
  have hY1d : ∀ τ ∈ Icc v u, HasDerivWithinAt (fun τ ↦ Y τ 1) (B.sigma κ * (R.bc τ * Y τ 0))
      (Icc v u) τ := by
    intro τ hτ
    have h := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ (hYd τ hτ)
    have e1 : (EuclideanSpace.proj (1 : Fin 2))
        ((B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)) (Y τ)) =
        B.sigma κ * (R.bc τ * Y τ 0) := by
      rw [smul_apply, EuclideanSpace.coe_proj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [(Layer.ampGen_opNorm_apply_aux (R.ac τ) (R.bc τ) (Y τ)).2]
    rw [e1] at h; exact h
  set Z : ℝ → R2 := fun τ ↦ (Y τ 0) • e 0 + (ψ0 * Y τ 1) • e 1 with hZ
  have hZc : ∀ τ, Z τ 0 = Y τ 0 ∧ Z τ 1 = ψ0 * Y τ 1 := fun τ ↦ by
    simp [hZ, e]
  set A' : ℝ → (R2 →L[ℝ] R2) :=
    fun τ ↦ B.sigma κ • Layer.ampGen (R.ac τ / ψ0) (ψ0 * R.bc τ) with hA'
  have hZd : ∀ τ ∈ Icc v u, HasDerivWithinAt Z (A' τ (Z τ)) (Icc v u) τ := by
    intro τ hτ
    have h := ((hY0d τ hτ).smul_const (e 0)).add (((hY1d τ hτ).const_mul ψ0).smul_const (e 1))
    have e1 : (B.sigma κ * (R.ac τ * Y τ 1)) • e 0 + (ψ0 * (B.sigma κ * (R.bc τ * Y τ 0))) • e 1 =
        A' τ (Z τ) := by
      obtain ⟨z0, z1⟩ := hZc τ
      have r0 : A' τ (Z τ) 0 = B.sigma κ * (R.ac τ / ψ0 * (ψ0 * Y τ 1)) := by
        simp only [hA', smul_apply, PiLp.smul_apply, smul_eq_mul,
          (Layer.ampGen_opNorm_apply_aux _ _ (Z τ)).1, z1]
      have r1 : A' τ (Z τ) 1 = B.sigma κ * (ψ0 * R.bc τ * Y τ 0) := by
        simp only [hA', smul_apply, PiLp.smul_apply, smul_eq_mul,
          (Layer.ampGen_opNorm_apply_aux _ _ (Z τ)).2, z0]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, r0]
        have hc : R.ac τ / ψ0 * (ψ0 * Y τ 1) = R.ac τ * Y τ 1 := by field_simp
        simp [e, hc]
      · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, r1]
        simp [e]; ring
    rw [e1] at h; exact h
  have hAm : ∀ τ ∈ Icc v u, ‖A' τ‖ ≤ (fun _ ↦ B.sigma κ * ψ0 * Kc) τ := by
    intro τ hτ
    obtain ⟨ha, hb⟩ := hsize τ (hsubT hτ)
    have ha0 := ha0 τ (hsubT hτ)
    change ‖B.sigma κ • Layer.ampGen (R.ac τ / ψ0) (ψ0 * R.bc τ)‖ ≤ B.sigma κ * ψ0 * Kc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, Layer.ampGen_opNorm, mul_assoc]
    gcongr
    apply max_le
    · rw [abs_of_nonneg (by positivity), div_le_iff₀ hψ0]
      have h1 : Aa / ψ0 ^ 2 ≤ Kc := le_max_left _ _
      have h2 : R.ac τ ≤ Kc * ψ0 ^ 2 :=
        ha.trans (by rw [div_le_iff₀ (by positivity)] at h1; exact h1)
      nlinarith
    · rw [abs_mul, abs_of_pos hψ0]
      have h1 : Ab ≤ Kc := le_max_right _ _
      nlinarith
  have hg := Layer.linProp_gronwall A' v u Z hZd (fun _ ↦ B.sigma κ * ψ0 * Kc)
      continuousOn_const hAm
    v ⟨le_rfl, hvu⟩ u ⟨hvu, le_rfl⟩ hvu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hg
  have hexp : (u - v) * (B.sigma κ * ψ0 * Kc) ≤ Kc * L := by
    have h1 : B.sigma κ * ψ0 * (u - v) ≤ L := by
      have := hdur
      have h2 : B.sigma κ * ψ0 * (u - v) ≤ B.sigma κ * ψ0 * (T - tv) := by cas
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hKc0]
  have hYv : Y v = y := by simp only [hY]; rw [(Layer.Rtil_prop R hμ).init v hvI]; rfl
  have hZv : ‖Z v‖ ≤ ‖y‖ := by
    rw [Layer.ampGen_opNorm_norm2_aux (Z v), Layer.ampGen_opNorm_norm2_aux y,
        (hZc v).1, (hZc v).2, hYv]
    apply Real.sqrt_le_sqrt
    have : ψ0 ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (y 1), mul_le_mul_of_nonneg_right this (sq_nonneg (y 1))]
  have hYu : ‖Y u‖ ≤ ‖Z u‖ / ψ0 := by
    rw [le_div_iff₀ hψ0, Layer.ampGen_opNorm_norm2_aux (Z u), Layer.ampGen_opNorm_norm2_aux (Y u),
        (hZc u).1, (hZc u).2]
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have : ψ0 ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Y u 0), mul_le_mul_of_nonneg_right this (sq_nonneg (Y u 0))]
  calc ‖R.Rtil u v y‖ = ‖Y u‖ := rfl
    _ ≤ ‖Z u‖ / ψ0 := hYu
    _ ≤ Real.exp ((u - v) * (B.sigma κ * ψ0 * Kc)) * ‖Z v‖ / ψ0 := by gcongr
    _ ≤ Real.exp (Kc * L) * ‖y‖ / ψ0 := by gcongr
    _ = Real.exp (Kc * L) / ψ0 * ‖y‖ := by ring

/-- Bounds on the dressed coefficients during the over-tilt: `0 ≤ a ≤ 1.3 ψ₀²`,
`-1.0015 b_h ≤ b ≤ 0` between the crossing and `S*`, and the real-time length of that segment is
`(S* - sv)/(σ ψ₀)`. -/
theorem growing_H1R_along_s_asm_5_aux_h2fieldsK (ψ₀ σ tIn sv Sstar Cv bh : ℝ)
    (d : ReducedSystem.Dressing)
    (pf : ℝ → ℝ) (z : ℝ → St)
    (hψ₀ : 0 < ψ₀) (hσ : 0 < σ) (hsv0 : 0 ≤ sv) (hCv : Real.cos 0.01 ≤ Cv)
    (hC : ∀ s ∈ Icc sv Sstar, Cv ≤ (z s).C)
    (hp : ∀ s ∈ Icc sv Sstar, 0 ≤ ψ₀ * pf s ∧ ψ₀ * pf s ≤ 1 / 2)
    (hβ : ∀ s ∈ Icc sv Sstar, overTilt ψ₀ (pf s) (z s).C - 1 ∈ Icc 0 bh) (hbh : 0 ≤ bh)
    (hε₂ : ∀ s ∈ Icc sv Sstar, |d.ε₂ s| ≤ 1.5e-3) (hε₃ : ∀ s ∈ Icc sv Sstar, |d.ε₃ s| ≤ 1.5e-3) :
    (∀ t ∈ Icc (ReducedSystem.timeOf ψ₀ σ tIn sv) (ReducedSystem.timeOf ψ₀ σ tIn Sstar),
        ReducedSystem.aOf ψ₀ σ tIn d z t ≤ 1.3 * ψ₀ ^ 2 ∧
        |ReducedSystem.bOf ψ₀ σ tIn d pf z t| ≤ 1.0015 * bh) ∧
    (∀ t ∈ Icc (ReducedSystem.timeOf ψ₀ σ tIn sv) (ReducedSystem.timeOf ψ₀ σ tIn Sstar), 0 ≤
      ReducedSystem.aOf ψ₀ σ tIn d z t) ∧
    (∀ t ∈ Icc (ReducedSystem.timeOf ψ₀ σ tIn sv) (ReducedSystem.timeOf ψ₀ σ tIn Sstar),
      ReducedSystem.bOf ψ₀ σ tIn d pf z t ≤ 0) ∧
    σ * ψ₀ * (ReducedSystem.timeOf ψ₀ σ tIn Sstar - ReducedSystem.timeOf ψ₀ σ tIn sv) = Sstar - sv ∧
    tIn ≤ ReducedSystem.timeOf ψ₀ σ tIn sv := by
  have hps : 0 < ψ₀ * σ := mul_pos hψ₀ hσ
  obtain ⟨_, hle, hge, _, _, -⟩ := ReducedSystem.hab_h1_signs_time_aux ψ₀ σ tIn hps
  have hpi := Real.pi_gt_three
  have hcos01 : (0.99995 : ℝ) ≤ Real.cos 0.01 := by cega
  have hCv0 : 0.99995 ≤ Cv := le_trans hcos01 hCv
  have key : ∀ s ∈ Icc sv Sstar,
      (1 + d.ε₃ s) * _root_.BoussinesqBlowup.torque ψ₀ (pf s) (z s).C ≤ 0 ∧
      (1 + d.ε₂ s) * (ψ₀ ^ 2 / _root_.BoussinesqBlowup.feedDen ψ₀ (z s).C) ≤ 1.3 * ψ₀ ^ 2 ∧
      |(1 + d.ε₃ s) * _root_.BoussinesqBlowup.torque ψ₀ (pf s) (z s).C| ≤ 1.0015 * bh ∧
      0 ≤ (1 + d.ε₂ s) * (ψ₀ ^ 2 / _root_.BoussinesqBlowup.feedDen ψ₀ (z s).C) := by
    intro s hs
    have h2 := hε₂ s hs
    have h3 := hε₃ s hs
    rw [abs_le] at h2 h3
    norm_num at h2 h3
    have hcos : 0 < Real.cos (ψ₀ * pf s) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hp s hs).1], by linarith [(hp s hs).2]⟩
    have hcos1 : Real.cos (ψ₀ * pf s) ≤ 1 := Real.cos_le_one _
    have hb := hβ s hs
    have hCs : 0.99995 ≤ (z s).C := le_trans hCv0 (hC s hs)
    rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψ₀.ne' hcos.ne']
    have hq0 : Real.cos (ψ₀ * pf s) * (1 - overTilt ψ₀ (pf s) (z s).C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcos.le (by linarith [hb.1])
    have hq1 : -bh ≤ Real.cos (ψ₀ * pf s) * (1 - overTilt ψ₀ (pf s) (z s).C) := by
      have : -bh ≤ 1 - overTilt ψ₀ (pf s) (z s).C := by linarith [hb.2]
      nlinarith [hb.2, hcos, hcos1]
    have hfd : 0 < _root_.BoussinesqBlowup.feedDen ψ₀ (z s).C := by
      unfold _root_.BoussinesqBlowup.feedDen; positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hq0
    · unfold _root_.BoussinesqBlowup.feedDen
      have hC2 : (0.99995 : ℝ) ^ 2 ≤ (z s).C ^ 2 := pow_le_pow_left₀ (by norm_num) hCs 2
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ψ₀, mul_le_mul_of_nonneg_left hC2 (sq_nonneg ψ₀)]
    · rw [abs_le]
      constructor <;> nlinarith
    · exact mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) hfd.le)
  have htv : tIn ≤ ReducedSystem.timeOf ψ₀ σ tIn sv := by grind
  refine ⟨?_, ?_, ?_, ?_, htv⟩
  · intro t ht
    have hs : ReducedSystem.slowOf ψ₀ σ tIn t ∈ Icc sv Sstar :=
      ⟨(hge t sv).1 ht.1, (hle t Sstar).1 ht.2⟩
    exact ⟨(key _ hs).2.1, (key _ hs).2.2.1⟩
  · intro t ht
    have hs : ReducedSystem.slowOf ψ₀ σ tIn t ∈ Icc sv Sstar :=
      ⟨(hge t sv).1 ht.1, (hle t Sstar).1 ht.2⟩
    exact (key _ hs).2.2.2
  · intro t ht
    have hs : ReducedSystem.slowOf ψ₀ σ tIn t ∈ Icc sv Sstar :=
      ⟨(hge t sv).1 ht.1, (hle t Sstar).1 ht.2⟩
    exact (key _ hs).1
  · unfold ReducedSystem.timeOf
    field_simp; ring

/-- Gluing two propagator bounds across a junction time: bounds `C₁` before and `C₂` after combine
to `‖Φ(u, s')‖ G(s') ≤ C₁ C₂ G(u)`. -/
private theorem growing_H1R_along_s_pot_2_aux_glue (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (G : ℝ → ℝ)
    (A c Bnd C₁ C₂ : ℝ)
    (hAc : A ≤ c) (hcB : c ≤ Bnd) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂)
    (hG : ∀ t ∈ Icc A Bnd, 0 < G t)
    (hcoc : ∀ s' ∈ Icc A Bnd, ∀ m ∈ Icc A Bnd, ∀ u ∈ Icc A Bnd, s' ≤ m → m ≤ u →
      Φ u s' = (Φ u m).comp (Φ m s'))
    (h₁ : ∀ s' u : ℝ, A ≤ s' → s' ≤ u → u ≤ c → ‖Φ u s'‖ * G s' ≤ C₁ * G u)
    (h₂ : ∀ s' u : ℝ, c ≤ s' → s' ≤ u → u ≤ Bnd → ‖Φ u s'‖ * G s' ≤ C₂ * G u) :
    ∀ s' u : ℝ, A ≤ s' → s' ≤ u → u ≤ Bnd → ‖Φ u s'‖ * G s' ≤ C₁ * C₂ * G u := by
  intro s' u hs hsu hu
  have hGu : 0 < G u := hG u ⟨hs.trans hsu, hu⟩
  have hGs : 0 < G s' := hG s' ⟨hs, hsu.trans hu⟩
  rcases le_total u c with huc | hcu
  · have := h₁ s' u hs hsu huc
    have h0 : 0 ≤ C₁ * G u := mul_nonneg (by linarith) hGu.le
    have h' : C₁ * G u ≤ C₁ * C₂ * G u :=
      calc C₁ * G u = C₁ * G u * 1 := by ring
        _ ≤ C₁ * G u * C₂ := mul_le_mul_of_nonneg_left hC₂ h0
        _ = C₁ * C₂ * G u := by ring
    exact this.trans h'
  rcases le_total c s' with hcs | hsc
  · have := h₂ s' u hcs hsu hu
    have h0 : 0 ≤ C₂ * G u := mul_nonneg (by linarith) hGu.le
    have h' : C₂ * G u ≤ C₁ * C₂ * G u :=
      calc C₂ * G u = C₂ * G u * 1 := by ring
        _ ≤ C₂ * G u * C₁ := mul_le_mul_of_nonneg_left hC₁ h0
        _ = C₁ * C₂ * G u := by ring
    exact this.trans h'
  · have hsplit := hcoc s' ⟨hs, hsu.trans hu⟩ c ⟨hAc, hcB⟩ u ⟨hs.trans hsu, hu⟩ hsc hcu
    have hn : ‖Φ u s'‖ ≤ ‖Φ u c‖ * ‖Φ c s'‖ := by
      rw [hsplit]; exact ContinuousLinearMap.opNorm_comp_le _ _
    have e1 := h₁ s' c hs hsc le_rfl
    have e2 := h₂ c u le_rfl hcu hu
    calc ‖Φ u s'‖ * G s' ≤ ‖Φ u c‖ * (‖Φ c s'‖ * G s') := by nlinarith
      _ ≤ ‖Φ u c‖ * (C₁ * G c) := mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
      _ = C₁ * (‖Φ u c‖ * G c) := by ring
      _ ≤ C₁ * (C₂ * G u) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = C₁ * C₂ * G u := by ring

/-- The recipe propagator is a cocycle: `R̃(u, s') = R̃(u, m) ∘ R̃(m, s')`. -/
theorem growing_H1R_along_s_bh_1_aux_cocycle {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (P : ℝ → ℝ → (R2 →L[ℝ] R2)) (a bb : ℝ)
    (hRP : ∀ s ∈ Icc a bb, ∀ t ∈ Icc a bb, R.Rtil t s = P t s)
    (hP : ∀ s ∈ Icc a bb, ∀ t ∈ Icc a bb, IsUnit (P s a) ∧
      P t s = (P t a).comp (Ring.inverse (P s a))) :
    ∀ s' ∈ Icc a bb, ∀ m ∈ Icc a bb, ∀ u ∈ Icc a bb, s' ≤ m → m ≤ u →
      R.Rtil u s' = (R.Rtil u m).comp (R.Rtil m s') := by
  intro s' hs' m hm u hu _ _
  rw [hRP s' hs' u hu, hRP m hm u hu, hRP s' hs' m hm, (hP s' hs' u hu).2,
      (hP m hm u hu).2, (hP s' hs' m hm).2]
  have hunit := (hP m hm m hm).1
  simp only [← ContinuousLinearMap.mul_def]
  rw [mul_assoc (P u a), ← mul_assoc (Ring.inverse (P m a)),
      Ring.inverse_mul_cancel _ hunit, one_mul]

/-- Propagator bound from the manoeuvre start to the end of the window, gluing the cooperative bound
before `tv` and the over-tilt bound after it, with the dip factor `1 - δ`. -/
theorem growing_H1R_along_s_bh_1_aux_core {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (ψ0 ms tv cW CW Aa Ab L δ : ℝ)
    (hms : B.tIn ≤ ms) (hmstv : ms ≤ tv) (hσ : 0 < B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (hψ0 : 0 < ψ0) (hψ1 : ψ0 ≤ 0.01)
    (hcoc : ∀ s' ∈ Icc ms B.τ, ∀ m ∈ Icc ms B.τ, ∀ u ∈ Icc ms B.τ, s' ≤ m → m ≤ u →
      R.Rtil u s' = (R.Rtil u m).comp (R.Rtil m s'))
    (ha : ∀ t ∈ Icc B.tIn (min tv B.τ), 0 ≤ R.ac t) (hb : ∀ t ∈ Icc B.tIn (min tv B.τ), 0 ≤ R.bc t)
    (hac : ContinuousOn R.ac (Icc B.tIn (min tv B.τ)))
    (hbc : ContinuousOn R.bc (Icc B.tIn (min tv B.τ)))
    (hcW : 0 < cW) (hcW1 : cW ≤ 1) (hCW : 1 ≤ CW)
    (hg : ∀ t ∈ Icc ms B.τ, 0 < R.growth t)
    (hfloor : ∀ t ∈ Icc ms (min tv B.τ), cW * R.growth t ≤ R.whatDc t)
    (hcap : ∀ t ∈ Icc ms (min tv B.τ), R.whatDc t ≤ CW * R.growth t)
    (hAb : 0 ≤ Ab) (hL : 0 ≤ L) (hsize : ∀ t ∈ Icc tv B.τ, R.ac t ≤ Aa ∧ |R.bc t| ≤ Ab)
    (ha' : ∀ t ∈ Icc tv B.τ, 0 ≤ R.ac t)
    (hdur : B.sigma κ * ψ0 * (B.τ - tv) ≤ L) (hδ : 0 ≤ δ ∧ δ < 1 / 2)
    (hdip : ∀ s t : ℝ, tv ≤ s → s ≤ t → t ≤ B.τ → (1 - δ) * R.growth s ≤ R.growth t) :
    ∀ s' u : ℝ, ms ≤ s' → s' ≤ u → u ≤ B.τ →
      ‖R.Rtil u s'‖ * R.growth s' ≤
        (Real.sqrt 2 * (CW / cW)) * (Real.exp (max (Aa / ψ0 ^ 2) Ab * L) / (ψ0 * (1 - δ))) *
          R.growth u := by
  set C₁ := Real.sqrt 2 * (CW / cW) with hC₁
  set K := Real.exp (max (Aa / ψ0 ^ 2) Ab * L) with hK
  set C₂ := K / (ψ0 * (1 - δ)) with hC₂
  have hC₁1 : 1 ≤ C₁ := by
    have h2 : 1 ≤ Real.sqrt 2 := by norm_num
    have h3 : 1 ≤ CW / cW := by rw [le_div_iff₀ hcW]; linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.sqrt 2 * (CW / cW) := mul_le_mul h2 h3 zero_le_one (by positivity)
  have hmax0 : 0 ≤ max (Aa / ψ0 ^ 2) Ab := le_max_of_le_right hAb
  have hK1 : 1 ≤ K := by rw [hK]; exact Real.one_le_exp (mul_nonneg hmax0 hL)
  have hden : 0 < ψ0 * (1 - δ) := mul_pos hψ0 (by linarith [hδ.2])
  have hden1 : ψ0 * (1 - δ) ≤ 1 := by nlinarith [hδ.1]
  have hC₂1 : 1 ≤ C₂ := by rw [hC₂, le_div_iff₀ hden]; nlinarith
  intro s' u hs' hsu hu
  have hGu : 0 < R.growth u := hg u ⟨hs'.trans hsu, hu⟩
  rcases le_or_gt tv B.τ with htv | htv
  · have hmin : min tv B.τ = tv := min_eq_left htv
    rw [hmin] at ha hb hac hbc hfloor hcap
    have h₁ : ∀ s' u : ℝ, ms ≤ s' → s' ≤ u → u ≤ tv → ‖R.Rtil u s'‖ * R.growth s' ≤
        C₁ * R.growth u :=
      growing_H1R_along_s_pot_2_aux_coop R tv ms cW CW htv hms hσ.le hμ ha hb hac hbc hcW hcW1 hCW
        (fun t ht ↦ hg t ⟨ht.1, ht.2.trans htv⟩) hfloor hcap
    have h₂ : ∀ s' u : ℝ, tv ≤ s' → s' ≤ u → u ≤ B.τ → ‖R.Rtil u s'‖ * R.growth s' ≤
        C₂ * R.growth u := by
      intro s' u hs' hsu hu
      have hn := growing_H1R_along_s_asm_5_aux_overtiltSegK R ψ0 tv B.τ (hms.trans hmstv)
          le_rfl hψ0 hψ1 hσ
        hμ Aa Ab L hAb hsize ha' hdur s' u hs' hsu hu
      have hGs : 0 < R.growth s' := hg s' ⟨hmstv.trans hs', hsu.trans hu⟩
      have hGu : 0 < R.growth u := hg u ⟨hmstv.trans (hs'.trans hsu), hu⟩
      have hd := hdip s' u hs' hsu hu
      have hδ1 : (1 - δ) ≠ 0 := (by linarith [hδ.2] : (0 : ℝ) < 1 - δ).ne'
      have hKC : K / ψ0 = C₂ * (1 - δ) := by cas
      calc ‖R.Rtil u s'‖ * R.growth s' ≤
            K / ψ0 * R.growth s' := mul_le_mul_of_nonneg_right hn hGs.le
        _ = C₂ * ((1 - δ) * R.growth s') := by rw [hKC]; ring
        _ ≤ C₂ * R.growth u := mul_le_mul_of_nonneg_left hd (by linarith)
    exact growing_H1R_along_s_pot_2_aux_glue R.Rtil R.growth ms tv B.τ C₁ C₂ hmstv htv
        hC₁1 hC₂1 hg hcoc
      h₁ h₂ s' u hs' hsu hu
  · have hmin : min tv B.τ = B.τ := min_eq_right htv.le
    rw [hmin] at ha hb hac hbc hfloor hcap
    have h₁ := growing_H1R_along_s_pot_2_aux_coop R B.τ ms cW CW le_rfl hms hσ.le hμ ha hb
        hac hbc hcW hcW1
      hCW hg hfloor hcap s' u hs' hsu hu
    have h0 : 0 ≤ C₁ * R.growth u := mul_nonneg (by linarith) hGu.le
    calc ‖R.Rtil u s'‖ * R.growth s' ≤ C₁ * R.growth u := h₁
      _ = C₁ * R.growth u * 1 := by ring
      _ ≤ C₁ * R.growth u * C₂ := mul_le_mul_of_nonneg_left hC₂1 h0
      _ = C₁ * C₂ * R.growth u := by ring

/-- The over-tilt control along a continuous run is continuous in slow time. -/
theorem growing_H1R_along_s_bh_1_aux_pfot_cont (ψ₀ σv D sv a₁ a₂ : ℝ) (z : ℝ → St)
    (hz : ContinuousOn z (Icc a₁ a₂))
    (hC : ∀ σ ∈ Icc a₁ a₂, 0 < (z σ).C) :
    ContinuousOn (fun σ ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D (σ - sv) (z σ).C)
      (Icc a₁ a₂) := by
  have hCc : ContinuousOn (fun σ ↦ z σ 0) (Icc a₁ a₂) := (continuous_apply 0).comp_continuousOn hz
  have hstep : Continuous flatStep := ReducedSystem.flatStep_contDiff.continuous
  have hC' : ∀ σ ∈ Icc a₁ a₂, z σ 0 ≠ 0 := fun σ hσ ↦ (hC σ hσ).ne'
  unfold ReducedSystem.flatOverTiltControl ReducedSystem.flatBeta
      ReducedSystem.flatHump bProfile St.C
  apply ContinuousOn.div_const
  refine Real.continuous_arctan.comp_continuousOn ?_
  refine ContinuousOn.div ?_ hCc hC'
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul ?_ ?_
    · exact (hCc.mul continuousOn_const).div_const _
    · exact continuousOn_const.sub
          ((hstep.comp_continuousOn ((continuousOn_id.sub continuousOn_const).div_const _)))
  · refine ContinuousOn.mul ?_
        (hstep.comp_continuousOn ((continuousOn_id.sub continuousOn_const).div_const _))
    refine continuousOn_const.add ?_
    refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.mul (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)) ?_
      exact (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).div_const _)).pow 2
    · exact continuousOn_const.sub (hstep.comp_continuousOn
        ((((continuousOn_id.sub continuousOn_const).sub continuousOn_const).add
          continuousOn_const).div_const _))

/-- For `0 < ψ ≤ 1/100`, `ψ / tan ψ ≥ cos 0.01`. -/
theorem growing_H1R_along_s_bh_1_aux_cot (ψ : ℝ) (hψ : 0 < ψ) (hψ1 : ψ ≤ 1 / 100) :
    Real.cos 0.01 ≤ ψ / Real.tan ψ := by
  have hsin : 0 < Real.sin ψ := Real.sin_pos_of_pos_of_lt_pi hψ (by linarith [Real.pi_gt_three])
  have hcos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hsl : Real.sin ψ ≤ ψ := Real.sin_le hψ.le
  have h1 : Real.cos 0.01 ≤ Real.cos ψ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hψ.le (by linarith [Real.pi_gt_three]) (by linarith)
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, le_div_iff₀ hsin]
  calc Real.cos 0.01 * Real.sin ψ ≤ Real.cos ψ * ψ := mul_le_mul h1 hsl hsin.le hcos.le
    _ = ψ * Real.cos ψ := mul_comm _ _

/-- Grönwall bound for the recipe propagator: with `|a_c|, |b_c| ≤ A` it grows at most like
`exp(σ A (u - v))`. -/
theorem norm_Rtil_le_exp_of_abs_le {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t0 T A : ℝ) (ht0 : B.tIn ≤ t0) (hT : T ≤ B.τ)
    (hσ : 0 ≤ B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (hA : ∀ τ ∈ Icc t0 T, |R.ac τ| ≤ A ∧ |R.bc τ| ≤ A) :
    ∀ v u : ℝ, t0 ≤ v → v ≤ u → u ≤ T → ‖R.Rtil u v‖ ≤ Real.exp (B.sigma κ * A * (u - v)) := by
  intro v u hv hvu huT
  have hvI : v ∈ Icc B.tIn B.τ := ⟨ht0.trans hv, hvu.trans (huT.trans hT)⟩
  have hsub : Icc v u ⊆ Icc B.tIn B.τ := Icc_subset_Icc (ht0.trans hv) (huT.trans hT)
  have hP := Layer.Rtil_prop R hμ
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro y
  have hYd : ∀ τ ∈ Icc v u, HasDerivWithinAt (fun τ ↦ R.Rtil τ v y)
      ((B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)) (R.Rtil τ v y)) (Icc v u) τ := fun τ hτ ↦
    ((ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ
      (hP.eqn v hvI τ (hsub hτ))).mono hsub
  have hAm : ∀ τ ∈ Icc v u, ‖B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)‖ ≤
      (fun _ ↦ B.sigma κ * A) τ := by
    intro τ hτ
    obtain ⟨ha, hb⟩ := hA τ ⟨hv.trans hτ.1, hτ.2.trans huT⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ, Layer.ampGen_opNorm]
    exact mul_le_mul_of_nonneg_left (max_le ha hb) hσ
  have hg := Layer.linProp_gronwall (fun τ ↦ B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)) v u
      (fun τ ↦ R.Rtil τ v y) hYd
    (fun _ ↦ B.sigma κ * A) continuousOn_const hAm v ⟨le_rfl, hvu⟩ u ⟨hvu, le_rfl⟩ hvu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hg
  have hYv : R.Rtil v v y = y := by rw [hP.init v hvI]; rfl
  rw [hYv] at hg
  calc ‖R.Rtil u v y‖ ≤ Real.exp ((u - v) * (B.sigma κ * A)) * ‖y‖ := hg
    _ = Real.exp (B.sigma κ * A * (u - v)) * ‖y‖ := by rw [mul_comm (u - v)]

/-- With nonnegative `a_c` and drive, the recipe growth increases on the window. -/
theorem growing_H1R_along_s_bh_1_aux_growthMono {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (T : ℝ) (hT : T ≤ B.τ) (hσ : 0 ≤ B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (ha : ∀ τ ∈ Icc B.tIn T, 0 ≤ R.ac τ)
    (hW : ∀ τ ∈ Icc B.tIn T, 0 ≤ R.whatDc τ) :
    MonotoneOn R.growth (Icc B.tIn T) := by
  rcases le_or_gt B.tIn T with hle | hlt
  swap
  · intro x hx; exact absurd (hx.1.trans hx.2) (not_le.2 hlt)
  have hP := Layer.Rtil_prop R hμ
  have htI : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hle.trans hT⟩
  have hsub : Icc B.tIn T ⊆ Icc B.tIn B.τ := Icc_subset_Icc_right hT
  have hd : ∀ τ ∈ Icc B.tIn T, HasDerivWithinAt R.growth (B.sigma κ * (R.ac τ * R.whatDc τ))
      (Icc B.tIn T) τ := by
    intro τ hτ
    have h :=
      ((ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt.comp_hasDerivWithinAt τ
          (hP.eqn B.tIn htI τ (hsub hτ))).mono hsub
    have h0 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ h
    have e1 : ∀ τ', (EuclideanSpace.proj (0 : Fin 2))
        ((ContinuousLinearMap.apply ℝ R2 (e 0)) (R.Rtil τ' B.tIn)) = R.growth τ' :=
      fun τ' ↦ (Layer.Rtil_design R τ').1
    have e2 : (EuclideanSpace.proj (0 : Fin 2)) ((ContinuousLinearMap.apply ℝ R2 (e 0))
        ((B.sigma κ • Layer.ampGen (R.ac τ) (R.bc τ)).comp (R.Rtil τ B.tIn))) =
          B.sigma κ * (R.ac τ * R.whatDc τ) := by
      rw [← (Layer.Rtil_design R τ).2]
      simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply, smul_apply,
        EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
      rw [(Layer.ampGen_opNorm_apply_aux (R.ac τ) (R.bc τ) (R.Rtil τ B.tIn (e 0))).1]
    have h1 : HasDerivWithinAt (fun τ' ↦ R.growth τ') (B.sigma κ * (R.ac τ * R.whatDc τ))
        (Icc B.tIn T) τ := by
      have := h0; rw [e2] at this
      exact this.congr (fun x _ ↦ (e1 x).symm) (e1 τ).symm
    exact h1
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun τ hτ ↦
      (hd τ hτ).continuousWithinAt)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).mono interior_subset)
    (fun τ hτ ↦ mul_nonneg hσ (mul_nonneg (ha τ (interior_subset hτ)) (hW τ (interior_subset hτ))))

/-- The full propagator bound of a growing layer, from `t₀` to the end of the window: the burn-in
factor `E_b`, the cooperative factor and the over-tilt factor multiply. -/
theorem growing_H1R_along_s_bh_1_aux_core3 {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (ψ0 t0 tb tv cW CW Aa Ab L δ Eb : ℝ)
    (ht0 : B.tIn ≤ t0) (ht0b : t0 ≤ tb) (htbv : tb ≤ tv) (hσ : 0 < B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (hψ0 : 0 < ψ0) (hψ1 : ψ0 ≤ 0.01)
    (hcoc : ∀ s' ∈ Icc t0 B.τ, ∀ m ∈ Icc t0 B.τ, ∀ u ∈ Icc t0 B.τ, s' ≤ m → m ≤ u →
      R.Rtil u s' = (R.Rtil u m).comp (R.Rtil m s'))
    (hEb : 1 ≤ Eb) (hburn : ∀ v u : ℝ, t0 ≤ v → v ≤ u → u ≤ min tb B.τ → ‖R.Rtil u v‖ ≤ Eb)
    (hmono : MonotoneOn R.growth (Icc t0 (min tv B.τ)))
    (ha : ∀ t ∈ Icc B.tIn (min tv B.τ), 0 ≤ R.ac t) (hb : ∀ t ∈ Icc B.tIn (min tv B.τ), 0 ≤ R.bc t)
    (hac : ContinuousOn R.ac (Icc B.tIn (min tv B.τ)))
    (hbc : ContinuousOn R.bc (Icc B.tIn (min tv B.τ)))
    (hcW : 0 < cW) (hcW1 : cW ≤ 1) (hCW : 1 ≤ CW)
    (hg : ∀ t ∈ Icc t0 B.τ, 0 < R.growth t)
    (hfloor : ∀ t ∈ Icc tb (min tv B.τ), cW * R.growth t ≤ R.whatDc t)
    (hcap : ∀ t ∈ Icc tb (min tv B.τ), R.whatDc t ≤ CW * R.growth t)
    (hAb : 0 ≤ Ab) (hL : 0 ≤ L) (hsize : ∀ t ∈ Icc tv B.τ, R.ac t ≤ Aa ∧ |R.bc t| ≤ Ab)
    (ha' : ∀ t ∈ Icc tv B.τ, 0 ≤ R.ac t)
    (hdur : B.sigma κ * ψ0 * (B.τ - tv) ≤ L) (hδ : 0 ≤ δ ∧ δ < 1 / 2)
    (hdip : ∀ s t : ℝ, tv ≤ s → s ≤ t → t ≤ B.τ → (1 - δ) * R.growth s ≤ R.growth t) :
    ∀ s' u : ℝ, t0 ≤ s' → s' ≤ u → u ≤ B.τ →
      ‖R.Rtil u s'‖ * R.growth s' ≤
        Eb * ((Real.sqrt 2 * (CW / cW)) * (Real.exp (max (Aa / ψ0 ^ 2) Ab * L) / (ψ0 * (1 - δ)))) *
          R.growth u := by
  have hC12one : 1 ≤ (Real.sqrt 2 * (CW / cW)) *
      (Real.exp (max (Aa / ψ0 ^ 2) Ab * L) / (ψ0 * (1 - δ))) := by
    have h1 : 1 ≤ Real.sqrt 2 := by norm_num
    have h3 : 1 ≤ CW / cW := by rw [le_div_iff₀ hcW]; linarith
    have hK1 : 1 ≤ Real.exp (max (Aa / ψ0 ^ 2) Ab * L) :=
      Real.one_le_exp (mul_nonneg (le_max_of_le_right hAb) hL)
    have hden : 0 < ψ0 * (1 - δ) := mul_pos hψ0 (by linarith [hδ.2])
    have hden1 : ψ0 * (1 - δ) ≤ 1 := by nlinarith [hδ.1]
    have h4 : 1 ≤ Real.exp (max (Aa / ψ0 ^ 2) Ab * L) / (ψ0 * (1 - δ)) := by
      rw [le_div_iff₀ hden]; nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h3) h4
  have hBn : ∀ s' u : ℝ, t0 ≤ s' → s' ≤ u → u ≤ min tb B.τ → ‖R.Rtil u s'‖ * R.growth s' ≤
      Eb * R.growth u := by
    intro s' u hs' hsu hu
    have hGs : 0 < R.growth s' := hg s' ⟨hs', hsu.trans (hu.trans (min_le_right _ _))⟩
    have hmem : ∀ x, t0 ≤ x → x ≤ min tb B.τ → x ∈ Icc t0 (min tv B.τ) := fun x h1 h2 ↦
      ⟨h1, le_min ((h2.trans (min_le_left _ _)).trans htbv) (h2.trans (min_le_right _ _))⟩
    have hGle : R.growth s' ≤ R.growth u :=
      hmono (hmem s' hs' (hsu.trans hu)) (hmem u (hs'.trans hsu) hu) hsu
    calc ‖R.Rtil u s'‖ * R.growth s' ≤
          Eb * R.growth s' := mul_le_mul_of_nonneg_right (hburn s' u hs' hsu hu) hGs.le
      _ ≤ Eb * R.growth u := mul_le_mul_of_nonneg_left hGle (by linarith)
  intro s' u hs' hsu hu
  have hGu : 0 < R.growth u := hg u ⟨hs'.trans hsu, hu⟩
  rcases le_or_gt tb B.τ with htb | htb
  · have hmin : min tb B.τ = tb := min_eq_left htb
    rw [hmin] at hBn
    have hcore := growing_H1R_along_s_bh_1_aux_core R ψ0 tb tv cW CW Aa Ab L δ (ht0.trans ht0b)
        htbv hσ hμ hψ0 hψ1
      (fun s₁ hs₁ m hm u₁ hu₁ ↦
        hcoc s₁ ⟨ht0b.trans hs₁.1, hs₁.2⟩ m ⟨ht0b.trans hm.1, hm.2⟩ u₁ ⟨ht0b.trans hu₁.1, hu₁.2⟩)
      ha hb hac hbc hcW hcW1 hCW (fun t ht ↦ hg t ⟨ht0b.trans ht.1, ht.2⟩) hfloor hcap hAb hL hsize
        ha' hdur hδ hdip
    exact growing_H1R_along_s_pot_2_aux_glue (fun a c ↦ R.Rtil a c) R.growth t0 tb B.τ Eb _ ht0b htb
        hEb hC12one hg hcoc hBn hcore
      s' u hs' hsu hu
  · have hmin : min tb B.τ = B.τ := min_eq_right htb.le
    rw [hmin] at hBn
    have h1 := hBn s' u hs' hsu hu
    have h0 : 0 ≤ Eb * R.growth u := mul_nonneg (by linarith) hGu.le
    calc ‖R.Rtil u s'‖ * R.growth s' ≤ Eb * R.growth u := h1
      _ = Eb * R.growth u * 1 := by ring
      _ ≤ Eb * R.growth u * ((Real.sqrt 2 * (CW / cW)) *
          (Real.exp (max (Aa / ψ0 ^ 2) Ab * L) / (ψ0 * (1 - δ)))) :=
          mul_le_mul_of_nonneg_left hC12one h0
      _ = _ := by ring

end EulerBlowup.Ring.Tower
