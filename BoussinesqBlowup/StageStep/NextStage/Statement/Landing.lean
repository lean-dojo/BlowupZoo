/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.Bootstrap
import BoussinesqBlowup.Layer.Propagator
import BoussinesqBlowup.OverTiltProfile
import BoussinesqBlowup.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.StageStep.Landing.PreCrossing
import BoussinesqBlowup.StageStep.Landing.Selection.SlopeFloor
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.NextState
import CAS.CEGA
import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore.Repack
import BoussinesqBlowup.StageStep.NextStage.DressedDrive.Bounds

/-!
# Selecting the hump length and landing in the window

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `theoremH_landing_in_W_aux_delta`: The angle from the child to the parent is `arctan (psi0 / C)`.
* `theoremH_landing_in_W_aux_stretch`: `psi0 ‖ξ_{k+1}‖ = khat sqrt (C^2 + psi0^2)`.
* `theoremH_landing_in_W_aux_vert`: When the parent's tilt equals `delta k`, the child's wave vector
  is vertical and upward.
* `theoremH_landing_in_W_aux_cert`: The certificate windows at a box point: positive slope up to
  `zlo`, negative at `zhi`, and for landings in `[zlo, zhi]` the landed state has `Φ ∈ [2.13,
  2.41]`, `C ∈ [3.90, 4.10]`, the angle in `[0.175, 0.311] ψ0` and slow time at most `3.5`.
* `theoremH_aux_win_aux_floor`: After rescaled time `1.15` of the free window, the ratio `W / Θ` of
  a perturbed gap solution is at least `0.619`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The angle from the child to the parent is `arctan (psi0 / C)`. -/
theorem theoremH_landing_in_W_aux_delta {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (k : ℕ) (t : ℝ)
    (hψ : 0 < S.psi0 (k + 1)) (hk : 0 < S.khat k t) (hC : 0 < S.childC k t) :
    S.delta k t = Real.arctan (S.psi0 (k + 1) / S.childC k t) := by
  have ha : S.xiN k t ≠ 0 := by
    intro h0
    unfold TowerData.khat at hk
    rw [h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at hk
    exact lt_irrefl 0 hk
  have hna : 0 < ‖S.xiN k t‖ := norm_pos_iff.2 ha
  have hre : (S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)).re =
      inner ℝ (S.xiN (k + 1) t) (S.xiN k t) := by
    simp only [TowerData.zc, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        BoussinesqBlowup.inner_coord]
    ring
  have him : (S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)).im =
      inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) := by
    simp only [TowerData.zc, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2]
    ring
  have hIm : 0 < inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) := by
    unfold TowerData.khat at hk
    rw [real_inner_smul_right] at hk
    exact pos_of_mul_pos_right hk (inv_pos.2 hna).le
  have hCeq : S.childC k t = S.psi0 (k + 1) * inner ℝ (S.xiN (k + 1) t) (S.xiN k t) /
      inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) := by
    unfold TowerData.childC
    rw [real_inner_smul_right, real_inner_smul_right]
    field_simp
  have hRe : 0 < inner ℝ (S.xiN (k + 1) t) (S.xiN k t) := by
    rw [hCeq] at hC
    have := div_pos_iff.1 hC
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact pos_of_mul_pos_right h1 hψ.le
    · exact absurd h2 (not_lt.2 hIm.le)
  have hre' : 0 < (S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)).re := by rw [hre]; exact hRe
  unfold TowerData.delta
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre')
  rw [abs_lt] at harg
  rw [← Real.arctan_tan harg.1 harg.2, Complex.tan_arg, hre, him]
  congr 1
  rw [hCeq]
  have hne1 : inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) ≠ 0 := hIm.ne'
  have hne2 : inner ℝ (S.xiN (k + 1) t) (S.xiN k t) ≠ 0 := hRe.ne'
  field_simp

/-- `psi0 ‖ξ_{k+1}‖ = khat sqrt (C^2 + psi0^2)`. -/
theorem theoremH_landing_in_W_aux_stretch {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr)
    (k : ℕ) (t : ℝ)
    (hψ : 0 < S.psi0 (k + 1)) (hk : 0 < S.khat k t) :
    S.psi0 (k + 1) * ‖S.xiN (k + 1) t‖ =
      S.khat k t * Real.sqrt (S.childC k t ^ 2 + S.psi0 (k + 1) ^ 2) := by
  have ha : S.xiN k t ≠ 0 := by
    intro h0
    unfold TowerData.khat at hk
    rw [h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at hk
    exact lt_irrefl 0 hk
  have hna : 0 < ‖S.xiN k t‖ := norm_pos_iff.2 ha
  have hu : ‖(‖S.xiN k t‖)⁻¹ • S.xiN k t‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hna), inv_mul_cancel₀ hna.ne']
  have hexp := Tower.frame2D_facts_aux_expand ((‖S.xiN k t‖)⁻¹ • S.xiN k t) (S.xiN (k + 1) t) hu
  have hns := Tower.frame2D_facts_aux_normsq_expand ((‖S.xiN k t‖)⁻¹ • S.xiN k t) hu
    (inner ℝ ((‖S.xiN k t‖)⁻¹ • S.xiN k t) (S.xiN (k + 1) t))
    (inner ℝ (perp ((‖S.xiN k t‖)⁻¹ • S.xiN k t)) (S.xiN (k + 1) t))
  rw [← hexp] at hns
  have hperp : inner ℝ (perp ((‖S.xiN k t‖)⁻¹ • S.xiN k t)) (S.xiN (k + 1) t) = -S.khat k t := by
    unfold TowerData.khat
    rw [BoussinesqBlowup.inner_coord, BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2,
      (Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2]
    ring
  have hC : S.childC k t = S.psi0 (k + 1) * inner ℝ ((‖S.xiN k t‖)⁻¹ • S.xiN k t)
      (S.xiN (k + 1) t) / S.khat k t := by
    unfold TowerData.childC TowerData.khat; rw [real_inner_comm]
  have hcoord : inner ℝ ((‖S.xiN k t‖)⁻¹ • S.xiN k t) (S.xiN (k + 1) t) =
      S.childC k t * S.khat k t / S.psi0 (k + 1) := by
    grind
  rw [hperp, hcoord] at hns
  have hsq : (S.psi0 (k + 1) * ‖S.xiN (k + 1) t‖) ^ 2 =
      (S.khat k t * Real.sqrt (S.childC k t ^ 2 + S.psi0 (k + 1) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hns]
    field_simp
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq

/-- When the parent's tilt equals `delta k`, the child's wave vector is vertical and upward. -/
theorem theoremH_landing_in_W_aux_vert {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (k : ℕ) (t : ℝ)
    (ha : S.xiN k t ≠ 0) (hb : S.xiN (k + 1) t ≠ 0) (heq : S.tauTilt k t = S.delta k t) :
    S.xiN (k + 1) t = (S.xiN (k + 1) t 1) • e 1 ∧ 0 < S.xiN (k + 1) t 1 := by
  have hz : S.zc k t ≠ 0 := by
    intro h0; apply ha; ext i
    have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
    simp only [TowerData.zc, Complex.zero_re, Complex.zero_im] at h1 h2
    fin_cases i <;> simp [h1, h2]
  have hw : S.zc (k + 1) t ≠ 0 := by
    intro h0; apply hb; ext i
    have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
    simp only [TowerData.zc, Complex.zero_re, Complex.zero_im] at h1 h2
    fin_cases i <;> simp [h1, h2]
  have hI : (starRingEnd ℂ) Complex.I ≠ 0 := by simp
  have hx : S.zc k t * (starRingEnd ℂ) Complex.I ≠ 0 := mul_ne_zero hz hI
  have hy : S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t) ≠ 0 :=
    mul_ne_zero hz ((map_ne_zero _).2 hw)
  unfold TowerData.tauTilt TowerData.delta at heq
  rw [Complex.arg_eq_arg_iff hx hy] at heq
  have hr : 0 < ‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
      (starRingEnd ℂ) Complex.I‖ :=
    div_pos (norm_pos_iff.2 hy) (norm_pos_iff.2 hx)
  have hconj : (starRingEnd ℂ) (S.zc (k + 1) t) =
      ((‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
        (starRingEnd ℂ) Complex.I‖ : ℝ) : ℂ) *
        (starRingEnd ℂ) Complex.I := by
    have h1 : S.zc k t * (((‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ /
        ‖S.zc k t * (starRingEnd ℂ) Complex.I‖ : ℝ) : ℂ) * (starRingEnd ℂ) Complex.I) =
        S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t) := by
      push_cast
      linear_combination heq
    exact (mul_left_cancel₀ hz h1).symm
  have hwI : S.zc (k + 1) t =
      ((‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
        (starRingEnd ℂ) Complex.I‖ : ℝ) : ℂ) * Complex.I := by
    have := congrArg (starRingEnd ℂ) hconj
    simpa using this
  have h0 : S.xiN (k + 1) t 0 = 0 := by
    have := congrArg Complex.re hwI
    simpa [TowerData.zc] using this
  have h1 : S.xiN (k + 1) t 1 = ‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
      (starRingEnd ℂ) Complex.I‖ := by
    have := congrArg Complex.im hwI
    simpa [TowerData.zc] using this
  refine ⟨?_, by rw [h1]; exact hr⟩
  ext i
  fin_cases i
  · simp [e, h0]
  · simp [e]

/-- The certificate windows at a box point: positive slope up to `zlo`, negative at `zhi`, and for
landings in `[zlo, zhi]` the landed state has `Φ ∈ [2.13, 2.41]`, `C ∈ [3.90, 4.10]`, the angle in
`[0.175, 0.311] ψ0` and slow time at most `3.5`. -/
theorem theoremH_landing_in_W_aux_cert (hW : LandingWindowsW) (k : ℕ) (hk : 1 ≤ k) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) {d : ReducedSystem.Dressing} (hd : d.IsC1)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {D : ℝ} {y : ℝ → St}
    (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y)
    (zlo zhi : ℝ) (hz : zlo = (if k = 1 then rbZlo else rsZlo) ∧
      zhi = (if k = 1 then rbZhi else rsZhi)) :
    (1.47 : ℝ) ≤ zlo ∧ zlo < zhi ∧ zhi ≤ 1.556 ∧
    (0 < D → D ≤ zlo → 0 < (y (R.sv + D)).V / (y (R.sv + D)).Θ ∧ 0 < (y (R.sv + D)).Θ) ∧
    (D = zhi → (y (R.sv + D)).V / (y (R.sv + D)).Θ < 0 ∧ 0 < (y (R.sv + D)).Θ) ∧
    (D ∈ Icc zlo zhi → 0 < (y (R.sv + D)).Θ ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
      (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧ Real.arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈
        Icc (0.175 : ℝ) 0.311 ∧
      R.sv + D ≤ 3.5) := by
  obtain ⟨hzlo, hzhi⟩ := hz
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1' : k = 1 := by omega
    rw [ite_eq_left hk1'] at hzlo hzhi
    subst hzlo hzhi
    have hr := hbig hk1'
    have n1 : (1.47 : ℝ) ≤ rbZlo := by unfold rbZlo; norm_num
    have n2 : rbZlo < rbZhi := by unfold rbZlo rbZhi; norm_num
    have n3 : rbZhi ≤ 1.556 := by unfold rbZhi; norm_num
    have n4 : rbZhi ≤ rbD2 := by unfold rbZhi rbD2; norm_num
    refine ⟨n1, n2, n3, fun hD0 hDz ↦ ?_, fun hDe ↦ ?_, fun hDI ↦ ?_⟩
    · obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd hr R
        (D := D) ⟨hD0, by linarith⟩ hy
      exact ⟨hpos hDz, hΘ _ ⟨by linarith, le_rfl⟩⟩
    · obtain ⟨hΘ, -, hneg⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd hr R
        (D := D) ⟨by linarith, by linarith⟩ hy
      exact ⟨hneg hDe, hΘ _ ⟨by linarith [show (0 : ℝ) < D by linarith], le_rfl⟩⟩
    · have hD0 : D ∈ Ioc 0 rbD2 := ⟨by linarith [hDI.1], by linarith [hDI.2]⟩
      obtain ⟨hΘ, -, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd hr R hD0 hy
      obtain ⟨-, -, hC, hA, -, -, -⟩ :=
        realized_overTilt_windows hW.dressedBig ψ₀ c₀ Θ₀ w hbox d hd hr R D hDI y hy
      have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
        fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
      obtain ⟨Cfun, R', _, hsv, hm1, hm2, _, hy'⟩ :=
        realized_firstRoot_exists_fold_aux hbox hd heps hr.lam hr.eta
        le_rfl le_rfl (by norm_num) (by norm_num : (0.00032 : ℝ) * 6 + 1e-10 ≤ 0.002) R hD0 hy
      have hΦ := hW.dressedBig.W1_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
      have h4 := hW.dressedBig.W4_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI
      rw [hsv] at hΦ h4
      exact ⟨hΘ _ ⟨by linarith [hD0.1], le_rfl⟩, hΦ,
          ⟨by linarith [hC.1], by linarith [hC.2]⟩, hA, h4⟩
  · have hk1' : ¬ k = 1 := by omega
    rw [ite_eq_right hk1'] at hzlo hzhi
    subst hzlo hzhi
    have hr := hsmall hk2
    have n1 : (1.47 : ℝ) ≤ rsZlo := by unfold rsZlo; norm_num
    have n2 : rsZlo < rsZhi := by unfold rsZlo rsZhi; norm_num
    have n3 : rsZhi ≤ 1.556 := by unfold rsZhi; norm_num
    have n4 : rsZhi ≤ rsD2 := by unfold rsZhi rsD2; norm_num
    have n5 : rsD2 ≤ rbD2 := by unfold rsD2 rbD2; norm_num
    refine ⟨n1, n2, n3, fun hD0 hDz ↦ ?_, fun hDe ↦ ?_, fun hDI ↦ ?_⟩
    · obtain ⟨hΘ, hpos, -, -⟩ :=
        realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd hr R
        (D := D) ⟨hD0, by linarith⟩ hy
      exact ⟨hpos hDz, hΘ _ ⟨by linarith, le_rfl⟩⟩
    · obtain ⟨hΘ, -, hneg, -⟩ :=
        realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd hr R
        (D := D) ⟨by linarith, by linarith⟩ hy
      exact ⟨hneg hDe, hΘ _ ⟨by linarith [show (0 : ℝ) < D by linarith], le_rfl⟩⟩
    · have hD0 : D ∈ Ioc 0 rsD2 := ⟨by linarith [hDI.1], by linarith [hDI.2]⟩
      have hD0' : D ∈ Ioc 0 rbD2 := ⟨hD0.1, hD0.2.trans n5⟩
      obtain ⟨hΘ, -, -, hwin⟩ :=
        realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd hr R hD0 hy
      obtain ⟨-, -, hA, -, -⟩ := hwin hDI
      have heps : ∀ s, |d.ε₁ s| ≤ 0.0008 ∧ |d.ε₂ s| ≤ 0.0008 ∧ |d.ε₃ s| ≤ 0.0008 :=
        fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
      obtain ⟨Cfun, R', _, hsv, hm1, hm2, _, hy'⟩ :=
        realized_firstRoot_exists_fold_aux hbox hd heps hr.lam hr.eta
        (by norm_num) (by norm_num) (by norm_num)
          (by norm_num : (4e-12 : ℝ) * 6 + 1e-10 ≤ 0.0002) R hD0' hy
      have hΦ := hW.dressedSmall.W1_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
      have hC := hW.dressedSmall.W3_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI y hy'
      have h4 := hW.dressedSmall.W4_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI
      rw [hsv] at hΦ hC h4
      exact ⟨hΘ _ ⟨by linarith [hD0.1], le_rfl⟩, ⟨by linarith [hΦ.1], by linarith [hΦ.2]⟩,
        ⟨by linarith [hC.1], by linarith [hC.2]⟩, hA, h4⟩

/-- After rescaled time `1.15` of the free window, the ratio `W / Θ` of a perturbed gap solution is
at least `0.619`. -/
theorem theoremH_aux_win_aux_floor (om p q z Θ W : ℝ → ℝ) (μm μp νm νp Tw : ℝ)
    (hs : Fan.SolvesGapPert om p q z Θ W Tw)
    (hfeed : ∀ t ∈ Ioo 0 Tw, 1 - μm ≤ p t * (1 + z t ^ 2) ∧ p t * (1 + z t ^ 2) ≤ 1 + μp)
    (htorque : ∀ t ∈ Ioo 0 Tw, 1 - νm ≤ q t ∧ q t ≤ 1 + νp) (hμm1 : μm < 1)
    (hpos : ∀ t ∈ Icc 0 Tw, 0 < Θ t ∧ 0 ≤ W t) (hνm : νm ≤ 1 / 125) (hμp : μp ≤ 3 / 200) :
    ∀ t ∈ Icc 0 Tw, 1.15 ≤ t → 0.619 ≤ W t / Θ t := by
  have hΘ : ∀ t ∈ Icc 0 Tw, 0 < Θ t := fun t ht ↦ (hpos t ht).1
  have hric := Fan.pert_riccati om p q z Θ W Tw hs hΘ
  have hrate : ∀ t ∈ Ioo 0 Tw, W t / Θ t ≤ 0.6195 → 0.6024 ≤ q t - p t * (W t / Θ t) ^ 2 := by
    intro t ht hr
    have htI : t ∈ Icc 0 Tw := Ioo_subset_Icc_self ht
    obtain ⟨hf1, hf2⟩ := hfeed t ht
    obtain ⟨hq1, -⟩ := htorque t ht
    have hp0 : 0 < p t := by nlinarith
    have hp1 : p t ≤ 1 + μp := by nlinarith
    have hr0 : 0 ≤ W t / Θ t := div_nonneg (hpos t htI).2 (hΘ t htI).le
    have hr2 : (W t / Θ t) ^ 2 ≤ 0.6195 ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have hpr : p t * (W t / Θ t) ^ 2 ≤ (1 + μp) * 0.6195 ^ 2 :=
      mul_le_mul hp1 hr2 (sq_nonneg _) (by linarith)
    nlinarith
  have hrc : ContinuousOn (fun s ↦ W s / Θ s) (Icc 0 Tw) :=
    hs.cont_W.div hs.cont_Θ (fun t ht ↦ (hΘ t ht).ne')
  have hfc : ContinuousOn (fun s ↦ -(W s / Θ s)) (Icc 0 Tw) := hrc.neg
  intro t ht h115
  have hT : (1.15 : ℝ) ≤ Tw := h115.trans ht.2
  have hd : ∀ x ∈ Ioo 0 Tw,
      HasDerivWithinAt (fun s ↦ -(W s / Θ s)) (-(q x - p x * (W x / Θ x) ^ 2)) (Ici x) x :=
    fun x hx ↦ ((hric x hx).1.neg).hasDerivWithinAt
  have h1 : 0.6195 ≤ W 1.15 / Θ 1.15 := by
    have h01 : (0.1 : ℝ) ∈ Icc 0 Tw := ⟨by norm_num, by linarith⟩
    have ha : -(W 0.1 / Θ 0.1) ≤ -0.59 * (0.1 : ℝ) + 0.059 := by
      have := div_nonneg (hpos 0.1 h01).2 (hΘ 0.1 h01).le
      norm_num; linarith
    have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0.1) (b := 1.15)
      (f := fun s ↦ -(W s / Θ s)) (f' := fun s ↦ -(q s - p s * (W s / Θ s) ^ 2))
      (hfc.mono (Icc_subset_Icc (by norm_num) hT))
      (fun x hx ↦ hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (B := fun s ↦ -0.59 * s + 0.059) (B' := fun _ ↦ -0.59) ha
      (fun x ↦
        (((hasDerivAt_id' x).const_mul (-0.59 : ℝ)).add_const (0.059 : ℝ)).congr_deriv (by ring))
      (fun x hx heq ↦ by
        have hxI : x ∈ Ioo (0 : ℝ) Tw :=
          ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_le hT⟩
        have hr : W x / Θ x ≤ 0.6195 := by linarith only [heq, hx.2]
        have hb := hrate x hxI hr
        linarith only [hb])
    have h' : -(W 1.15 / Θ 1.15) ≤ -0.59 * (1.15 : ℝ) + 0.059 := key ⟨by norm_num, le_rfl⟩
    linarith
  have key2 := image_le_of_deriv_right_lt_deriv_boundary (a := 1.15) (b := Tw)
    (f := fun s ↦ -(W s / Θ s)) (f' := fun s ↦ -(q s - p s * (W s / Θ s) ^ 2))
    (hfc.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (fun x hx ↦ hd x ⟨by linarith [hx.1], hx.2⟩)
    (B := fun _ ↦ -0.619) (B' := fun _ ↦ 0)
    (show -(W 1.15 / Θ 1.15) ≤ -0.619 by linarith)
    (fun x ↦ hasDerivAt_const x (-0.619))
    (fun x hx heq ↦ by
      have hxI : x ∈ Ioo (0 : ℝ) Tw := ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
      have hr : W x / Θ x ≤ 0.6195 := by linarith only [heq]
      have hb := hrate x hxI hr
      linarith only [hb])
  have h' : -(W t / Θ t) ≤ -0.619 := key2 ⟨h115, ht.2⟩
  linarith

end Tower
end BoussinesqBlowup
