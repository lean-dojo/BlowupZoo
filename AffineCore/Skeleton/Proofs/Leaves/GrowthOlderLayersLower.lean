/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.HittingWindow
import AffineCore.Skeleton.Framework.StageAux.CloseCarry
import AffineCore.Skeleton.Framework.StageAux.OldStrainBlend
import AffineCore.Skeleton.Framework.StageAux.RecoverGTop.CoefficientRates.Windows

public import AffineCore.Skeleton.Leaves.R05Rec
import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
import AffineCore.Skeleton.Framework.StageAux.GrowthRates
import AffineCore.Skeleton.Framework.StageAux.OldStrainState
import AffineCore.Skeleton.Framework.StageAux.RecoverGParentCore
import AffineCore.Skeleton.Framework.StageAux.RecoverGParent
import AffineCore.Skeleton.Framework.StageAux.GrowthStanding
import AffineCore.Skeleton.Framework.StageAux.InitGrowth
import AffineCore.Skeleton.Leaves.ConstsOfLetters
import AffineCore.Skeleton.Framework.StageAux.CarriedDrift
import AffineCore.Skeleton.Framework.StageAux.Bridge
import AffineCore.Skeleton.Framework.StageAux.GrowthFactsBRestOfStanding
import AffineCore.Skeleton.Framework.StageAux.HitsStanding
import AffineCore.Skeleton.Proofs.Leaves.SteerOlderLayersUpper
import AffineCore.Skeleton.Proofs.Leaves.GrowthOlderLayersUpper
import CAS.CEGA

/-!
# Lower recovery of the older growth boxes

We prove `GrowthOlderLayersLowerStatement`, the stage-schema leaf for the lower edges of all growth
boxes from index 9 on: the vorticities and gradient ratios of the layers below the previous one and
the relative tilts of all layers below the top. Each quantity starts at the planting time inside the
band that its own landing left and moves at a bounded rate over the growth horizon. The relative
tilts decay at most like `exp(-2 ρ_rate t)` (`v9t_relTilt_lower_of`), and the budgets fit in the
recovered edges (`v9t_vthOld_lo_of`, `v9t_omOld_lo_of`, `v9t_aOld_lo_of`).
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Leaves
namespace GrowthOlderLayersLowerStatement

open Skeleton.StageAux Skeleton.StageAux.BoxesGrowth Skeleton.StageAux.GrowthRates
  Skeleton.StageAux.RecoverGParentCore Skeleton.StageAux.RecoverGParent
    Skeleton.StageAux.CarriedDrift
  Protocol Protocol.StageSetup Protocol.StageSetup.Boxes
open Leaves.GrowthOlderLayersUpperStatement

/-- For an older layer `1 ≤ i ≤ j - 1`, the decay rate `2 rhoRateAt i` of its relative tilt is at
most `kVarthetaRate (σ_i s_{i+1} + s_i σ_{i-1})`, the second term present only for `i ≥ 2`. -/
private theorem v9t_vthOld_rate_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (h1 : 1 ≤ i.val)
    (hi : i ≤ prevIdx d.j) :
    2 * rhoRateAt d.cG d.pd d.j i ≤
      d.L.kVarthetaRate * (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) +
        (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0)) := by
  have hi1 : i.val + 1 ≤ d.j := by
    have : (prevIdx d.j).val = d.j - 1 := rfl
    omega
  have hε4 := Leaves.SteerOlderLayersUpperStatement.v9t_sched_epss_le d hst
  have hCW : 1 < d.W.CW := by linarith [hst.hW.CW_gt, hst.hW.vbar_gt]
  have hCv : 1 < d.W.Cvth := hst.hW.Cvth_gt
  have hkR := hst.hDom.kVarthetaRate_dom
  have hσ : ∀ k : Fin (d.j + 1), Readout.sigma d.pd k.val = d.S.sigma (k.val + 1) :=
    fun k ↦ (Bridge.readout_sigma_succ d.W d.P d.N1 d.k k.val).symm
  have hterm : ∀ k : Fin (d.j + 1), k < i →
      1 * (omOldAbs d.cG * Readout.sigma d.pd k.val) * tiltSumBetween d.cG d.pd d.j k i ≤
        (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) *
          (d.S.sigma (k.val + 1) * d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1)) := by
    intro k hk
    rw [one_mul, v9t_omOldAbs_eq d hst, hσ k]
    have hσk : 0 < d.S.sigma (k.val + 1) := hst.sigma_pos (by have := Fin.lt_def.1 hk; omega)
    have ht := v9t_tiltSumBetween_le d hst k i hk hi1
    have h0 : 0 ≤ 2 * d.W.CW * d.S.sigma (k.val + 1) := by positivity
    calc 2 * d.W.CW * d.S.sigma (k.val + 1) * tiltSumBetween d.cG d.pd d.j k i
        ≤ 2 * d.W.CW * d.S.sigma (k.val + 1) *
          (2 * d.W.Cvth * ((1 + d.epsS) * d.S.sTilt d.P d.N1 d.k (k.val + 2))) :=
          mul_le_mul_of_nonneg_left ht h0
      _ = (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) *
          (d.S.sigma (k.val + 1) * d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1)) := by
          linarith
  have hsum : rhoRateAt d.cG d.pd d.j i ≤ (4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) *
      ∑ k : Fin (d.j + 1), (if k <
        i then d.S.sigma (k.val + 1) * d.S.sTilt d.P d.N1 d.k (k.val + 1 + 1) else 0) := by
    unfold rhoRateAt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs with hk
    · exact hterm k hk
    · simp
  have hguard := c3_sum_guard_eq_range i (fun p ↦
      d.S.sigma (p + 1) * d.S.sTilt d.P d.N1 d.k (p + 1 + 1))
  rw [hguard] at hsum
  have hshift : ∑ p ∈ Finset.range i.val, d.S.sigma (p + 1) * d.S.sTilt d.P d.N1 d.k (p + 1 + 1) =
      ∑ p ∈ Finset.Ico 1 (i.val + 1), d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_add' (fun p ↦
        d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1)) 0 i.val 1]
  rw [hshift, Finset.sum_Ico_succ_top h1] at hsum
  have hσi : 0 < d.S.sigma i.val := hst.sigma_pos (by omega)
  obtain ⟨hspos, -, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 1)
      (by omega) (by omega)
  have hmain : 0 ≤ d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) := by positivity
  have hold : (1 - d.epsS) * ∑ p ∈ Finset.Ico 1 i.val,
      d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1) ≤
      (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0) := by
    split_ifs with h3
    · have hIcc : Finset.Ico 1 i.val = Finset.Icc 1 (i.val + 1 - 2) := by rfl
      rw [hIcc]
      have := v9t_sched_sum_sigma_s d hst (i.val + 1) h3 (by omega)
      rwa [show i.val + 1 - 1 = i.val by omega, show i.val + 1 - 2 = i.val - 1 by omega] at this
    · have : i.val = 1 := by omega
      rw [this, Finset.Ico_self, Finset.sum_empty, mul_zero]
  have hold0 : 0 ≤ ∑ p ∈ Finset.Ico 1 i.val, d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    rw [Finset.mem_Ico] at hp
    have := hst.sigma_pos (i := p) (by omega)
    obtain ⟨hs', -, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (p + 1)
        (by omega) (by omega)
    positivity
  set Sold := ∑ p ∈ Finset.Ico 1 i.val, d.S.sigma p * d.S.sTilt d.P d.N1 d.k (p + 1)
  set M := d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1)
  set T := (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0)
  have hT0 : 0 ≤ T := le_trans (mul_nonneg (by linarith) hold0) hold
  have hK : 0 ≤ d.W.CW * d.W.Cvth := by positivity
  have hcore : 8 * (1 + d.epsS) * (Sold + M) ≤ 20 * (M + T) := by nlinarith
  have hMT : 0 ≤ M + T := add_nonneg hmain hT0
  calc 2 * rhoRateAt d.cG d.pd d.j i
      ≤ 2 * ((4 * d.W.CW * d.W.Cvth * (1 + d.epsS)) * (Sold + M)) := by linarith
    _ = (d.W.CW * d.W.Cvth) * (8 * (1 + d.epsS) * (Sold + M)) := by ring
    _ ≤ (d.W.CW * d.W.Cvth) * (20 * (M + T)) := mul_le_mul_of_nonneg_left hcore hK
    _ = (20 * d.W.CW * d.W.Cvth) * (M + T) := by ring
    _ ≤ d.L.kVarthetaRate * (M + T) := mul_le_mul_of_nonneg_right hkR hMT

/-- Grönwall from below: if `f' ≥ -κ f` on `(a, b)` then `f(t) ≥ f(a) e^{-κ (t - a)}`. -/
private theorem v9t_lower_of_deriv_ge_neg_mul {f f' : ℝ → ℝ} {a b κ : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hlo : ∀ t ∈ Ioo a b, -κ * f t ≤ f' t) :
    ∀ t ∈ Icc a b, f a * Real.exp (-κ * (t - a)) ≤ f t := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  set g : ℝ → ℝ := fun r ↦ f r * Real.exp (κ * (r - a)) with hg
  have hgc : ContinuousOn g (Icc a b) :=
    hfc.mul ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
  have hgd : ∀ r ∈ Ioo a b,
      HasDerivAt g (f' r * Real.exp (κ * (r - a)) + f r * (Real.exp (κ * (r - a)) * κ)) r := by
    intro r hr
    have he : HasDerivAt (fun r ↦ Real.exp (κ * (r - a))) (Real.exp (κ * (r - a)) * κ) r := by cas
    exact (hf r hr).mul he
  have hmono := ODE.mul_le_sub_of_le_deriv (lo := 0) hgc hgd (fun r hr ↦ ?_) ha ht ht.1
  · have hga : g a = f a := by simp [hg]
    have hgt : g t = f t * Real.exp (κ * (t - a)) := rfl
    have h1 : f a ≤ f t * Real.exp (κ * (t - a)) := by rw [← hga, ← hgt]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-κ * (t - a))).le
    rw [mul_assoc, ← Real.exp_add] at h2
    have h3 : κ * (t - a) + -κ * (t - a) = 0 := by ring
    rwa [h3, Real.exp_zero, mul_one] at h2
  · have hexp : 0 ≤ Real.exp (κ * (r - a)) := (Real.exp_pos _).le
    have : 0 ≤ (f' r + κ * f r) * Real.exp (κ * (r - a)) :=
      mul_nonneg (by linarith [hlo r hr]) hexp
    linarith [this, show f' r * Real.exp (κ * (r - a)) + f r * (Real.exp (κ * (r - a)) * κ) =
      (f' r + κ * f r) * Real.exp (κ * (r - a)) by ring]

/-- For adjacent layers `ip = i - 1` with positive charts,
`|Σ_i - Σ_ip| ≤ (∑_{k<i} W_k B_k (Θ_k + Θ'_k)) |θ_{ip,i}|`, where `W_k`, `B_k`, `Θ_k` and `Θ'_k`
bound the ramp, the vorticity and the angles from layer `k` to layers `i` and `ip`. It bounds the
derivative of the relative tilt in `v9t_relTilt_lower_of`. -/
private theorem v9t_abs_SigmaIdx_sub_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (ip i : Fin m) (hip : ip.val + 1 = i.val) {Wb B Θ Θ' : Fin m → ℝ}
    (hchart : ∀ k : Fin m, k ≤ i → 0 < Readings.zeta P x k 1)
    (hw : ∀ k : Fin m, k < i → |Readings.ramp eta P t k| ≤ Wb k)
    (hΩ : ∀ k : Fin m, k < i → |x.Omega k| ≤ B k)
    (hθ : ∀ k : Fin m, k < i → |OldStrainState.thetaIdx P x k i| ≤ Θ k)
    (hθ' : ∀ k : Fin m, k < ip → |OldStrainState.thetaIdx P x k ip| ≤ Θ' k)
    (hΘ' : ∀ k : Fin m, k < i → 0 ≤ Θ' k) :
    |Readings.SigmaIdx eta P t x i - Readings.SigmaIdx eta P t x ip| ≤
      (∑ k : Fin m, if k < i then Wb k * B k * (Θ k + Θ' k) else 0) *
        |OldStrainState.thetaIdx P x ip i| := by
  have hipi : ip < i := by rw [Fin.lt_def]; omega
  unfold Readings.SigmaIdx
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hki : k < i
  · have hWk : 0 ≤ Wb k := (abs_nonneg _).trans (hw k hki)
    have hBk : 0 ≤ B k := (abs_nonneg _).trans (hΩ k hki)
    have hΘk : 0 ≤ Θ k := (abs_nonneg _).trans (hθ k hki)
    have hk1 : 0 < Readings.zeta P x k 1 := hchart k hki.le
    have hi1 : 0 < Readings.zeta P x i 1 := hchart i le_rfl
    have hp1 : 0 < Readings.zeta P x ip 1 := hchart ip hipi.le
    rw [ite_eq_left hki, ite_eq_left hki, OldStrainState.inner_perp_ehat_ehat P x k i hk1 hi1]
    by_cases hkp : k < ip
    · rw [ite_eq_left hkp, OldStrainState.inner_perp_ehat_ehat P x k ip hk1 hp1, ← mul_sub,
          neg_sq, neg_sq,
        abs_mul, abs_mul]
      have hd : OldStrainState.thetaIdx P x k i - OldStrainState.thetaIdx P x k ip =
          OldStrainState.thetaIdx P x ip i := by
        have := OldStrainState.thetaIdx_add P x k ip i; linarith
      have hs := OldStrainBlend.abs_sin_sq_sub_sin_sq_le_mul (OldStrainState.thetaIdx P x k i)
          (OldStrainState.thetaIdx P x k ip)
      rw [hd] at hs
      have hsum : |OldStrainState.thetaIdx P x k i| +
          |OldStrainState.thetaIdx P x k ip| ≤ Θ k + Θ' k :=
        add_le_add (hθ k hki) (hθ' k hkp)
      calc |Readings.ramp eta P t k| * |x.Omega k| *
            |Real.sin (OldStrainState.thetaIdx P x k i) ^ 2 -
                Real.sin (OldStrainState.thetaIdx P x k ip) ^ 2|
          ≤ Wb k * B k * ((Θ k + Θ' k) * |OldStrainState.thetaIdx P x ip i|) :=
            mul_le_mul (mul_le_mul (hw k hki) (hΩ k hki) (abs_nonneg _) hWk)
              (hs.trans (mul_le_mul_of_nonneg_right hsum (abs_nonneg _))) (abs_nonneg _)
              (mul_nonneg hWk hBk)
        _ = Wb k * B k * (Θ k + Θ' k) * |OldStrainState.thetaIdx P x ip i| := by ring
    · have hkeq : k = ip := by omega
      rw [ite_eq_right hkp, sub_zero, neg_sq, abs_mul, abs_mul, abs_pow, sq_abs, hkeq]
      have hs : Real.sin (OldStrainState.thetaIdx P x ip i) ^ 2 ≤
          |OldStrainState.thetaIdx P x ip i| * |OldStrainState.thetaIdx P x ip i| :=
        Real.sin_sq_le_sq.trans_eq (by rw [abs_mul_abs_self, sq])
      have hW := hw ip hipi
      have hBb := hΩ ip hipi
      have hT := hθ ip hipi
      have hT' := hΘ' ip hipi
      have h0W : 0 ≤ Wb ip := (abs_nonneg _).trans hW
      have h0B : 0 ≤ B ip := (abs_nonneg _).trans hBb
      calc |Readings.ramp eta P t ip| * |x.Omega ip| *
            Real.sin (OldStrainState.thetaIdx P x ip i) ^ 2
          ≤ Wb ip * B ip * (|OldStrainState.thetaIdx P x ip i| *
            |OldStrainState.thetaIdx P x ip i|) :=
            mul_le_mul (mul_le_mul hW hBb (abs_nonneg _) h0W) hs (sq_nonneg _) (mul_nonneg h0W h0B)
        _ ≤ Wb ip * B ip * ((Θ ip + Θ' ip) * |OldStrainState.thetaIdx P x ip i|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) (mul_nonneg h0W h0B)
        _ = Wb ip * B ip * (Θ ip + Θ' ip) * |OldStrainState.thetaIdx P x ip i| := by ring
  · have hkp : ¬ k < ip := fun h ↦ hki (h.trans hipi)
    rw [ite_eq_right hki, ite_eq_right hkp, ite_eq_right hki, sub_zero, abs_zero, zero_mul]

/-- In standing every rate `rhoRateAt` is nonnegative. -/
private theorem v9t_rhoRateAt_nonneg {d : LeafData} (hst : GenStanding d) (hcb : ChartBudget d)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j) : 0 ≤ rhoRateAt d.cG d.pd d.j i := by
  unfold rhoRateAt
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs with hk
  · have hk1 : k.val + 1 ≤ d.j := by
      have h1 := Fin.lt_def.1 hk; have h2 := Fin.le_def.1 hi
      have : (prevIdx d.j).val = d.j - 1 := rfl
      omega
    have hσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k :=
      (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos k hk1
    have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
    have hT : 0 ≤ tiltSumBetween d.cG d.pd d.j k i :=
      le_trans (by unfold tiltSumBetween; exact le_of_eq (Finset.sum_eq_zero fun l _ ↦ by
        norm_num).symm)
        (v9t_tiltSumBetween_mono d hst hcb k k i hk.le)
    have : 0 < Readout.sigma d.pd (k : ℕ) := hσ
    positivity
  · exact le_rfl

/-- Along a generic growth run, the relative tilt of an older layer stays above any `lo` with
`lo ≤ ϑ(t_in) e^{-2 rhoRateAt · horizon}`. -/
private theorem v9t_relTilt_lower_of (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (i : Fin (d.j + 1)) (hi : i ≤ prevIdx d.j) {lo : ℝ}
    (hbud : lo ≤ relTilt (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i *
      Real.exp (-((2 * rhoRateAt d.cG d.pd d.j i) * (Readout.stageSetup d.pd d.j).inp.horizon)))
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    lo ≤ relTilt (Readout.stageSetup d.pd d.j).P (x t) i := by
  have ⟨hx, hx0, hass⟩ := hrun
  have hj := hst.one_le
  have hi1 : i.val + 1 ≤ d.j := by
    have h2 := Fin.le_def.1 hi
    have : (prevIdx d.j).val = d.j - 1 := rfl
    omega
  obtain ⟨ip, hip⟩ : ∃ ip : Fin (d.j + 1), ip.val = i.val - 1 := ⟨⟨i.val - 1, by omega⟩, rfl⟩
  have hiple : ip ≤ prevIdx d.j := by omega
  have hz2 : ∀ k : Fin (d.j + 1), k ≤ prevIdx d.j → ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 < Readings.zeta (Readout.stageSetup d.pd d.j).P (x s) k 1 :=
    fun k hk ↦ zeta2_pos_of d hst hcb hrun k hk
  have hspos : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).s i :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos i
  have hnn : ∀ s ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      0 ≤ relTilt (Readout.stageSetup d.pd d.j).P (x s) i := by
    intro s hs
    have h := hass s hs
    rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hvth⟩ := h
    exact le_trans (mul_nonneg hcb.vthOldLo_nonneg hspos.le) (hvth i hi1).1
  have hfc : ContinuousOn (fun s ↦ relTilt (Readout.stageSetup d.pd d.j).P (x s) i)
      (Icc (Readout.stageSetup d.pd d.j).tin t) :=
    ((continuousOn_relTilt (Readout.stageSetup d.pd d.j).P hst.thNonneg i).comp hx.cont
      (fun s hs ↦ hx.mem s hs)).mono (Icc_subset_Icc le_rfl ht.2)
  have hκ : 0 ≤ (2 * rhoRateAt d.cG d.pd d.j i) :=
    mul_nonneg zero_le_two (v9t_rhoRateAt_nonneg hst hcb i hi)
  have hder : ∀ s ∈ Ioo (Readout.stageSetup d.pd d.j).tin t,
      HasDerivAt (fun τ ↦ relTilt (Readout.stageSetup d.pd d.j).P (x τ) i)
        (Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) ip -
          Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i) s ∧
      -((2 * rhoRateAt d.cG d.pd d.j i)) * relTilt (Readout.stageSetup d.pd d.j).P (x s) i ≤
        Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) ip -
          Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i := by
    intro s hs
    have hsO : s ∈ Ioo (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    have hsI : s ∈ Icc (Readout.stageSetup d.pd d.j).tin c := ⟨hs.1.le, hsO.2.le⟩
    have hnns := hnn s hsI
    by_cases h0 : i.val = 0
    · have hipeq : ip = i := Fin.ext (by omega)
      have hSig0 : Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i = 0 := by
        unfold Readings.SigmaIdx
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [ite_eq_right (by rw [Fin.lt_def]; omega)]
      rw [hipeq, sub_self]
      refine ⟨?_, by nlinarith⟩
      have hf : (fun τ ↦ relTilt (Readout.stageSetup d.pd d.j).P (x τ) i) =
          fun τ ↦ tiltChart (Readout.stageSetup d.pd d.j).P (x τ) i + (x τ).psi :=
        funext fun τ ↦ InitGrowth.relTilt_of_eq_zero _ _ h0
      rw [hf]
      have h := (Along.hasDerivAt_tilt hx hsO i (hz2 i hi s hsI)).add (Along.hasDerivAt_psi hx hsO)
      refine h.congr_deriv ?_
      rw [hSig0]
      ring
    · have hipi : ip.val + 1 = i.val := by omega
      refine ⟨?_, ?_⟩
      · have hf : (fun τ ↦ relTilt (Readout.stageSetup d.pd d.j).P (x τ) i) =
            fun τ ↦ tiltChart (Readout.stageSetup d.pd d.j).P (x τ) i -
              tiltChart (Readout.stageSetup d.pd d.j).P (x τ) ip :=
          funext fun τ ↦ InitGrowth.relTilt_of_ne_zero _ _ (j := ip) h0 hip
        rw [hf]
        exact Along.hasDerivAt_tilt_sub hx hsO ip i (hz2 ip hiple s hsI) (hz2 i hi s hsI)
      · have hassS0 := hass s hsI
        have hassS := hass s hsI
        rw [HitsStanding.recordOf_gBoxes_of_one_le d d.pd hj, inAssumed_iff] at hassS
        obtain ⟨-, -, -, -, -, -, -, -, -, hold, -⟩ := hassS
        have hσpos := (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos
        have hb : |Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) i -
            Readings.SigmaIdx d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s (x s) ip| ≤
            (2 * rhoRateAt d.cG d.pd d.j i) *
              |OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) ip i| := by
          have h1 := v9t_abs_SigmaIdx_sub_le d.pd.pr.eta (Readout.stageSetup d.pd d.j).P s
              (x s) ip i hipi
            (Wb := fun _ ↦ 1) (B := fun k ↦ omOldAbs d.cG * Readout.sigma d.pd k.val)
            (Θ := fun k ↦ tiltSumBetween d.cG d.pd d.j k i)
              (Θ' := fun k ↦ tiltSumBetween d.cG d.pd d.j k ip)
            (fun k hk ↦ hz2 k (hk.trans hi) s hsI) (fun k _ ↦ ?_) (fun k hk ↦ ?_)
            (fun k hk ↦
              (Skeleton.StageAux.RecoverGParent.thetaIdx_window_of d hst hcb hassS0 k i hk.le hi).2)
            (fun k hk ↦
              (Skeleton.StageAux.RecoverGParent.thetaIdx_window_of d hst hcb
                hassS0 k ip hk.le hiple).2)
            (fun k hk ↦ le_trans (abs_nonneg _)
              ((Skeleton.StageAux.RecoverGParent.thetaIdx_window_of d hst hcb hassS0 k k le_rfl
              (hk.le.trans hi)).2.trans (v9t_tiltSumBetween_mono d hst hcb k k ip (Fin.le_def.2 (by
                omega)))))
          · refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
            unfold rhoRateAt
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases hk : k < i
            · rw [ite_eq_left hk, ite_eq_left hk]
              have hm := v9t_tiltSumBetween_mono d hst hcb k ip i (Fin.le_def.2 (by omega))
              have hσ : 0 ≤ Readout.sigma d.pd k.val :=
                ((BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).sig_pos k (by omega)).le
              have hO : 0 ≤ omOldAbs d.cG := le_trans (abs_nonneg _) (le_max_left _ _)
              have hB : 0 ≤ omOldAbs d.cG * Readout.sigma d.pd k.val := mul_nonneg hO hσ
              nlinarith
            · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]
          · unfold Readings.ramp
            obtain ⟨h0', h1'⟩ := RecoverGParentCore.eta_mem_unit hst.hP
              ((Readout.stageSetup d.pd d.j).P.Gam k * (s - (Readout.stageSetup d.pd d.j).P.tin k))
            have h0'' : 0 ≤ d.pd.pr.eta
                ((Readout.stageSetup d.pd d.j).P.Gam k *
                  (s - (Readout.stageSetup d.pd d.j).P.tin k)) := h0'
            have h1'' : d.pd.pr.eta
                ((Readout.stageSetup d.pd d.j).P.Gam k *
                  (s - (Readout.stageSetup d.pd d.j).P.tin k)) ≤ 1 :=
              h1'
            exact abs_le.2 ⟨by linarith, h1''⟩
          · have hk2 : k.val + 2 ≤ d.j := by have := Fin.lt_def.1 hk; omega
            have hkσ : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).sig k := hσpos k (by omega)
            exact RecoverGParentCore.abs_Omega_old_le hkσ (hold k hk2).1
        have hθ : OldStrainState.thetaIdx (Readout.stageSetup d.pd d.j).P (x s) ip i =
            relTilt (Readout.stageSetup d.pd d.j).P (x s) i := by
          rw [InitGrowth.relTilt_of_ne_zero _ _ (j := ip) h0 hip]; rfl
        rw [hθ, abs_of_nonneg hnns] at hb
        have hb2 := (abs_le.1 hb).2
        linarith
  have hlow := v9t_lower_of_deriv_ge_neg_mul hfc (fun s hs ↦ (hder s hs).1)
    (fun s hs ↦ (hder s hs).2) t ⟨ht.1, le_rfl⟩
  rw [hx0] at hlow
  have helapsed :
      t - (Readout.stageSetup d.pd d.j).tin ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have h2 : c ≤ (Readout.stageSetup d.pd d.j).thor := hc.2
    have : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith [ht.2]
  have h0nn : 0 ≤ relTilt (Readout.stageSetup d.pd d.j).P (Readout.stageSetup d.pd d.j).x0 i := by
    grind
  have hexp :
      Real.exp (-((2 * rhoRateAt d.cG d.pd d.j i) * (Readout.stageSetup d.pd d.j).inp.horizon)) ≤
      Real.exp (-((2 * rhoRateAt d.cG d.pd d.j i)) * (t - (Readout.stageSetup d.pd d.j).tin)) :=
    Real.exp_le_exp.2 (by nlinarith [ht.1])
  exact hbud.trans ((mul_le_mul_of_nonneg_left hexp h0nn).trans hlow)

/-- For a path whose older vorticities, gradient ratios and relative tilts stay above their
recovered lower edges on `[tin, c]`, every growth box `n ≥ 9` stays above its lower edge there. The
proof splits the index with `v9t_get_omOld`, `v9t_get_aOld` and `v9t_get_vthOld`. -/
private theorem v9t_tail_lower_dispatch (d : LeafData) (hj : 1 ≤ d.j) {c : ℝ}
    {x : ℝ → StageState (d.j + 1)}
    (hOm : ∀ k : Fin (d.j + 1), k.val + 2 ≤ d.j → ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      d.cG.box.OmOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).sig k ≤ (x t).Omega k)
    (hA : ∀ k : Fin (d.j + 1), k.val + 2 ≤ d.j → ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      1 - d.cG.box.aOldR ≤
        ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t) k)
    (hV : ∀ i : Fin (d.j + 1), i.val + 1 ≤ d.j → ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      d.cG.box.vthOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s i ≤
        relTilt (Readout.stageSetup d.pd d.j).P (x t) i)
    (n : ℕ) (h9 : 9 ≤ n) (hn : n < ((recordOf d).growth d.pd d.j).length)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    (((recordOf d).growth d.pd d.j).get ⟨n, hn⟩).lo' ≤
      (((recordOf d).growth d.pd d.j).get ⟨n, hn⟩).f (x t) := by
  have hL : (recordOf d).growth d.pd d.j = growthList d.cG d.pd d.j := recordOf_growth_eq d d.pd hj
  have key : ∀ (L : List (BoxSpec d.j)) (_ : L = growthList d.cG d.pd d.j) (hn' : n < L.length),
      (L.get ⟨n, hn'⟩).lo' ≤ (L.get ⟨n, hn'⟩).f (x t) := by
    intro L hLn hn'
    subst hLn
    have hlen := v9t_length d.cG d.pd d.j
    rcases Nat.lt_or_ge (n - 9) (d.j - 1) with h1 | h1
    · rw [v9t_get_omOld d.cG d.pd d.j hn' h9 h1]
      change d.cG.box.OmOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).sig (layerIdx d.j (n - 9)) ≤
        (x t).Omega (layerIdx d.j (n - 9))
      exact hOm _ (by rw [layerIdx_val (by omega)]; omega) t ht
    · rcases Nat.lt_or_ge (n - 9) ((d.j - 1) + (d.j - 1)) with h2 | h2
      · rw [v9t_get_aOld d.cG d.pd d.j hn' h1 h2]
        change 1 - d.cG.box.aOldR ≤
            ampRatio (Readout.stageSetup d.pd d.j).P (Frozen.ofStage d.cG.cap d.pd d.j).sig
          (x t) (layerIdx d.j (n - 9 - (d.j - 1)))
        exact hA _ (by rw [layerIdx_val (by omega)]; omega) t ht
      · obtain ⟨hget, hlt⟩ := v9t_get_vthOld d.cG d.pd d.j hn' h9 h2
        rw [hget]
        change d.cG.box.vthOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s
            (layerIdx d.j (n - 9 - ((d.j - 1) + (d.j - 1)))) ≤
          relTilt (Readout.stageSetup d.pd d.j).P (x t)
            (layerIdx d.j (n - 9 - ((d.j - 1) + (d.j - 1))))
        refine hV _ ?_ t ht
        rcases Nat.lt_or_ge (n - 9 - ((d.j - 1) + (d.j - 1))) d.j with h3 | h3
        · rw [layerIdx_val h3.le]
          omega
        · omega
  exact key _ hL hn

/-- For an older layer `1 ≤ i ≤ j - 1`, the rate sum `σ_i s_{i+1} + s_i σ_{i-1}` (second term for
`i ≥ 2`) times the time from the landing `tB (i + 1)` to the end of the current horizon is at most
`2 C_T εs`. -/
private theorem v9t_vthOld_span_of (d : LeafData) (hst : GenStanding d)
    (i : Fin (d.j + 1)) (h1 : 1 ≤ i.val) (hi : i ≤ prevIdx d.j) :
    (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) +
        (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0)) *
      ((d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)) + (Readout.stageSetup d.pd d.j).inp.horizon) ≤
      2 * d.W.CT * d.epsS := by
  have hi1 : i.val + 1 ≤ d.j := by
    have : (prevIdx d.j).val = d.j - 1 := rfl
    omega
  have hH : StageAnalysis.HypH (StageAnalysis.HypConsts.ofLetters d.W d.L d.P d.epsS) d.P d.N1 d.k
      d.S (d.j + 1) :=
    hst.hCdef ▸ hst.hH
  have htB : d.S.tB (i.val + 1) = d.S.tIn (i.val + 1 + 1) :=
    (hH.times (i.val + 1) (by omega) (by omega)).2.2.2
  have hel := v9t_sched_elapsed d hst (i.val + 1 + 1) (by omega) (by omega)
  have e : i.val + 1 + 1 - 2 = i.val := by omega
  rw [e] at hel
  rw [htB]
  have hσ : 0 < d.S.sigma i.val := hst.sigma_pos (by omega)
  obtain ⟨hspos, hsle, -⟩ :=
    Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 1) (by omega) (by omega)
  have hCT : 0 ≤ d.W.CT := by change 0 ≤ 2 * d.W.CS; linarith [hst.hW.CS_gt]
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  have hε1 : d.epsS ≤ 1 := by linarith [hst.hsmall.epss_le_half]
  have hA : d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) +
      (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0) ≤
      d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) * (1 + d.epsS) := by
    split_ifs with h3
    · have hstep := v9t_sched_sigma_s_step d hst i.val (by omega) (by omega)
      nlinarith [hstep]
    · nlinarith [mul_nonneg hσ.le hspos.le]
  have hA0 : 0 ≤ d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) +
      (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0) := by
    split_ifs
    · have hσ' : 0 < d.S.sigma (i.val - 1) := hst.sigma_pos (by omega)
      obtain ⟨hs', -, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst i.val
          (by omega) (by omega)
      positivity
    · rw [add_zero]; positivity
  calc _ ≤ (d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) +
          (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0)) *
          (d.W.CT / d.S.sigma i.val) := mul_le_mul_of_nonneg_left hel hA0
    _ ≤ d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) * (1 + d.epsS) *
        (d.W.CT / d.S.sigma i.val) :=
          mul_le_mul_of_nonneg_right hA (div_nonneg hCT hσ.le)
    _ = d.W.CT * (d.S.sTilt d.P d.N1 d.k (i.val + 1) * (1 + d.epsS)) := by grind
    _ ≤ d.W.CT * (d.epsS * 2) := by
          apply mul_le_mul_of_nonneg_left _ hCT
          nlinarith
    _ = 2 * d.W.CT * d.epsS := by ring

/-- For an older layer `1 ≤ i ≤ j - 1`, the recovered lower edge `vthOldLoR s_{i+1}` is at most the
landed floor `varthetaLandLo s_{i+1}`, decayed by
`exp(-(c1 σ_i s_{i+1} + c2 s_i σ_{i-1}) (tIn - tB))` from the landing to the start of the stage and
by `exp(-2 rhoRateAt · horizon)` over the horizon. -/
private theorem v9t_vthOld_lo_of (d : LeafData) (hst : GenStanding d)
    (i : Fin (d.j + 1)) (h1 : 1 ≤ i.val) (hi : i ≤ prevIdx d.j)
    (hs : 0 ≤ d.S.sTilt d.P d.N1 d.k (i.val + 1))
    (hh0 : 0 ≤ (Readout.stageSetup d.pd d.j).inp.horizon) :
    d.cG.box.vthOldLoR * d.S.sTilt d.P d.N1 d.k (i.val + 1) ≤
      d.C.varthetaLandLo * d.S.sTilt d.P d.N1 d.k (i.val + 1) *
        Real.exp (-((d.C.c1 * d.S.sigma i.val * d.S.sTilt d.P d.N1 d.k (i.val + 1) +
          (if 3 ≤
            i.val + 1 then d.C.c2 * d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0)) *
          (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)))) *
        Real.exp
          (-((2 * rhoRateAt d.cG d.pd d.j i) * (Readout.stageSetup d.pd d.j).inp.horizon)) := by
  have hR : d.cG.box.vthOldLoR = d.W.cvth := by rw [hst.hcGeq]; rfl
  have hLand : d.C.varthetaLandLo = 2 / 3 - d.L.kVarthetaLand * d.epsS := by rw [hst.hCdef]; rfl
  have hc1 : d.C.c1 = d.L.kVarthetaRate := by rw [hst.hCdef]; rfl
  have hc2 : d.C.c2 = d.L.kVarthetaRate := by rw [hst.hCdef]; rfl
  rw [hR, hLand, hc1, hc2]
  set s := d.S.sTilt d.P d.N1 d.k (i.val + 1)
  set Aq := d.S.sigma i.val * s +
      (if 3 ≤ i.val + 1 then d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1) else 0) with hAq
  set Δ := d.S.tIn (d.j + 1) - d.S.tB (i.val + 1) with hΔ
  set h := (Readout.stageSetup d.pd d.j).inp.horizon
  set A := Aq * Δ with hA
  set B := 2 * rhoRateAt d.cG d.pd d.j i * h
  have hεs : 0 ≤ d.epsS := hst.hεs.le
  have hkR : 0 ≤ d.L.kVarthetaRate := hst.hL.kVarthetaRate_pos.le
  have hkL : 0 ≤ d.L.kVarthetaLand := hst.hL.kVarthetaLand_pos.le
  have hspan : Aq * (Δ + h) ≤ 2 * d.W.CT * d.epsS := v9t_vthOld_span_of d hst i h1 hi
  have hrate0 : 2 * rhoRateAt d.cG d.pd d.j i ≤ d.L.kVarthetaRate * Aq :=
    v9t_vthOld_rate_of d hst i h1 hi
  have hrate : B ≤ d.L.kVarthetaRate * Aq * h := mul_le_mul_of_nonneg_right hrate0 hh0
  have hwin := hst.hsmall.vartheta_window.1
  have hfloor := hst.hDom.kVarthetaFloor_dom
  have hland := hst.hsmall.vthLand_small
  have hexpo : d.L.kVarthetaRate * A + B ≤ 2 * d.L.kVarthetaRate * d.W.CT * d.epsS := by
    have h2' := mul_le_mul_of_nonneg_left hspan hkR
    linarith
  have hfactor : (d.L.kVarthetaRate * d.S.sigma i.val * s +
        (if 3 ≤
          i.val + 1 then d.L.kVarthetaRate * d.S.sTilt d.P d.N1 d.k i.val * d.S.sigma (i.val - 1)
          else 0)) * (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)) = d.L.kVarthetaRate * A := by grind
  rw [hfactor, mul_assoc, ← Real.exp_add]
  have hexp : 1 - (d.L.kVarthetaRate * A + B) ≤ Real.exp (-(d.L.kVarthetaRate * A) + -B) := by
    have := Real.add_one_le_exp (-(d.L.kVarthetaRate * A) + -B)
    linarith
  have hpos : 0 ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) * s :=
    mul_nonneg (by linarith) hs
  have hmax : d.L.kVarthetaFloor * d.epsS ≤ max d.L.kVarthetaFloor d.L.kVarthetaLand * d.epsS :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hεs
  have hFloorε : (d.L.kVarthetaLand + 2 * d.L.kVarthetaRate * d.W.CT) * d.epsS ≤
      d.L.kVarthetaFloor * d.epsS :=
    mul_le_mul_of_nonneg_right hfloor hεs
  calc d.W.cvth * s ≤
        (2 / 3 - (d.L.kVarthetaLand + 2 * d.L.kVarthetaRate * d.W.CT) * d.epsS) * s := by
        apply mul_le_mul_of_nonneg_right _ hs; linarith
    _ ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) * s * (1 - (d.L.kVarthetaRate * A + B)) := by
        have ha : 0 ≤ d.L.kVarthetaLand * d.epsS := mul_nonneg hkL hεs
        have hCT : 0 ≤ d.W.CT := by
          change 0 ≤ 2 * d.W.CS
          linarith [hst.hW.CS_gt]
        have hY : 0 ≤ 2 * d.L.kVarthetaRate * d.W.CT * d.epsS :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hkR) hCT) hεs
        have h1 : 2 / 3 - (d.L.kVarthetaLand + 2 * d.L.kVarthetaRate * d.W.CT) * d.epsS ≤
            (2 / 3 - d.L.kVarthetaLand * d.epsS) *
              (1 - 2 * d.L.kVarthetaRate * d.W.CT * d.epsS) := by
          nlinarith
        have h2 : (2 / 3 - d.L.kVarthetaLand * d.epsS) *
            (1 - 2 * d.L.kVarthetaRate * d.W.CT * d.epsS) ≤
            (2 / 3 - d.L.kVarthetaLand * d.epsS) * (1 - (d.L.kVarthetaRate * A + B)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        calc _ ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) *
              (1 - 2 * d.L.kVarthetaRate * d.W.CT * d.epsS) * s :=
              mul_le_mul_of_nonneg_right h1 hs
          _ ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) * (1 - (d.L.kVarthetaRate * A + B)) * s :=
              mul_le_mul_of_nonneg_right h2 hs
          _ = _ := by ring
    _ ≤ (2 / 3 - d.L.kVarthetaLand * d.epsS) * s * Real.exp (-(d.L.kVarthetaRate * A) + -B) :=
        mul_le_mul_of_nonneg_left hexp hpos

/-- Along a generic growth run every relative tilt of a layer below the top stays above
`vthOldLoR s_i`. -/
private theorem v9t_vth_lower_all (d : LeafData) (hst : GenStanding d) (hcb : ChartBudget d) {c : ℝ}
    (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x) :
    ∀ i : Fin (d.j + 1), i.val + 1 ≤ d.j → ∀ t ∈ Icc (Readout.stageSetup d.pd d.j).tin c,
      d.cG.box.vthOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).s i ≤
        relTilt (Readout.stageSetup d.pd d.j).P (x t) i := by
  intro i hi t ht
  have hi' : i ≤ prevIdx d.j := Fin.le_def.2 (by change i.val ≤ d.j - 1; omega)
  have hspos' : 0 < (Frozen.ofStage d.cG.cap d.pd d.j).s i :=
    (BoxesGrowth.frozen_pos_of_standing hst d.cG.cap).s_pos i
  have hh : 0 ≤ (Readout.stageSetup d.pd d.j).inp.horizon := by
    have := hc.1.trans hc.2
    have e : (Readout.stageSetup d.pd d.j).thor =
        (Readout.stageSetup d.pd d.j).tin + (Readout.stageSetup d.pd d.j).inp.horizon := rfl
    linarith
  obtain ⟨h0, h1⟩ := v9t_relTilt_x0 d hst
  refine v9t_relTilt_lower_of d hst hcb hc hrun i hi' ?_ ht
  by_cases hi0 : i.val = 0
  · rw [h0 i hi0]
    have hs : (Frozen.ofStage d.cG.cap d.pd d.j).s i = Readout.tiltS d.pd 0 := by
      change Readout.tiltS d.pd i.val = _; rw [hi0]
    rw [hs]
    have hlo : d.cG.box.vthOldLoR * Readout.tiltS d.pd 0 ≤ d.P.sStar :=
      hst.growthFacts.vthOld_one_lo
    have hκ0 : rhoRateAt d.cG d.pd d.j i = 0 := by
      unfold rhoRateAt
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right (fun hk ↦ absurd (Fin.lt_def.1 hk) (by omega))]
    rw [hκ0, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    exact hlo
  · have hw := InitGrowth.vartheta_at_tIn hst.hH (i.val + 1) (by omega) (by omega)
    rw [h1 i hi0] at hw
    have hs : (Frozen.ofStage d.cG.cap d.pd d.j).s i = d.S.sTilt d.P d.N1 d.k (i.val + 1) := by
      change Readout.tiltS d.pd i.val = _
      exact (InitGrowth.readout_sTilt_eq_tiltS d.W d.P d.N1 d.k i.val).symm
    rw [hs]
    have hb := v9t_vthOld_lo_of d hst i (by omega) hi' (by rw [← hs]; exact hspos'.le) hh
    have hsimp : i.val + 1 - 1 = i.val := by omega
    have hsimp2 : i.val + 1 - 2 = i.val - 1 := by omega
    rw [hsimp, hsimp2] at hw
    exact hb.trans (mul_le_mul_of_nonneg_right hw.1 (Real.exp_pos _).le)

/-- The recovered lower edge `OmOldLoR σ_i` of an older vorticity is at most its landed floor minus
the rate times the horizon. -/
private theorem v9t_omOld_lo_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j) :
    d.cG.box.OmOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).sig i ≤
      d.C.OmegaLandLo * (Frozen.ofStage d.cG.cap d.pd d.j).sig i -
        c3_omOldRate d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon := by
  obtain ⟨-, -, hLo, -, -⟩ := v9t_C_letters d hst
  obtain ⟨-, -, -, -, hLoR, -, -⟩ := v9t_box_letters d hst
  have hσe : (Frozen.ofStage d.cG.cap d.pd d.j).sig i = d.S.sigma (i.val + 1) :=
    (v9t_sigma_eq d i).symm
  have hse : Readout.tiltS d.pd (i.val + 1) = d.S.sTilt d.P d.N1 d.k (i.val + 2) :=
    GrowthFactsBRestOfStanding.gfbRest_tiltS_eq_sTilt d (i.val + 1)
  have hrate := v9t_omOldRate_le d hst i hi
  rw [hσe, hse] at hrate
  rw [hLo, hLoR, hσe]
  have hε0 := hst.hεs.le
  have hσ : 0 < d.S.sigma (i.val + 1) := hst.sigma_pos (by omega)
  obtain ⟨hs0, hsε, -⟩ := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sTilt d hst (i.val + 2)
      (by omega) (by omega)
  have hh := v9t_horizon_nonneg d hst
  have hwin := hst.hsmall.omega_window.1
  have hdom := hst.hDom.kOmegaIncr_dom2
  have hkI : 0 ≤ d.L.kOmegaIncr := hst.hL.kOmegaIncr_pos.le
  have hkR : 0 ≤ d.L.kOmRate := hst.hL.kOmRate_pos.le
  have hel := v9t_sched_elapsed d hst (i.val + 3) (by omega) (by omega)
  rw [show i.val + 3 - 2 = i.val + 1 by omega] at hel
  have hmono : d.S.tIn (i.val + 3) ≤ d.S.tIn (d.j + 1) :=
    CloseCarry.tIn_le_tIn hst.hH (i.val + 3) (d.j + 1) (by omega) (by omega) le_rfl
  have hhor : (Readout.stageSetup d.pd d.j).inp.horizon ≤ d.W.CT / d.S.sigma (i.val + 1) := by
    linarith
  have hdrift : c3_omOldRate d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon ≤
      d.L.kOmegaIncr * d.epsS * d.S.sigma (i.val + 1) := by
    have h1 : c3_omOldRate d.cG d.pd d.j i * (Readout.stageSetup d.pd d.j).inp.horizon ≤
        d.L.kOmRate * d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2) *
          (d.W.CT / d.S.sigma (i.val + 1)) :=
      mul_le_mul hrate hhor hh (by positivity)
    have h2 : d.L.kOmRate * d.S.sigma (i.val + 1) ^ 2 * d.S.sTilt d.P d.N1 d.k (i.val + 2) *
        (d.W.CT / d.S.sigma (i.val + 1)) =
        (d.L.kOmRate * d.W.CT) * d.S.sTilt d.P d.N1 d.k (i.val + 2) * d.S.sigma (i.val + 1) := by
      grind
    have h3 : (d.L.kOmRate * d.W.CT) * d.S.sTilt d.P d.N1 d.k (i.val + 2) * d.S.sigma (i.val + 1) ≤
        d.L.kOmegaIncr * d.epsS * d.S.sigma (i.val + 1) := by
      apply mul_le_mul_of_nonneg_right _ hσ.le
      exact mul_le_mul hdom hsε hs0.le hkI
    linarith
  have hmax : (d.L.kOmegaLand + d.L.kOmegaIncr) * d.epsS ≤
      max d.L.kWitness (d.L.kOmegaLand + d.L.kOmegaIncr) * d.epsS :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hε0
  have h1 : d.W.cW ≤ 1 / 3 - (d.L.kOmegaLand + d.L.kOmegaIncr) * d.epsS := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hσ.le
  linarith [h2, hdrift]

/-- For an older layer `1 ≤ i ≤ j - 2`, the recovered lower edge `1 - aOldR` of the gradient ratio
is at most the landed floor `1 - aTolLand` minus the drift `aRate · (tIn - tB)` since landing, times
the decay `exp(-(rhoRateAt + logPRateFine) · horizon)` over the horizon. -/
private theorem v9t_aOld_lo_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j)
    (hi1 : 1 ≤ i.val) :
    1 - d.cG.box.aOldR ≤
      (1 - d.C.aTolLand - d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
        (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1))) *
        Real.exp (-((rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i) *
          (Readout.stageSetup d.pd d.j).inp.horizon)) := by
  obtain ⟨-, -, -, hTol, hRate⟩ := v9t_C_letters d hst
  obtain ⟨-, -, -, -, -, -, hR⟩ := v9t_box_letters d hst
  rw [hTol, hRate (i.val + 1) (by omega), hR]
  have htB : d.S.tB (i.val + 1) = d.S.tIn (i.val + 2) :=
    (hst.hH.times (i.val + 1) (by omega) (by omega)).2.2.2
  rw [htB, show i.val + 1 - 1 = i.val by omega]
  obtain ⟨hu0, hv0, hb⟩ := v9t_aOld_rate_budget d hst i hi hi1
  set u := d.L.kARate * d.S.sTilt d.P d.N1 d.k (i.val + 1) * d.S.sigma i.val *
      (d.S.tIn (d.j + 1) - d.S.tIn (i.val + 2))
  set v := (rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i) *
      (Readout.stageSetup d.pd d.j).inp.horizon
  have hc0 : 0 ≤ d.L.kClock * d.epsS := mul_nonneg hst.hL.kClock_pos.le hst.hεs.le
  have hpos : 0 ≤ 1 - d.L.kClock * d.epsS - u := by
    have hA4 : d.L.kAmpHold * d.epsS ≤ 1 / 4 :=
      hst.hsmall.ampHold_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
    linarith only [hA4, hb, hv0]
  have hexp : 1 - v ≤ Real.exp (-v) := by have := Real.add_one_le_exp (-v); linarith
  have hcv : 0 ≤ (d.L.kClock * d.epsS + u) * v := mul_nonneg (add_nonneg hc0 hu0) hv0
  have hid : (1 - d.L.kClock * d.epsS - u) * (1 - v) =
      1 - d.L.kClock * d.epsS - u - v + (d.L.kClock * d.epsS + u) * v := by ring
  calc 1 - d.L.kAmpHold * d.epsS ≤ 1 - d.L.kClock * d.epsS - u - v := by linarith only [hb, hv0]
    _ ≤ (1 - d.L.kClock * d.epsS - u) * (1 - v) := by rw [hid]; linarith only [hcv]
    _ ≤ (1 - d.L.kClock * d.epsS - u) * Real.exp (-v) := mul_le_mul_of_nonneg_left hexp hpos

/-- The tilt of the first stage is `s_*`. -/
private theorem v9t_sTilt_one (d : LeafData) : d.S.sTilt d.P d.N1 d.k 1 = d.P.sStar := by rfl

/-- For the first layer `i = 0`, given the form of `aRate` at stage 1, the landed floor
`1 - aTolLand - aRate · (tIn - tB)` is nonnegative and the bound of `v9t_aOld_lo_of` holds. -/
private theorem v9t_aOld_lo_one_of (d : LeafData) (hst : GenStanding d) (i : Fin (d.j + 1))
    (hi : i.val + 2 ≤ d.j)
    (h0 : i.val = 0)
    (hRate1 : d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) 1 =
      d.L.kARate * d.S.sTilt d.P d.N1 d.k 1 * d.S.sigma 0 ^ 2 / d.S.sigma 1) :
    0 ≤ 1 - d.C.aTolLand - d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
      (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1)) ∧
    1 - d.cG.box.aOldR ≤
      (1 - d.C.aTolLand - d.C.aRate d.S.sigma (d.S.sTilt d.P d.N1 d.k) (i.val + 1) *
        (d.S.tIn (d.j + 1) - d.S.tB (i.val + 1))) *
        Real.exp (-((rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i) *
          (Readout.stageSetup d.pd d.j).inp.horizon)) := by
  obtain ⟨-, -, -, hTol, -⟩ := v9t_C_letters d hst
  obtain ⟨-, -, -, -, -, -, hR⟩ := v9t_box_letters d hst
  have hj := hst.one_le
  have htB : d.S.tB (i.val + 1) = d.S.tIn (i.val + 2) :=
    (hst.hH.times (i.val + 1) (by omega) (by omega)).2.2.2
  rw [hTol, hR, htB, h0, zero_add, hRate1]
  have hε0 := hst.hεs.le
  have hσ : 0 < d.S.sigma 0 := hst.sigma_pos (i := 0) (by omega)
  have hσ' : 0 < d.S.sigma 1 := hst.sigma_pos (i := 1) (by omega)
  have hs1 : d.S.sTilt d.P d.N1 d.k 1 = d.P.sStar := v9t_sTilt_one d
  have hsStar0 := hst.hP.sStar_pos
  have hsStar1 := hst.hP.sStar_lt_one
  have hsep := Leaves.SteerOlderLayersUpperStatement.v9t_sched_sigma_sep d hst 1
      (by omega) (by omega)
  rw [Nat.sub_self] at hsep
  have hel := v9t_sched_elapsed d hst 2 (by omega) (by omega)
  rw [show (2 : ℕ) - 2 = 0 by omega, le_div_iff₀ hσ] at hel
  have hh := v9t_horizon_nonneg d hst
  have hrho0 : rhoRateAt d.cG d.pd d.j i = 0 := by
    unfold rhoRateAt
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right (fun hk ↦ absurd (Fin.lt_def.1 hk) (by omega))]
  have hlogP := v9t_logPRateFine_le d hst i hi
  rw [h0, zero_add] at hlogP
  have hdomA := hst.hDom.kARate_dom
  have hdomH := hst.hDom.kAmpHold_dom2
  have hkC : 0 ≤ d.L.kClock := hst.hL.kClock_pos.le
  have hkR : 0 ≤ d.L.kRhoRate := hst.hL.kRhoRate_pos.le
  have hkL : 0 ≤ d.L.kLogPRate := hst.hL.kLogPRate_pos.le
  have hkA : 0 ≤ d.L.kARate := by linarith
  have hs0 : 0 < d.S.sTilt d.P d.N1 d.k 1 := by rw [hs1]; exact hsStar0
  have hsle : d.S.sTilt d.P d.N1 d.k 1 ≤ 1 := by rw [hs1]; exact hsStar1.le
  set σ := d.S.sigma 0
  set σ' := d.S.sigma 1
  set s := d.S.sTilt d.P d.N1 d.k 1
  set Δ := d.S.tIn (d.j + 1) - d.S.tIn (0 + 2) with hΔdef
  set h := (Readout.stageSetup d.pd d.j).inp.horizon
  set D := rhoRateAt d.cG d.pd d.j i + v9tLogPRateFine d.cG d.pd d.j i with hD
  set B := s * σ ^ 2 / σ' with hB
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by rw [hD]; exact v9t_rate_nonneg d hst i hi
  have hBeq : σ ^ 2 * s / σ' = B := by rw [hB]; ring
  have hDle : D ≤ d.L.kLogPRate * B := by rw [hD, hrho0, zero_add, ← hBeq]; exact hlogP
  have hΔ0 : 0 ≤ Δ := by
    have := CloseCarry.tIn_le_tIn hst.hH (0 + 2) (d.j + 1) (by omega) (by omega) le_rfl
    rw [hΔdef]; linarith
  have hΔh : 0 ≤ Δ + h := add_nonneg hΔ0 hh
  have hel' : σ * (Δ + h) ≤ d.W.CT := by rw [mul_comm]; simpa using hel
  have hspan : B * (Δ + h) ≤ d.epsS * d.W.CT := by
    have h1 : B * (Δ + h) = (s * (σ / σ')) * (σ * (Δ + h)) := by rw [hB]; field_simp
    rw [h1]
    have hratio : σ / σ' ≤ d.epsS := by rw [div_le_iff₀ hσ']; exact hsep
    have h2 : s * (σ / σ') ≤ d.epsS := by
      calc s * (σ / σ') ≤ 1 * (σ / σ') := mul_le_mul_of_nonneg_right hsle (by positivity)
        _ ≤ d.epsS := by rw [one_mul]; exact hratio
    exact mul_le_mul h2 hel' (mul_nonneg hσ.le hΔh) hε0
  set u := d.L.kARate * B * Δ with hu
  set v := D * h with hv
  set K := d.L.kARate * d.W.CT * d.epsS with hK
  have hv0 : 0 ≤ v := mul_nonneg hD0 hh
  have hu0 : 0 ≤ u := by rw [hu]; exact mul_nonneg (mul_nonneg hkA hB0) hΔ0
  have hBh : 0 ≤ B * h := mul_nonneg hB0 hh
  have huv : u + 2 * v ≤ K := by
    have h1a : D * h ≤ d.L.kLogPRate * B * h := mul_le_mul_of_nonneg_right hDle hh
    have h1b : 2 * d.L.kLogPRate * (B * h) ≤ d.L.kARate * (B * h) :=
      mul_le_mul_of_nonneg_right (by linarith) hBh
    have h3 : d.L.kARate * (B * (Δ + h)) ≤ d.L.kARate * (d.epsS * d.W.CT) :=
      mul_le_mul_of_nonneg_left hspan hkA
    linarith
  have hKle : K + d.L.kClock * d.epsS ≤ d.L.kAmpHold * d.epsS := by
    have := mul_le_mul_of_nonneg_right hdomH hε0
    rw [hK]; linarith
  have hc0 : 0 ≤ d.L.kClock * d.epsS := mul_nonneg hkC hε0
  have hA4 : d.L.kAmpHold * d.epsS ≤ 1 / 4 :=
    hst.hsmall.ampHold_eps.trans (hst.hεle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hpos : 0 ≤ 1 - d.L.kClock * d.epsS - u := by linarith
  have e1 : d.L.kARate * s * σ ^ 2 / σ' * Δ = u := by rw [hu, hB]; ring
  rw [e1]
  refine ⟨hpos, ?_⟩
  have hexp : 1 - v ≤ Real.exp (-v) := by have := Real.add_one_le_exp (-v); linarith
  have e : -(D * h) = -v := by rw [hv]
  rw [e]
  have hcv : 0 ≤ (d.L.kClock * d.epsS + u) * v := mul_nonneg (add_nonneg hc0 hu0) hv0
  have hid : (1 - d.L.kClock * d.epsS - u) * (1 - v) =
      1 - d.L.kClock * d.epsS - u - v + (d.L.kClock * d.epsS + u) * v := by ring
  calc 1 - d.L.kAmpHold * d.epsS ≤ 1 - d.L.kClock * d.epsS - u - v := by linarith
    _ ≤ (1 - d.L.kClock * d.epsS - u) * (1 - v) := by rw [hid]; linarith
    _ ≤ (1 - d.L.kClock * d.epsS - u) * Real.exp (-v) := mul_le_mul_of_nonneg_left hexp hpos

/-- Along a generic growth run the vorticity of an older layer stays above `OmOldLoR σ` and its
gradient ratio above `1 - aOldR`. -/
private theorem v9t_omA_lower_of (d : LeafData) (hst : GenStanding d)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    (k : Fin (d.j + 1)) (hk : k.val + 2 ≤ d.j)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    d.cG.box.OmOldLoR * (Frozen.ofStage d.cG.cap d.pd d.j).sig k ≤ (x t).Omega k ∧
      1 - d.cG.box.aOldR ≤ ampRatio (Readout.stageSetup d.pd d.j).P
        (Frozen.ofStage d.cG.cap d.pd d.j).sig (x t) k :=
  ⟨(v9t_omegaOld_window_of d hst hc hrun k hk
    (v9t_omOld_anchor_of d hst k hk)
      (v9t_omOld_lo_of d hst k hk) le_rfl ht).1,
    (v9t_aratioOld_window_of d hst hc hrun k hk (v9t_nlay_pos d hst k) (v9t_aOldA_lt_one d hst)
      (v9t_rate_nonneg d hst k hk) (fun _ ht ↦
        rhoDriftAt_abs_le_of d hst (RecoverGTop.chartBudgetG_of_standing d hst) hrun k
        (by simp [Fin.le_def, prevIdx]; omega) ht)
      (fun _ ht ↦ v9t_logP_drift_of d hst hrun k hk ht)
      (v9t_aOld_anchor_of d hst k hk)
      (if h0 : k.val = 0 then (v9t_aOld_lo_one_of d hst k hk h0 (v9t_aRate_one d hst)).1
        else (v9t_aOld_budget_of d hst k hk (Nat.one_le_iff_ne_zero.mpr h0)).1)
      (if h0 : k.val = 0 then (v9t_aOld_lo_one_of d hst k hk h0 (v9t_aRate_one d hst)).2
        else v9t_aOld_lo_of d hst k hk (Nat.one_le_iff_ne_zero.mpr h0))
      le_rfl ht).1⟩

/-- The lower recovery of every growth box `n ≥ 9` along a generic growth run. -/
private theorem v9t_main (d : LeafData) (hst : GenStanding d) {n : ℕ} (h9 : 9 ≤ n)
    (hn : n < ((recordOf d).growth d.pd d.j).length)
    {c : ℝ} (hc : c ∈ Icc (Readout.stageSetup d.pd d.j).tin (Readout.stageSetup d.pd d.j).thor)
    {x : ℝ → StageState (d.j + 1)} (hrun : GenGrowthRun d c x)
    {t : ℝ} (ht : t ∈ Icc (Readout.stageSetup d.pd d.j).tin c) :
    (((recordOf d).growth d.pd d.j).get ⟨n, hn⟩).lo' ≤
      (((recordOf d).growth d.pd d.j).get ⟨n, hn⟩).f (x t) :=
  v9t_tail_lower_dispatch d hst.one_le
    (fun k hk _ hs ↦ (v9t_omA_lower_of d hst hc hrun k hk hs).1)
    (fun k hk _ hs ↦ (v9t_omA_lower_of d hst hc hrun k hk hs).2)
    (v9t_vth_lower_all d hst (RecoverGTop.chartBudgetG_of_standing d hst) hc hrun) n h9 hn ht

end GrowthOlderLayersLowerStatement

open Skeleton.StageAux Protocol in
/-- For every growth box index `n ≥ 9` and every generic stage, a growth-phase solution in the
assumed bands keeps the observable `n` above its recovered lower edge. -/
theorem GrowthOlderLayersLowerStatement.proof : GrowthOlderLayersLowerStatement := by
  intro n h9 d hst hn c hc x hx hx0 hass t ht
  exact Leaves.GrowthOlderLayersLowerStatement.v9t_main d hst h9 hn hc ⟨hx, hx0, hass⟩ ht

end Leaves
end AffineCore
