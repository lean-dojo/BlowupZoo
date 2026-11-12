/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.StageStep.WindowKit
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.Window.Kinematics
public import BoussinesqBlowup.Original.Fan.GapPerturbed
public import BoussinesqBlowup.Original.TowerEstimates.Reduced

/-!
# The free window and the gain of the child

Bounds from below the growth of the child on the free window, before its manoeuvre starts. The
normalised child tilt `childZ` is swept from `-1` to `1` by the shear of the older layers at a rate
within `1%` of the older vorticity (`child_sweep_band`). Meanwhile the coefficients of the child's
amplitude system stay within a fraction of a percent of `sigmaFlat k` (`child_coeff_band`). The
abstract comparison `window_gain_lower_of_bands` then gives the gain
`log growth ≥ 0.634 rho k^(1/2)` at the start of the manoeuvre (`window_gain_lower`), and
`window_gain_lower_parked` carries it to the parking time. This is the growth bound of Theorem H in
chapter 09. The tilt `childZ` and the kinematics of the parked parent and the free child are in
`BoussinesqBlowup.StageStep.Window.Kinematics`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- At each time of the free window the parent is vertical and parked, the child's wave vector
points to the right, and `childZ` equals the child's slope. -/
private theorem child_sweep_band_aux_window {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j))
    (t : ℝ) (ht : t ∈ Icc (T.t k) (T'.manStart (k + 1))) :
    T'.tauTilt k t = 0 ∧ T'.Omega k t = 0 ∧
    T'.xiN k t = (T'.xiN k t 1) • e 1 ∧ 0 < T'.xiN k t 1 ∧ 0 < T'.xiN (k + 1) t 0 ∧
    T'.childZ k t = T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0 ∧
    (T'.bg (k + 1) (T'.t (k + 1))).D t = T'.Dlt k t + fderiv ℝ (T'.uL k t) 0 ∧
    (T'.bg k (T'.manStart (k + 1))).D t = T'.Dlt k t ∧
    ‖fderiv ℝ (T'.uL k t) 0‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k ∧
    ‖T'.Dlt k t - TowerEstimates.TowerData.DM T' k t‖ ≤ ∑ i ∈ Finset.range k,
      T'.epsJ Cε i * T'.sigmaFlat i ∧
    (|T'.Omega (k - 1) t| ≤ 2.64 * T'.sigmaFlat (k - 1) ∧
      2.1199 * T'.sigmaFlat (k - 1) ≤ T'.Omega (k - 1) t) ∧
    (∀ i, i + 2 ≤ k → |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i) ∧
    (0 ≤ T'.tauTilt (k - 1) t ∧ T'.tauTilt (k - 1) t ≤ 0.00312) ∧
    ((unitVec (T'.xi (k - 1) t)) 1 = Real.cos (T'.tauTilt (k - 1) t) ∧
      (unitVec (T'.xi (k - 1) t)) 0 = -Real.sin (T'.tauTilt (k - 1) t)) ∧
    (t < T'.manStart (k + 1) → T'.childZ k t < 1) ∧ T'.childZ k (T.t k) = -1 := by
  obtain ⟨hκ, htk, _, htD1, _, _, _, hlay, _, _, hψk, hψ0, _, _, _⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hSR := hS.1
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := by
    intro i j hij hjk
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk)
      (show j ∈ {l : ℕ | l ≤ k} from show j ≤ k from hjk) hij
  obtain ⟨hSCt, hSDt, _, -, hSJt⟩ := hcond t ht
  obtain ⟨hτ0, -, hΩ0, -⟩ := lever_shear_zero_on_window Cg Cε T k hk hS βnext c T' hrun hcond t ht
  have hAk := (hSCt.2.2.2.2.1 t ⟨ht.1, le_rfl⟩).1
  have hxi_ne : T'.xiN k t ≠ 0 := by
    intro hzero
    have h2 : T'.Agrad k t = 0 := by
      unfold TowerData.Agrad TowerData.xi; rw [hzero, smul_zero, norm_zero, mul_zero]
    rw [h2, zero_div] at hAk
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  obtain ⟨hx0, hy⟩ := WindowKit.child_sweep_band_aux_vertical (T'.xiN k t) hxi_ne hτ0
  have hvert : T'.xiN k t = (T'.xiN k t 1) • e 1 := by ext i; fin_cases i <;> simp [e, hx0]
  have hξ0 : 0 < T'.xiN (k + 1) t 0 := by
    have h := hSDt.2.2.2.1
    rw [hvert, inner_smul_right, (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).1] at h
    rcases lt_trichotomy (T'.xiN (k + 1) t 0) 0 with hneg | hzero | hpos
    · exfalso; have := mul_neg_of_pos_of_neg hy hneg; linarith
    · exfalso; rw [hzero, mul_zero] at h; exact lt_irrefl _ h
    · exact hpos
  have hz := child_sweep_band_aux_childZ T' k t _ hy hvert hψ0.ne'
  have hdiffu : ∀ i ≤ k, DifferentiableAt ℝ (T'.uL i t) 0 := fun i hi ↦ (hSJt i hi).diffu
  obtain ⟨hsplit, hDk⟩ := WindowKit.child_sweep_band_aux_D_split T' k (T'.t (k + 1))
      (T'.manStart (k + 1)) t
    (ht.2.trans htD1.le) ht.2 hdiffu
  rw [hDk] at hsplit
  have hEk : ‖fderiv ℝ (T'.uL k t) 0‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k := by
    have h := (hSJt k le_rfl).vel
    rw [hΩ0, zero_smul, sub_zero] at h; exact h
  have hErr :=
    (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) k t
      (fun i' hi' ↦ hSJt i' hi'.le)).1
  have hWB : T'.WindowsBcore (k - 1) (T'.tIn (k - 1)) t := hSCt.2.1 (k - 1) (by omega)
  have htIn_le : T'.tIn (k - 1) ≤ T'.t k := by
    change T'.t (k - 1 - 1) ≤ T'.t k; exact hmono _ _ (by omega) le_rfl
  have htk_le : T'.t k ≤ t := by rw [htk]; exact ht.1
  have hclock : T'.clock (k - 1) t ∈ Icc (2.12 : ℝ) 2.467 := by
    have := hWB.clock t ⟨htIn_le.trans htk_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
    exact this
  have hgradk : Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad (k - 1) (T'.t (k - 1 + 1)) / T'.Aflat (k - 1) ∧
      T'.Agrad (k - 1) (T'.t (k - 1 + 1)) / T'.Aflat (k - 1) ≤ Real.exp 0.123 := by
    rw [hk1]
    exact hWB.grad (T'.t k) ⟨htIn_le, htk_le⟩ (hmono _ _ (by omega) le_rfl)
  have hΩlever := WindowKit.child_sweep_band_aux_Omega T' hκ (k - 1) t
      (hlay (k - 1) (by omega)).1 hclock hgradk
  have hΩold : ∀ i, i + 2 ≤ k → |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i := by
    intro i hi
    have hW := (hSCt.1 i hi).toWindowsBcore
    have hti1 : T'.t (i + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
    have htIni : T'.tIn i ≤ T'.t (i + 1) := by
      change T'.t (i - 1) ≤ _; exact hmono _ _ (by omega) (by omega)
    exact (WindowKit.child_sweep_band_aux_Omega T' hκ i t (hlay i (by omega)).1
      (hW.clock t ⟨htIni.trans hti1, le_rfl⟩ hti1)
      (hW.grad (T'.t (i + 1)) ⟨htIni, hti1⟩ (hmono _ _ (by omega) (by omega)))).1
  have hδ : T'.delta (k - 1) t = T'.tauTilt (k - 1) t := by
    have := WindowKit.child_sweep_band_aux_delta T' (k - 1) t _ hy (by rw [hk1]; exact hvert)
    exact this
  have hτ : 0 ≤ T'.tauTilt (k - 1) t ∧ T'.tauTilt (k - 1) t ≤ 0.00312 := by
    have ha := hWB.angle t ⟨htIn_le.trans htk_le, le_rfl⟩ (by rw [hk1]; exact htk_le)
    rw [hk1, hδ] at ha
    obtain ⟨h1, h2⟩ := ha
    constructor
    · nlinarith [hψk.1]
    · nlinarith [hψk.1, hψk.2]
  have hxik_ne : T'.xi (k - 1) t ≠ 0 := by
    intro hzero
    have h1 :=
      (hWB.grad t ⟨htIn_le.trans htk_le, le_rfl⟩ ((hmono _ _ (by omega) le_rfl).trans htk_le)).1
    have h2 : T'.Agrad (k - 1) t = 0 := by unfold TowerData.Agrad; rw [hzero, norm_zero, mul_zero]
    rw [h2, zero_div] at h1
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  have hunit : ‖unitVec (T'.xi (k - 1) t)‖ = 1 := by
    unfold unitVec
    rw [norm_smul, one_div, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxik_ne)]
  have htrig := WindowKit.child_sweep_band_aux_trig (unitVec (T'.xi (k - 1) t)) hunit
  have harg : Complex.arg ((⟨(unitVec (T'.xi (k - 1) t)) 0, (unitVec (T'.xi (k - 1) t)) 1⟩ : ℂ) *
      (starRingEnd ℂ) Complex.I) = T'.tauTilt (k - 1) t := by
    have hN : 0 < T'.N (k - 1) := by
      unfold TowerData.N
      split_ifs with h0
      · rw [hrun.agrees.base]; exact T.base.N0_pos
      · exact Real.exp_pos _
    have hc : 0 < T'.N (k - 1) / ‖T'.xi (k - 1) t‖ := div_pos hN (norm_pos_iff.2 hxik_ne)
    have hv : unitVec (T'.xi (k - 1) t) =
        (T'.N (k - 1) / ‖T'.xi (k - 1) t‖) • T'.xiN (k - 1) t := by
      unfold unitVec TowerData.xi; rw [smul_smul]; congr 1; field_simp
    unfold TowerData.tauTilt TowerData.zc
    rw [hv]
    have hce : (⟨((T'.N (k - 1) / ‖T'.xi (k - 1) t‖) • T'.xiN (k - 1) t) 0,
        ((T'.N (k - 1) / ‖T'.xi (k - 1) t‖) • T'.xiN (k - 1) t) 1⟩ : ℂ) =
        ((T'.N (k - 1) / ‖T'.xi (k - 1) t‖ : ℝ) : ℂ) *
          (⟨T'.xiN (k - 1) t 0, T'.xiN (k - 1) t 1⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [hce, mul_assoc]
    exact Complex.arg_real_mul _ hc
  rw [harg] at htrig
  have hz1 : t < T'.manStart (k + 1) → T'.childZ k t < 1 := by
    intro hlt
    have h := hrun.slope_first hk t ⟨ht.1, hlt⟩
    have hX : TowerData.entryXOf (k + 1) = 1 := by
      unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
    rw [hX, one_mul] at h
    unfold TowerData.childZ
    rwa [div_lt_one hψ0]
  have hz0 : T'.childZ k (T.t k) = -1 := by
    have h := hrun.slope_in
    have hX : TowerData.entryXOf (k + 1) = 1 := by
      unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
    rw [hX, one_mul] at h
    unfold TowerData.childZ; rw [h, neg_div, div_self hψ0.ne']
  exact ⟨hτ0, hΩ0, hvert, hy, hξ0, hz, hsplit, hDk, hEk, hErr, hΩlever, hΩold, hτ, htrig, hz1, hz0⟩

set_option maxHeartbeats 400000 in
-- 212533 heartbeats: 3 `positivity`, 3 `linarith`, 1 `nlinarith`; 104-line proof, 19-line statement
/-- The rate of change of the child's slope at a time of the free window is the older shear times a
bracket within `0.63%` of `1`, plus a remainder at most `1e-4 sigmaFlat (k - 1)`, when
`|childZ| ≤ Z`. -/
private theorem child_sweep_band_aux_core {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j))
    (t : ℝ) (ht : t ∈ Ioo (T.t k) (T'.manStart (k + 1))) (Z : ℝ) (hZ1 : 1 ≤ Z)
    (hzZ : |T'.childZ k t| ≤ Z) :
    ∃ br R : ℝ,
      ((-(ContinuousLinearMap.adjoint ((T'.bg (k + 1) (T'.t (k + 1))).D t) (T'.xiN (k + 1) t))) 1 *
        T'.xiN (k + 1) t 0 - T'.xiN (k + 1) t 1 *
        (-(ContinuousLinearMap.adjoint ((T'.bg (k + 1) (T'.t (k + 1))).D t) (T'.xiN (k + 1) t)))
        0) / (T'.xiN (k + 1) t 0) ^ 2 =
        T'.Omega (k - 1) t * br + R ∧
      1 - 2 * (0.00312 : ℝ) ^ 2 - 2 * 0.00312 * Z ≤ br ∧ br ≤ 1 + 2 * 0.00312 ∧
      |R| ≤ ((1 + Z) * 2.904e-5 + (2 + 2 * Z) * 2.71e-8 + (1 + Z) ^ 2 * 1e-5) *
          T'.sigmaFlat (k - 1) ∧
      2.1199 * T'.sigmaFlat (k - 1) ≤ T'.Omega (k - 1) t ∧ 0 ≤ T'.sigmaFlat (k - 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, hsumσ, hεk, hψk, _, hσpos, hεold, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have htI : t ∈ Icc (T.t k) (T'.manStart (k + 1)) := Ioo_subset_Icc_self ht
  obtain ⟨-, -, hvert, hy, hξ0, hz, hsplit, _, hEk, hErr, ⟨-, hΩlo⟩, hΩold,
      hτ, ⟨hv1, hv0⟩, hz1, -⟩ :=
    child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun hcond habs10 t htI
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hhold :=
    (WindowKit.child_sweep_band_aux_hold T' k (T.t k) (T'.manStart (k + 1)) t
        (hrun.window_law t htI) ht
    _ hy.ne' hvert).1
  have hZ0 : 0 ≤ Z := le_trans zero_le_one hZ1
  have hσ0 : 0 ≤ T'.sigmaFlat (k - 1) := hσpos.le
  obtain ⟨hm11, -, hm01, hm00, hm10⟩ := WindowKit.child_sweep_band_aux_DM_entries T' k t
  have hDc : (T'.bg (k + 1) (T'.t (k + 1))).D t =
      TowerEstimates.TowerData.DM T' k t + (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) +
        fderiv ℝ (T'.uL k t) 0 := by
    cas
  have hhold' :
      ((TowerEstimates.TowerData.DM T' k t +
        (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t)) (e 0)) 1 = 0 := by
    cas
  obtain ⟨Rest, hq, hRest⟩ :=
    WindowKit.child_sweep_band_aux_abstract _ _ _ _ (T'.xiN (k + 1) t) (T'.childZ k t) Z
    (deriv T'.ψ t) _ _ _ _ _ hDc hhold' hz.symm hξ0.ne' hm11 hm01 hm00 hm10 hErr hEk hzZ hZ0
  have hmain : (∑ i' ∈ Finset.range k, T'.Omega i' t * (unitVec (T'.xi i' t)) 1 ^ 2) -
      (∑ i' ∈ Finset.range k, T'.Omega i' t * (unitVec (T'.xi i' t)) 0 ^ 2) -
      2 * T'.childZ k t * (∑ i' ∈ Finset.range k,
        T'.Omega i' t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)) =
      ∑ i' ∈ Finset.range k, T'.Omega i' t *
        ((unitVec (T'.xi i' t)) 1 ^ 2 - (unitVec (T'.xi i' t)) 0 ^ 2 -
        2 * T'.childZ k t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  have hsplit_sum : ∀ f : ℕ → ℝ, ∑ i' ∈ Finset.range k, f i' = (∑ i' ∈ Finset.range (k - 1), f i') +
      f (k - 1) := by
    intro f
    conv_lhs => rw [← hk1]
    exact Finset.sum_range_succ _ _
  have hErsum : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i' ≤
      2.71e-8 * T'.sigmaFlat (k - 1) := by
    have h1 : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i' ≤
        ∑ i' ∈ Finset.range k, 2.7e-8 * T'.sigmaFlat i' :=
      Finset.sum_le_sum fun i' hi' ↦
        mul_le_mul_of_nonneg_right (hεold i' (Finset.mem_range.1 hi')).2
        (Real.sqrt_nonneg _)
    calc ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i'
        ≤ ∑ i' ∈ Finset.range k, 2.7e-8 * T'.sigmaFlat i' := h1
      _ = 2.7e-8 * ((∑ i' ∈ Finset.range (k - 1), T'.sigmaFlat i') + T'.sigmaFlat (k - 1)) := by
          rw [← Finset.mul_sum, hsplit_sum]
      _ ≤ 2.7e-8 * (1.1e-5 * T'.sigmaFlat (k - 1) + T'.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsumσ le_rfl) (by norm_num)
      _ ≤ 2.71e-8 * T'.sigmaFlat (k - 1) := by linarith
  have hdeep : |∑ i' ∈ Finset.range (k - 1), T'.Omega i' t * ((unitVec (T'.xi i' t)) 1 ^ 2 -
      (unitVec (T'.xi i' t)) 0 ^ 2 - 2 * T'.childZ k t *
        ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1))| ≤
      (1 + Z) * 2.904e-5 * T'.sigmaFlat (k - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i' ∈ Finset.range (k - 1), |T'.Omega i' t * ((unitVec (T'.xi i' t)) 1 ^ 2 -
        (unitVec (T'.xi i' t)) 0 ^ 2 - 2 * T'.childZ k t *
          ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1))| ≤
        2.64 * (1 + Z) * T'.sigmaFlat i' := by
      intro i' hi'
      have hi2 : i' + 2 ≤ k := by have := Finset.mem_range.1 hi'; omega
      rw [abs_mul]
      calc |T'.Omega i' t| * _ ≤ (2.64 * T'.sigmaFlat i') * (1 + Z) :=
            mul_le_mul (hΩold i' hi2) (WindowKit.child_sweep_band_aux_brbound _ _ _ Z
              (WindowKit.child_sweep_band_aux_unit_le _) hzZ) (abs_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _ : 0 ≤ T'.sigmaFlat i'))
        _ = 2.64 * (1 + Z) * T'.sigmaFlat i' := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    calc 2.64 * (1 + Z) * ∑ i' ∈ Finset.range (k - 1), T'.sigmaFlat i'
        ≤ 2.64 * (1 + Z) * (1.1e-5 * T'.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left hsumσ (by positivity)
      _ = (1 + Z) * 2.904e-5 * T'.sigmaFlat (k - 1) := by ring
  have hzle1 : T'.childZ k t ≤ 1 := (hz1 ht.2).le
  have hzge : -Z ≤ T'.childZ k t := by have := (abs_le.1 hzZ).1; linarith
  obtain ⟨hbr1, hbr2⟩ := WindowKit.child_sweep_band_aux_bracket (T'.tauTilt (k - 1) t)
      (T'.childZ k t) Z _ _ hτ.1 hτ.2 hZ0
    hzge hzle1 hv1 hv0
  refine ⟨(unitVec (T'.xi (k - 1) t)) 1 ^ 2 - (unitVec (T'.xi (k - 1) t)) 0 ^ 2 -
      2 * T'.childZ k t * ((unitVec (T'.xi (k - 1) t)) 0 * (unitVec (T'.xi (k - 1) t)) 1),
    (∑ i' ∈ Finset.range (k - 1), T'.Omega i' t * ((unitVec (T'.xi i' t)) 1 ^ 2 -
      (unitVec (T'.xi i' t)) 0 ^ 2 - 2 * T'.childZ k t *
        ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1))) + Rest,
    ?_, ?_, ?_, ?_, hΩlo, hσ0⟩
  · rw [hq, hmain, hsplit_sum]; ring
  · refine le_trans ?_ hbr1
    nlinarith [hτ.1, hτ.2, hZ0, mul_nonneg hτ.1 hZ0]
  · refine hbr2.trans ?_
    linarith [hτ.2]
  · refine (abs_add_le _ _).trans ?_
    have h2 : |Rest| ≤ (2 + 2 * Z) * (2.71e-8 * T'.sigmaFlat (k - 1)) + (1 + 2 * Z + Z ^ 2) *
        (1e-5 * T'.sigmaFlat (k - 1)) :=
      hRest.trans (add_le_add (mul_le_mul_of_nonneg_left hErsum (by positivity))
        (mul_le_mul_of_nonneg_left hεk (by positivity)))
    calc _ ≤ (1 + Z) * 2.904e-5 * T'.sigmaFlat (k - 1) +
          ((2 + 2 * Z) * (2.71e-8 * T'.sigmaFlat (k - 1)) + (1 + 2 * Z + Z ^ 2) *
            (1e-5 * T'.sigmaFlat (k - 1))) :=
          add_le_add hdeep h2
      _ = ((1 + Z) * 2.904e-5 + (2 + 2 * Z) * 2.71e-8 + (1 + Z) ^ 2 * 1e-5) *
          T'.sigmaFlat (k - 1) := by ring

/-- On the free window `childZ` is continuous and its derivative lies between `0.99` and `1.01`
times the vorticity of layer `k - 1`. -/
private theorem child_sweep_band {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (hwf : (T'.bg (k + 1) (T'.t (k + 1))).WellFormed)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    ContinuousOn (T'.childZ k) (Icc (T.t k) (T'.manStart (k + 1))) ∧
    ∃ ζ : ℝ → ℝ, (∀ t' ∈ Ioo (T.t k) (T'.manStart (k + 1)), HasDerivAt (T'.childZ k) (ζ t') t') ∧
      ∀ t' ∈ Ioo (T.t k) (T'.manStart (k + 1)),
        0.99 * T'.Omega (k - 1) t' ≤ ζ t' ∧ ζ t' ≤ 1.01 * T'.Omega (k - 1) t' := by
  obtain ⟨_, _, ht0D, htD1, htInk1, _, _, _, -, -, hψk, _, hσpos, -, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hwin := fun t ht ↦ child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun
      hcond habs10 t ht
  have hξ0pos : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), 0 < T'.xiN (k + 1) t 0 :=
    fun t ht ↦ (hwin t ht).2.2.2.2.1
  have hz : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)),
      T'.childZ k t = T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0 := fun t ht ↦ (hwin t ht).2.2.2.2.2.1
  obtain ⟨R, hR⟩ := hrun.kin (k + 1) (by omega) le_rfl
  obtain ⟨hξd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega)
      (T'.t (k + 1)) R hR hwf
  rw [htInk1] at hξd
  have hξc : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) (T'.manStart (k + 1))) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans htD1.le⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl htD1.le)
  have hzc : ContinuousOn (T'.childZ k) (Icc (T.t k) (T'.manStart (k + 1))) := by
    refine ContinuousOn.congr (f := fun t ↦ T'.xiN (k + 1) t 1 / T'.xiN (k + 1) t 0) ?_
        (fun t ht ↦ hz t ht)
    refine ContinuousOn.div ?_ ?_ (fun t ht ↦ (hξ0pos t ht).ne')
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn hξc
    · exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).continuous).comp_continuousOn hξc
  refine ⟨hzc, ?_⟩
  set Dc : ℝ → (R2 →L[ℝ] R2) := fun t ↦ (T'.bg (k + 1) (T'.t (k + 1))).D t
  set ξ : ℝ → R2 := T'.xiN (k + 1)
  set ζ : ℝ → ℝ := fun t ↦
    ((-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 1 * ξ t 0 -
      ξ t 1 * (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) 0) /
      (ξ t 0) ^ 2
  have hξat : ∀ t ∈ Ioo (T.t k) (T'.manStart (k + 1)),
      HasDerivAt ξ (-(ContinuousLinearMap.adjoint (Dc t) (ξ t))) t := by
    intro t ht
    exact (hξd t ⟨ht.1.le, ht.2.le.trans htD1.le⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans htD1))
  have hcoord : ∀ {u : ℝ → R2} {u' : R2} {x : ℝ} (_ : HasDerivAt u u' x) (i : Fin 2),
      HasDerivAt (fun τ ↦ u τ i) (u' i) x := fun hu i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivAt _ hu
  have hζd : ∀ t ∈ Ioo (T.t k) (T'.manStart (k + 1)), HasDerivAt (T'.childZ k) (ζ t) t := by
    intro t ht
    have h1 := hcoord (hξat t ht) 1
    have h0 := hcoord (hξat t ht) 0
    have hq := h1.div h0 (hξ0pos t (Ioo_subset_Icc_self ht)).ne'
    have hev : T'.childZ k =ᶠ[nhds t] ((fun τ ↦ ξ τ 1) / fun τ ↦ ξ τ 0) := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      change _ = ξ s 1 / ξ s 0
      exact hz s hs
    exact hq.congr_of_eventuallyEq hev
  refine ⟨ζ, hζd, ?_⟩
  have hcore := fun t ht Z hZ1 hzZ ↦
      child_sweep_band_aux_core Cg Cε T k hk hS βnext c T' hrun hcond habs10 t ht Z hZ1 hzZ
  have hz0 : T'.childZ k (T.t k) = -1 :=
    (hwin (T.t k) ⟨le_rfl, ht0D.le⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hzm1 : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), -1 - T'.childZ k t ≤ 0 := by
    refine Kit.scalar_comparison_barrier_aux (P := fun s ↦ -1 - T'.childZ k s)
      (P' := fun s ↦ -ζ s) (ε := 1) one_pos (continuousOn_const.sub hzc)
        (by show -1 - T'.childZ k (T.t k) ≤ 0; rw [hz0]; norm_num) ?_
    intro t ht hlo hhi
    refine ⟨(hζd t ht).const_sub (-1), ?_⟩
    have habs : |T'.childZ k t| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith
    obtain ⟨br, R, hζeq, hbr1, -, hR, hΩlo, hσ0⟩ := hcore t ht 2 (by norm_num) habs
    have hζt : ζ t = T'.Omega (k - 1) t * br + R := hζeq
    change -ζ t ≤ 0
    rw [hζt, neg_nonpos]
    refine WindowKit.child_sweep_band_aux_final2 _ _ br R hσ0 hΩlo
        (by norm_num at hbr1 ⊢; linarith) (hR.trans ?_)
    nlinarith [hσ0]
  intro t ht
  have habs : |T'.childZ k t| ≤ 1 := by
    have h1 := (hwin t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht.2
    have h2 := hzm1 t (Ioo_subset_Icc_self ht)
    rw [abs_le]; constructor <;> linarith
  obtain ⟨br, R, hζeq, hbr1, hbr2, hR, hΩlo, hσ0⟩ := hcore t ht 1 le_rfl habs
  have hζt : ζ t = T'.Omega (k - 1) t * br + R := hζeq
  rw [hζt]
  refine WindowKit.child_sweep_band_aux_final1 _ _ br R hσ0 hΩlo (by norm_num at hbr1 ⊢; linarith)
    (by norm_num at hbr2 ⊢; linarith) (hR.trans ?_)
  nlinarith [hσ0]

/-- On the free window `childZ` stays in `[-1, 1]` and has risen from `-1` by at least
`2.0987 sigmaFlat (k - 1) (t - t k)`. -/
private theorem child_coeff_band_aux_zmono {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (hwf : (T'.bg (k + 1) (T'.t (k + 1))).WellFormed)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)),
      -1 ≤ T'.childZ k t ∧ T'.childZ k t ≤ 1 ∧
      2.0987 * T'.sigmaFlat (k - 1) * (t - T.t k) ≤ T'.childZ k t + 1 := by
  obtain ⟨_, _, ht0D, _, -, -, -, -, -, -, -, hψ0, hσpos, -, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  obtain ⟨hzc, ζ, hζd, hband⟩ := child_sweep_band Cg Cε T k hk hS βnext c T' hrun hcond hwf habs10
  have hwin := fun t ht ↦ child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun
      hcond habs10 t ht
  have hz0 : T'.childZ k (T.t k) = -1 :=
    (hwin (T.t k) ⟨le_rfl, ht0D.le⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hζlo : ∀ t ∈ Ioo (T.t k) (T'.manStart (k + 1)), 2.0987 * T'.sigmaFlat (k - 1) ≤ ζ t := by
    intro t ht
    have h1 := (hband t ht).1
    have h2 := (hwin t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2.2.2.2.2.1.2
    nlinarith [hσpos]
  intro t ht
  have hF := WindowKit.window_transport_estimates_aux_mono (fun s ↦
      T'.childZ k s - 2.0987 * T'.sigmaFlat (k - 1) * s)
    (fun s ↦ ζ s - 2.0987 * T'.sigmaFlat (k - 1)) (T.t k) (T'.manStart (k + 1))
    (hzc.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦
      (hζd s hs).sub (by simpa using (hasDerivAt_id s).const_mul (2.0987 * T'.sigmaFlat (k - 1))))
    (fun s hs ↦ by linarith [hζlo s hs]) t ht
  have hG := WindowKit.window_transport_estimates_aux_mono (T'.childZ k) ζ (T.t k)
      (T'.manStart (k + 1)) hzc hζd
    (fun s hs ↦ by linarith [hζlo s hs, hσpos]) t ht
  simp only [hz0] at hF hG
  have hz1 : T'.childZ k t ≤ 1 := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · have hout := hrun.slope_out
      have hX : TowerData.entryXOf (k + 1) = 1 := by
        unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
      rw [hX, one_mul] at hout
      rw [h]; unfold TowerData.childZ; rw [hout, div_self hψ0.ne']
    · exact ((hwin t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h).le
  exact ⟨by linarith, hz1, by linarith⟩

/-- On the free window the parent's temperature amplitude is constant and negative, and its gradient
size is `-Theta N ξ_1`. -/
private theorem child_coeff_band_aux_Theta {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)),
      T'.Theta k t = T'.Theta k (T.t k) ∧ T'.Theta k (T.t k) < 0 ∧ 0 < T'.N k ∧
      T'.Agrad k t = -(T'.Theta k (T.t k)) * T'.N k * (T'.xiN k t) 1 := by
  obtain ⟨_, _, ht0D, _, _, htInk, htkm1, hlay, -, -, -, -, -, -, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hSR := hS.1
  have hk0 : k ≠ 0 := by omega
  have hN : 0 < T'.N k := by unfold TowerData.N; rw [ite_eq_right hk0]; exact Real.exp_pos _
  have hNm : T'.N (k - 1) = T.N (k - 1) := by
    unfold TowerData.N
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · rw [h0]; simp [hrun.agrees.base]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          (hrun.agrees.params (k - 1) (by omega)).1]
  have hramp : ∀ t, T.t k ≤ t → T'.ramp k t = 1 := by
    intro t ht
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end k hk le_rfl
    rw [hNm, htInk]
    have hNpos : 0 < T.N (k - 1) := by
      unfold TowerData.N; split_ifs
      · exact T.base.N0_pos
      · exact Real.exp_pos _
    have h1 : (T.N (k - 1))⁻¹ ≤ t - T.t (k - 1) := by
      have : T.tIn k = T.t (k - 1) := rfl
      rw [this] at hre; linarith
    calc (1 : ℝ) = T.N (k - 1) * (T.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNpos.ne']
      _ ≤ T.N (k - 1) * (t - T.t (k - 1)) := mul_le_mul_of_nonneg_left h1 hNpos.le
  obtain ⟨hSC, -, hPDE, -, -⟩ := hcond (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
  obtain ⟨⟨Rk, hRk, hAmp, Kk, _, _⟩, -⟩ := hPDE k hk le_rfl
  have hgrowth_nn : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), 0 ≤ T'.growth k t := by
    intro t ht
    have htJ : t ∈ Icc (T'.bg k (T'.manStart (k + 1))).tIn (T'.bg k (T'.manStart (k + 1))).τ := by
      change t ∈ Icc (T'.tIn k) (T'.manStart (k + 1))
      rw [htInk]; exact ⟨(htkm1.le.trans ht.1), ht.2⟩
    have h := (hAmp t htJ).1
    have heq : Rk.growth t = T'.growth k t := by
      change Rk.Rhat t (T'.bg k (T'.manStart (k + 1))).tIn (e 0) 0 = T'.Rhat k t (T'.tIn k) (e 0) 0
      have h0 : (T'.bg k (T'.manStart (k + 1))).tIn = T'.tIn k := rfl
      rw [h0, hRk.Rhat_eq (T'.tIn k) (by rw [htInk]; exact ⟨le_rfl, htkm1.le.trans ht0D.le⟩) t
        (by rw [htInk]; exact ⟨htkm1.le.trans ht.1, ht.2⟩)]
    rw [← heq]; exact h
  have hW0 := fun t ht ↦ lever_shear_zero_on_window Cg Cε T k hk hS βnext c T' hrun hcond t ht
  have hTheta_eq : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), T'.Theta k t = T'.Theta k (T.t k) := by
    intro t ht
    unfold TowerData.Theta
    rw [ite_eq_right hk0, ite_eq_right hk0, hramp t ht.1, hramp (T.t k) le_rfl, (hW0 t ht).2.2.2]
  have hAk := (hSC.2.2.2.2.1 (T.t k) ⟨le_rfl, ht0D.le⟩).1
  have hApos : 0 < T'.Agrad k (T.t k) := by
    have := (hlay k le_rfl).1
    rw [le_div_iff₀ this] at hAk
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) this) hAk
  have hTheta_neg : T'.Theta k (T.t k) < 0 := by
    have hg := hgrowth_nn (T.t k) ⟨le_rfl, ht0D.le⟩
    have hne : T'.Theta k (T.t k) ≠ 0 := by
      intro h0
      unfold TowerData.Agrad at hApos
      rw [h0, abs_zero, zero_mul] at hApos
      exact lt_irrefl _ hApos
    have hseed : 0 < (T'.P k).thetaSeed := by
      unfold LayerParams.thetaSeed LayerParams.N; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
    unfold TowerData.Theta at hne ⊢
    rw [ite_eq_right hk0, hramp (T.t k) le_rfl] at hne ⊢
    unfold TowerData.sgnAmp at hne ⊢
    have hg' : 0 < T'.growth k (T.t k) := by grind
    have : 0 < 1 * (T'.P k).thetaSeed * T'.growth k (T.t k) := by positivity
    linarith
  intro t ht
  obtain ⟨-, -, hvert, hy, -⟩ :=
    child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun hcond habs10 t ht
  refine ⟨hTheta_eq t ht, hTheta_neg, hN, ?_⟩
  unfold TowerData.Agrad TowerData.xi
  rw [hTheta_eq t ht, abs_of_neg hTheta_neg, hvert, smul_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mul_pos hN hy)]
  simp [e]; ring

/-- On the free window the child's tilt is at most `1e-3`, the older flat values sum to at most
`1.1e-10 Aflat k`, and the parent's jet error is at most `2.7e-10`. -/
private theorem child_coeff_band_aux_psi {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    T'.psi0 (k + 1) ≤ 1e-3 ∧ (∑ i ∈ Finset.range k, T'.Aflat i) ≤ 1.1e-10 * T'.Aflat k ∧
    T'.epsJ Cε k ≤ 2.7e-10 := by
  obtain ⟨hκ, _, ht0D, _, _, _, _, hlay, -, -, -, _, -, -, hAflat0⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hSR := hS.1
  obtain ⟨hSC, -, -, -, -⟩ := hcond (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
  have hAk : ∀ u ∈ Icc (T.t k) (T'.manStart (k + 1)),
      Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k u / T'.Aflat k := fun u hu ↦ (hSC.2.2.2.2.1 u hu).1
  have hladder := WindowKit.geometric_ladder_sums (fun i ↦ T'.Aflat i) k hk
      (fun i hi ↦ (hlay i hi).1)
    (fun i h1 h2 ↦ by
      have hρ := hSR.S7_rho i h1 h2
      change (1e10 : ℝ) * T'.Aflat (i - 1) ≤ T'.Aflat i
      rw [(hlay i h2).2.1, (hlay (i - 1) (by omega)).2.1]
      unfold TowerData.rho at hρ
      rw [le_div_iff₀ (hSR.Aflat_pos (i - 1) (by omega))] at hρ
      exact hρ)
  obtain ⟨-, hab, -⟩ := habs10
  obtain ⟨_, hε⟩ := hab k le_rfl
  have hκA0 : (1e5 : ℝ) ≤ κ * T.Aflat 0 := by rw [hAflat0]; exact hSR.S7_base
  have hρ10 : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
  have hρpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) hρ10
  have hAm : Real.exp (-1e-6) * T.frakA k ≤ T'.frakAman k := by
    unfold TowerData.frakAman TowerData.frakA
    have h1 := hAk (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
    rw [le_div_iff₀ (hlay k le_rfl).1, (hlay k le_rfl).2.1] at h1
    nlinarith [hκ.le]
  have hψeq : T'.psi0 (k + 1) = (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) := rfl
  rw [hrun.sched.1, hrun.sched.2] at hψeq
  have hbudget : T'.epsJ Cε k * Real.sqrt (T.rho k) ≤ 1e-5 ∧ 0 < T'.psi0 (k + 1) ∧
      T'.psi0 (k + 1) ≤ 1e-3 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1' : k = 1 := by omega
      have hsteer : T.steerSched (k + 1) = 0.45 / Real.sqrt 2 := by
        unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left (by omega)]
      rw [hsteer] at hψeq
      have hρ1 := hSR.S7_rho1
      have hA1 : Real.exp (-1e-6) * 1e5 * T.rho k ≤ T'.frakAman k := by
        refine le_trans ?_ hAm
        have hfr : T.frakA k = κ * T.Aflat 0 * T.rho k := by
          unfold TowerData.frakA TowerData.rho; rw [hk1']
          field_simp [(hSR.Aflat_pos 0 (by omega)).ne']
        rw [hfr]
        have := Real.exp_pos (-1e-6)
        nlinarith [mul_le_mul_of_nonneg_left hκA0 (mul_nonneg this.le hρpos.le)]
      have hρbig : (2.8e23 : ℝ) ≤ T.rho k := by
        rw [hk1']
        refine le_trans ?_ hρ1
        have h5 : (1 : ℝ) ≤ κ * T.base.A0 / 1e5 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1e5), one_mul]
          simpa only [hAflat0] using hκA0
        nlinarith [one_le_pow₀ (n := 2) h5]
      exact WindowKit.window_jet_budget (T'.epsJ Cε k) (T'.psi0 (k + 1)) (T.rho k) (T.frakA k)
          (T'.frakAman k)
        hε (Or.inr ⟨hA1, hρbig, hψeq⟩)
    · have hsteer : T.steerSched (k + 1) =
          55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) := by
        unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]; simp
      rw [hsteer] at hψeq
      have hfrpos : 0 < T.frakA k := mul_pos hκ (hSR.Aflat_pos k le_rfl)
      exact WindowKit.window_jet_budget (T'.epsJ Cε k) (T'.psi0 (k + 1)) (T.rho k) (T.frakA k)
          (T'.frakAman k)
        hε (Or.inl ⟨hfrpos, hAm, hρ10, by rw [hψeq]⟩)
  refine ⟨hbudget.2.2, hladder.1, hε.trans ?_⟩
  have : T'.psi0 (k + 1) ^ 2 ≤ 1e-3 ^ 2 := pow_le_pow_left₀ hbudget.2.1.le hbudget.2.2 2
  nlinarith

/-- On the free window the background gradient of the child, read across its wave vector, is the
parent's gradient size times `ξ_0` up to `1.2e-9 Aflat k ‖ξ‖`. -/
private theorem child_coeff_band_aux_G {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)),
      |-(inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t)) -
        T'.Agrad k t * (T'.xiN (k + 1) t) 0| ≤
        ‖T'.xiN (k + 1) t‖ * (1.2e-9 * T'.Aflat k) ∧
      |T'.Aflat4 (k + 1) - T'.Aflat k| ≤ 1.2e-9 * T'.Aflat k ∧
      Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k t ∧
          T'.Agrad k t ≤ Real.exp 0.123 * T'.Aflat k ∧
      0 < T'.Aflat k := by
  obtain ⟨_, htk, ht0D, _, htInk1, _, _, hlay, -, -, -, hψ0, -, hεold, _⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  obtain ⟨hψ1, hladder1, hεk⟩ :=
    child_coeff_band_aux_psi Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hTh := child_coeff_band_aux_Theta Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hSR := hS.1
  have hApos : 0 < T'.Aflat k := (hlay k le_rfl).1
  have hexp : Real.exp 0.123 ≤ 1.141 := by cega
  have hmain : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)),
      ‖T'.Glt (k + 1) t - T'.Theta k t • T'.xi k t‖ ≤ 1.2e-9 * T'.Aflat k ∧
      inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Theta k t • T'.xi k t) =
        -(T'.Agrad k t * (T'.xiN (k + 1) t) 0) ∧
      Real.exp (-(1e-6 : ℝ)) * T'.Aflat k ≤ T'.Agrad k t ∧
      T'.Agrad k t ≤ Real.exp 0.123 * T'.Aflat k := by
    intro t ht
    obtain ⟨hSCt, -, -, -, hSJt⟩ := hcond t ht
    obtain ⟨-, -, hvert, _, _, -⟩ :=
      child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun hcond habs10 t ht
    obtain ⟨hTeq, _, _, hA⟩ := hTh t ht
    obtain ⟨hA1, hA2⟩ := hSCt.2.2.2.2.1 t ⟨ht.1, le_rfl⟩
    rw [le_div_iff₀ hApos] at hA1; rw [div_le_iff₀ hApos] at hA2
    have hGerr := (TowerEstimates.TowerData.site_coefficients_perturbed T' (T'.epsJ Cε) (k + 1) t
      (fun i' hi' ↦ hSJt i' (by omega))).2
    have hGM : TowerEstimates.TowerData.GM T' (k + 1) t =
        (∑ i' ∈ Finset.range k, T'.Theta i' t • T'.xi i' t) +
        T'.Theta k t • T'.xi k t := by
      unfold TowerEstimates.TowerData.GM TowerEstimates.TowerData.ThetaS;
          exact Finset.sum_range_succ _ _
    have hAold : ∀ i' < k, T'.Agrad i' t ≤ 8 * T'.Aflat i' := by
      intro i' hi'
      rcases Nat.eq_zero_or_pos i' with h0 | hpos
      · subst h0
        have hf : ∀ s, ‖frameE2 (T'.ψ s)‖ = 1 := fun s ↦ by
          have h5 := (WindowKit.child_sweep_band_aux_frame (frameE2 (T'.ψ s))).2.2.2.2
          have h2 : ‖frameE2 (T'.ψ s)‖ ^ 2 = 1 := by rw [h5]; simp [frameE2, e]
          nlinarith [norm_nonneg (frameE2 (T'.ψ s))]
        have : T'.Agrad 0 t = T'.Aflat 0 := by
          change T'.Agrad 0 t = T'.Agrad 0 (T'.t 0)
          unfold TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
          simp [norm_smul, hf]
        rw [this]; linarith [(hlay 0 (by omega)).1]
      · have hIL := (hSCt.2.2.1 i' hpos (by omega)).1
        have hti : T'.t i' ≤ t := by
          rw [(hlay i' (by omega)).2.2.1]
          exact le_trans (hSR.t_mono.monotoneOn (show i' ∈
              {j : ℕ | j ≤ k} from show i' ≤ k by omega)
            (show k ∈ {j : ℕ | j ≤ k} from show k ≤ k from le_rfl) (by omega)) ht.1
        have htIn : T'.tIn i' ≤ t := by
          change T'.t (i' - 1) ≤ t
          rw [(hlay (i' - 1) (by omega)).2.2.1]
          exact le_trans (hSR.t_mono.monotoneOn (show i' - 1 ∈
              {j : ℕ | j ≤ k} from show i' - 1 ≤ k by omega)
            (show k ∈ {j : ℕ | j ≤ k} from show k ≤ k from le_rfl) (by omega)) ht.1
        exact (hIL.A_window t ⟨htIn, le_rfl⟩ hti).2
    have hGold : ‖∑ i' ∈ Finset.range k, T'.Theta i' t • T'.xi i' t‖ ≤
        8 * (1.1e-10 * T'.Aflat k) := by
      calc ‖∑ i' ∈ Finset.range k, T'.Theta i' t • T'.xi i' t‖
          ≤ ∑ i' ∈ Finset.range k, ‖T'.Theta i' t • T'.xi i' t‖ := norm_sum_le _ _
        _ = ∑ i' ∈ Finset.range k, T'.Agrad i' t := by
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            unfold TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i' ∈ Finset.range k, 8 * T'.Aflat i' :=
            Finset.sum_le_sum fun i' hi' ↦ hAold i' (Finset.mem_range.1 hi')
        _ = 8 * ∑ i' ∈ Finset.range k, T'.Aflat i' := by rw [Finset.mul_sum]
        _ ≤ 8 * (1.1e-10 * T'.Aflat k) := mul_le_mul_of_nonneg_left hladder1 (by norm_num)
    have hGerr' : ‖T'.Glt (k + 1) t - TowerEstimates.TowerData.GM T' (k + 1) t‖ ≤
        3.2e-10 * T'.Aflat k := by
      refine hGerr.trans ?_
      rw [Finset.sum_range_succ]
      have h1 : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.Agrad i' t ≤
          2.7e-8 * (8 * (1.1e-10 * T'.Aflat k)) := by
        calc ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.Agrad i' t
            ≤ ∑ i' ∈ Finset.range k, 2.7e-8 * (8 * T'.Aflat i') :=
              Finset.sum_le_sum fun i' hi' ↦ by
                have hi := Finset.mem_range.1 hi'
                have hAp : 0 ≤ T'.Agrad i' t := by unfold TowerData.Agrad; positivity
                exact mul_le_mul (hεold i' hi).2 (hAold i' hi) hAp (by norm_num)
          _ = 2.7e-8 * (8 * ∑ i' ∈ Finset.range k, T'.Aflat i') := by
            rw [Finset.mul_sum, Finset.mul_sum]
          _ ≤ 2.7e-8 * (8 * (1.1e-10 * T'.Aflat k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hladder1 (by norm_num)) (by norm_num)
      have h2 : T'.epsJ Cε k * T'.Agrad k t ≤ 2.7e-10 * (Real.exp 0.123 * T'.Aflat k) :=
        mul_le_mul hεk hA2 (by unfold TowerData.Agrad; positivity) (by norm_num)
      have h3 : Real.exp 0.123 * T'.Aflat k ≤ 1.141 * T'.Aflat k :=
        mul_le_mul_of_nonneg_right hexp hApos.le
      linarith
    refine ⟨?_, ?_, hA1, hA2⟩
    · calc ‖T'.Glt (k + 1) t - T'.Theta k t • T'.xi k t‖
          = ‖(T'.Glt (k + 1) t - TowerEstimates.TowerData.GM T' (k + 1) t) + ∑ i' ∈ Finset.range k,
            T'.Theta i' t • T'.xi i' t‖ := by
            rw [hGM]; congr 1; abel
        _ ≤ ‖T'.Glt (k + 1) t - TowerEstimates.TowerData.GM T' (k + 1) t‖ + ‖∑ i' ∈ Finset.range k,
            T'.Theta i' t • T'.xi i' t‖ :=
            norm_add_le _ _
        _ ≤ 3.2e-10 * T'.Aflat k + 8 * (1.1e-10 * T'.Aflat k) := add_le_add hGerr' hGold
        _ = 1.2e-9 * T'.Aflat k := by ring
    · rw [hA, hTeq]
      unfold TowerData.xi
      rw [hvert]
      have h2 : ((T'.xiN k t 1) • (e 1 : R2)) 1 = T'.xiN k t 1 := by simp [e]
      simp only [smul_smul, real_inner_smul_right,
          (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).1, h2]
      ring
  intro t ht
  obtain ⟨h1, h2, hA1, hA2⟩ := hmain t ht
  refine ⟨?_, ?_, hA1, hA2, hApos⟩
  · have hperp : ‖perp (T'.xiN (k + 1) t)‖ = ‖T'.xiN (k + 1) t‖ := by
      have a := (WindowKit.child_sweep_band_aux_frame (perp (T'.xiN (k + 1) t))).2.2.2.2
      have b := (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).2.2.2.2
      have hp0 : (perp (T'.xiN (k + 1) t)) 0 = -((T'.xiN (k + 1) t) 1) := by simp [perp, e]
      have hp1 : (perp (T'.xiN (k + 1) t)) 1 = (T'.xiN (k + 1) t) 0 := by simp [perp, e]
      rw [hp0, hp1] at a
      have : ‖perp (T'.xiN (k + 1) t)‖ ^ 2 = ‖T'.xiN (k + 1) t‖ ^ 2 := by rw [a, b]; ring
      nlinarith [norm_nonneg (perp (T'.xiN (k + 1) t)), norm_nonneg (T'.xiN (k + 1) t)]
    have hdec : -(inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t)) -
        T'.Agrad k t * (T'.xiN (k + 1) t) 0 =
        -(inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t - T'.Theta k t • T'.xi k t)) := by
      rw [inner_sub_right, h2]; ring
    rw [hdec, abs_neg]
    calc |inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t - T'.Theta k t • T'.xi k t)|
        ≤ ‖perp (T'.xiN (k + 1) t)‖ * ‖T'.Glt (k + 1) t - T'.Theta k t • T'.xi k t‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖T'.xiN (k + 1) t‖ * (1.2e-9 * T'.Aflat k) := by
          rw [hperp]; exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  · obtain ⟨h1', -, -, -⟩ := hmain (T.t k) ⟨le_rfl, ht0D.le⟩
    have hAflat4 : T'.Aflat4 (k + 1) = ‖T'.Glt (k + 1) (T.t k)‖ := by
      unfold TowerData.Aflat4; rw [htInk1]
    have hAflatk : T'.Aflat k = ‖T'.Theta k (T.t k) • T'.xi k (T.t k)‖ := by
      unfold TowerData.Aflat TowerData.Agrad; rw [htk, norm_smul, Real.norm_eq_abs]
    calc |T'.Aflat4 (k + 1) - T'.Aflat k|
        = |‖T'.Glt (k + 1) (T.t k)‖ - ‖T'.Theta k (T.t k) • T'.xi k (T.t k)‖| := by
          rw [hAflat4, hAflatk]
      _ ≤ ‖T'.Glt (k + 1) (T.t k) - T'.Theta k (T.t k) • T'.xi k (T.t k)‖ :=
        abs_norm_sub_norm_le _ _
      _ ≤ 1.2e-9 * T'.Aflat k := h1'

/-- The lever and trace entries of the velocity gradient `T'.Dlt k t` in the sweep band. -/
theorem dlt_entries_of_sweep {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (t ζt : ℝ) (hζ : 0.99 * T'.Omega (k - 1) t ≤ ζt)
    (hσpos : 0 < T'.sigmaFlat (k - 1))
    (hsumσ : ∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i ≤ 1.1e-5 * T'.sigmaFlat (k - 1))
    (hεk : T'.epsJ Cε k * T'.sigmaFlat k ≤ 1e-5 * T'.sigmaFlat (k - 1))
    (hεold : ∀ i < k, 0 ≤ T'.epsJ Cε i ∧ T'.epsJ Cε i ≤ 2.7e-8)
    (hEk : ‖fderiv ℝ (T'.uL k t) 0‖ ≤ T'.epsJ Cε k * T'.sigmaFlat k)
    (hErr : ‖T'.Dlt k t - TowerEstimates.TowerData.DM T' k t‖ ≤ ∑ i ∈ Finset.range k,
      T'.epsJ Cε i * T'.sigmaFlat i)
    (hΩlo : 2.1199 * T'.sigmaFlat (k - 1) ≤ T'.Omega (k - 1) t)
    (hΩold : ∀ i, i + 2 ≤ k → |T'.Omega i t| ≤ 2.64 * T'.sigmaFlat i)
    (hτ : 0 ≤ T'.tauTilt (k - 1) t ∧ T'.tauTilt (k - 1) t ≤ 0.00312)
    (hv1 : (unitVec (T'.xi (k - 1) t)) 1 = Real.cos (T'.tauTilt (k - 1) t))
    (hv0 : (unitVec (T'.xi (k - 1) t)) 0 = -Real.sin (T'.tauTilt (k - 1) t)) :
    (-(1.46e-5 * T'.sigmaFlat (k - 1)) ≤ -((T'.Dlt k t) (e 1)) 1 ∧
      -((T'.Dlt k t) (e 1)) 1 ≤ 0.00316 * ζt + 1.46e-5 * T'.sigmaFlat (k - 1)) ∧
    |((T'.Dlt k t) (e 0)) 0 + ((T'.Dlt k t) (e 1)) 1| + ‖fderiv ℝ (T'.uL k t) 0‖ ≤
        1.006e-5 * T'.sigmaFlat (k - 1) := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  obtain ⟨hm11, htr, -, -, -⟩ := WindowKit.child_sweep_band_aux_DM_entries T' k t
  have hsplit_sum : ∀ f : ℕ → ℝ, ∑ i' ∈ Finset.range k, f i' =
      (∑ i' ∈ Finset.range (k - 1), f i') + f (k - 1) := by
    intro f; conv_lhs => rw [← hk1]; exact Finset.sum_range_succ _ _
  have hErsum : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i' ≤
      2.71e-8 * T'.sigmaFlat (k - 1) := by
    calc ∑ i' ∈ Finset.range k, T'.epsJ Cε i' * T'.sigmaFlat i'
        ≤ ∑ i' ∈ Finset.range k, 2.7e-8 * T'.sigmaFlat i' :=
          Finset.sum_le_sum fun i' hi' ↦
            mul_le_mul_of_nonneg_right (hεold i' (Finset.mem_range.1 hi')).2
            (Real.sqrt_nonneg _)
      _ = 2.7e-8 * ((∑ i' ∈ Finset.range (k - 1), T'.sigmaFlat i') + T'.sigmaFlat (k - 1)) := by
          rw [← Finset.mul_sum, hsplit_sum]
      _ ≤ 2.7e-8 * (1.1e-5 * T'.sigmaFlat (k - 1) + T'.sigmaFlat (k - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hsumσ le_rfl) (by norm_num)
      _ ≤ 2.71e-8 * T'.sigmaFlat (k - 1) := by linarith
  have hE0 :=
    (abs_apply_e_le_opNorm (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) 0 0).trans hErr
  have hE1 :=
    (abs_apply_e_le_opNorm (T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) 1 1).trans hErr
  constructor
  · have hentry : ((T'.Dlt k t) (e 1)) 1 = (TowerEstimates.TowerData.DM T' k t (e 1)) 1 +
        ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 1)) 1 := by norm_num
    have hdeep : |∑ i' ∈ Finset.range (k - 1),
        T'.Omega i' t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)|
        ≤ 1.452e-5 * T'.sigmaFlat (k - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ i' ∈ Finset.range (k - 1),
          |T'.Omega i' t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)| ≤
              1.32 * T'.sigmaFlat i' := by
        intro i' hi'
        have hi2 : i' + 2 ≤ k := by have := Finset.mem_range.1 hi'; omega
        have hu := WindowKit.child_sweep_band_aux_unit_le (T'.xi i' t)
        have hvv : |(unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;>
            nlinarith [sq_nonneg ((unitVec (T'.xi i' t)) 0 + (unitVec (T'.xi i' t)) 1),
              sq_nonneg ((unitVec (T'.xi i' t)) 0 - (unitVec (T'.xi i' t)) 1)]
        rw [abs_mul]
        calc |T'.Omega i' t| * |(unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1|
            ≤ (2.64 * T'.sigmaFlat i') * (1 / 2) :=
              mul_le_mul (hΩold i' hi2) hvv (abs_nonneg _)
                (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
          _ = 1.32 * T'.sigmaFlat i' := by ring
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      calc 1.32 * ∑ i' ∈ Finset.range (k - 1), T'.sigmaFlat i' ≤
            1.32 * (1.1e-5 * T'.sigmaFlat (k - 1)) :=
            mul_le_mul_of_nonneg_left hsumσ (by norm_num)
        _ = 1.452e-5 * T'.sigmaFlat (k - 1) := by ring
    have hs0 : 0 ≤ Real.sin (T'.tauTilt (k - 1) t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hτ.1 (by linarith [Real.pi_gt_three, hτ.2])
    have hc0 : 0 ≤ Real.cos (T'.tauTilt (k - 1) t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three, hτ.1],
        by linarith [Real.pi_gt_three, hτ.2]⟩
    have hsc : Real.sin (T'.tauTilt (k - 1) t) * Real.cos (T'.tauTilt (k - 1) t) ≤ 0.00312 := by
      nlinarith [Real.sin_le hτ.1, Real.cos_le_one (T'.tauTilt (k - 1) t)]
    have hsc0 : 0 ≤ Real.sin (T'.tauTilt (k - 1) t) * Real.cos (T'.tauTilt (k - 1) t) :=
      mul_nonneg hs0 hc0
    have hΩpos : 0 ≤ T'.Omega (k - 1) t := le_trans (mul_nonneg (by norm_num) hσpos.le) hΩlo
    have hlever :
        -(T'.Omega (k - 1) t * ((unitVec (T'.xi (k - 1) t)) 0 * (unitVec (T'.xi (k - 1) t)) 1)) =
        T'.Omega (k - 1) t * (Real.sin (T'.tauTilt (k - 1) t) *
          Real.cos (T'.tauTilt (k - 1) t)) := by
      cas
    have hexpr : -((T'.Dlt k t) (e 1)) 1 =
        T'.Omega (k - 1) t * (Real.sin (T'.tauTilt (k - 1) t) * Real.cos (T'.tauTilt (k - 1) t)) -
        (∑ i' ∈ Finset.range (k - 1),
          T'.Omega i' t * ((unitVec (T'.xi i' t)) 0 * (unitVec (T'.xi i' t)) 1)) -
        ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 1)) 1 := by
      rw [hentry, hm11, hsplit_sum, ← hlever]; ring
    obtain ⟨hd1, hd2⟩ := abs_le.1 hdeep
    obtain ⟨he1, he2⟩ := abs_le.1 hE1
    rw [hexpr]
    have hΩsc := mul_nonneg hΩpos hsc0
    constructor
    · linarith
    · have h1 : T'.Omega (k - 1) t *
          (Real.sin (T'.tauTilt (k - 1) t) * Real.cos (T'.tauTilt (k - 1) t)) ≤
          T'.Omega (k - 1) t * 0.00312 := mul_le_mul_of_nonneg_left hsc hΩpos
      linarith
  · have htrace : ((T'.Dlt k t) (e 0)) 0 + ((T'.Dlt k t) (e 1)) 1 =
        ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 0)) 0 +
          ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 1)) 1 := by
      simp only [sub_apply, PiLp.sub_apply]; linarith
    rw [htrace]
    have h3 : |((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 0)) 0 +
        ((T'.Dlt k t - TowerEstimates.TowerData.DM T' k t) (e 1)) 1| ≤
        2 * (2.71e-8 * T'.sigmaFlat (k - 1)) := (abs_add_le _ _).trans (by linarith)
    linarith

/-- The stretching rate of the parent's wave vector on the free window lies between
`-1.46e-5 sigmaFlat (k - 1)` and `0.00316 ζ + 1.46e-5 sigmaFlat (k - 1)`. -/
private theorem child_coeff_band_aux_rate {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j))
    (t : ℝ) (ht : t ∈ Ioo (T.t k) (T'.manStart (k + 1))) (ζt : ℝ)
    (hζ : 0.99 * T'.Omega (k - 1) t ≤ ζt) :
    (-(1.46e-5 * T'.sigmaFlat (k - 1)) ≤ -((T'.Dlt k t) (e 1)) 1 ∧
      -((T'.Dlt k t) (e 1)) 1 ≤ 0.00316 * ζt + 1.46e-5 * T'.sigmaFlat (k - 1)) ∧
    |((T'.Dlt k t) (e 0)) 0 + ((T'.Dlt k t) (e 1)) 1| + ‖fderiv ℝ (T'.uL k t) 0‖ ≤
        1.006e-5 * T'.sigmaFlat (k - 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, hsumσ, hεk, -, _, hσpos, hεold, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  obtain ⟨-, -, _, _, _, _, _, _, hEk, hErr, ⟨_, hΩlo⟩, hΩold, hτ, ⟨hv1, hv0⟩, -, -⟩ :=
    child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun hcond habs10 t
      (Ioo_subset_Icc_self ht)
  exact dlt_entries_of_sweep Cε T' k hk t ζt hζ hσpos hsumσ hεk hεold hEk hErr hΩlo hΩold hτ hv1 hv0

/-- On the free window the wave vectors keep their orientation and their lengths change by factors
close to `1`, the input of the coefficient bands. -/
private theorem child_coeff_band_aux_stretch {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (hwf : (T'.bg (k + 1) (T'.t (k + 1))).WellFormed)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)),
      0 < T'.xiN k t 1 ∧ 0 < T'.xiN (k + 1) t 0 ∧
      -(1.4e-5 : ℝ) ≤ Real.log (T'.xiN k t 1 / T'.xiN k (T.t k) 1) ∧
      Real.log (T'.xiN k t 1 / T'.xiN k (T.t k) 1) ≤ 0.00634 ∧
      |Real.log ((T'.xiN (k + 1) t 0 * T'.xiN k t 1) /
          (T'.xiN (k + 1) (T.t k) 0 * T'.xiN k (T.t k) 1))| ≤ 1.4e-5 ∧
      T'.xiN (k + 1) (T.t k) 0 = 1 := by
  obtain ⟨_, _, ht0D, htD1, htInk1, htInk, htkm1, _, hsumσ, hεk, hψk, _, hσpos, _, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hwin := fun t ht ↦ child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun
      hcond habs10 t ht
  obtain ⟨hzc, ζ, hζd, hband⟩ := child_sweep_band Cg Cε T k hk hS βnext c T' hrun hcond hwf habs10
  have hzm := child_coeff_band_aux_zmono Cg Cε T k hk hS βnext c T' hrun hcond hwf habs10
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  set σ := T'.sigmaFlat (k - 1)
  obtain ⟨R, hR⟩ := hrun.kin (k + 1) (by omega) le_rfl
  obtain ⟨hξd, hξin⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' (k + 1) (by omega)
      (T'.t (k + 1)) R hR hwf
  rw [htInk1] at hξd hξin
  have hξc : ContinuousOn (T'.xiN (k + 1)) (Icc (T.t k) (T'.manStart (k + 1))) :=
    fun t ht ↦ ((hξd t ⟨ht.1, ht.2.trans htD1.le⟩).continuousWithinAt).mono
      (Icc_subset_Icc le_rfl htD1.le)
  have hξat : ∀ t ∈ Ioo (T.t k) (T'.manStart (k + 1)), HasDerivAt (T'.xiN (k + 1))
      (-(ContinuousLinearMap.adjoint ((T'.bg (k + 1) (T'.t (k + 1))).D t) (T'.xiN (k + 1) t))) t :=
        fun t ht ↦
    (hξd t ⟨ht.1.le, ht.2.le.trans htD1.le⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans htD1))
  have hξ00 : T'.xiN (k + 1) (T.t k) 0 = 1 := by
    rw [hξin]
    obtain ⟨-, -, hvert0, hy0, -⟩ := hwin (T.t k) ⟨le_rfl, ht0D.le⟩
    have hframe : T'.frameAt (k + 1) = 0 := by
      unfold TowerData.frameAt
      rw [ite_eq_right (by omega), show k + 1 - 1 = k from rfl, htInk1]
      have hx : T'.xiN k (T.t k) = (pd 0 (T'.X k (T.t k)) 0) • e 0 +
          (pd 1 (T'.X k (T.t k)) 0) • e 1 := by
        unfold TowerData.xiN; rw [ite_eq_right (by omega)]
      have h0 : pd 0 (T'.X k (T.t k)) 0 = 0 := by
        have := congrArg (fun v : R2 ↦ v 0) hx; simp [e] at this
        have h2 := congrArg (fun v : R2 ↦ v 0) hvert0; simp [e] at h2
        linarith
      have h1 : pd 1 (T'.X k (T.t k)) 0 = T'.xiN k (T.t k) 1 := by
        have := congrArg (fun v : R2 ↦ v 1) hx; simp [e] at this; linarith
      rw [h0, h1]
      have : (⟨0, T'.xiN k (T.t k) 1⟩ : ℂ) = ((T'.xiN k (T.t k) 1 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, Complex.arg_real_mul _ hy0, Complex.arg_I]; ring
    have hX : TowerData.entryXOf (k + 1) = 1 := by
      unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
    change (Background.seedDir (T'.bg (k + 1) (T'.t (k + 1)))) 0 = 1
    unfold Background.seedDir Background.e1' Background.e2'
    change (frameE1 (T'.frameAt (k + 1)) - TowerData.entryXOf (k + 1) •
        frameE2 (T'.frameAt (k + 1))) 0 = 1
    rw [hframe, hX]; simp [frameE1, frameE2, e]
  obtain ⟨-, -, hPDE, -, -⟩ := hcond (T'.manStart (k + 1)) ⟨ht0D.le, le_rfl⟩
  obtain ⟨⟨Rk, hRk, -, Kk, hHk, -⟩, -⟩ := hPDE k hk le_rfl
  obtain ⟨hηd, -⟩ := WindowKit.child_sweep_band_aux_xiN_deriv T' k hk
      (T'.manStart (k + 1)) Rk hRk hHk.wf
  rw [htInk] at hηd
  have hyc : ContinuousOn (fun s ↦ T'.xiN k s 1) (Icc (T.t k) (T'.manStart (k + 1))) := by
    have h : ContinuousOn (T'.xiN k) (Icc (T.t k) (T'.manStart (k + 1))) :=
      fun t ht ↦ ((hηd t ⟨htkm1.le.trans ht.1, ht.2⟩).continuousWithinAt).mono
        (Icc_subset_Icc htkm1.le le_rfl)
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).continuous).comp_continuousOn h
  have hD : ∀ t ∈ Ioo (T.t k) (T'.manStart (k + 1)),
      HasDerivAt (T'.xiN (k + 1))
        (-(ContinuousLinearMap.adjoint (T'.Dlt k t + fderiv ℝ (T'.uL k t) 0))
        (T'.xiN (k + 1) t)) t ∧
      HasDerivAt (fun s ↦ T'.xiN k s 1) (-((T'.Dlt k t) (e 1)) 1 * T'.xiN k t 1) t ∧
      ((T'.Dlt k t) (e 0)) 1 = 0 ∧
      (-(1.46e-5 * σ) ≤ -((T'.Dlt k t) (e 1)) 1 ∧ -((T'.Dlt k t) (e 1)) 1 ≤
        0.00316 * ζ t + 1.46e-5 * σ) ∧
      |((T'.Dlt k t) (e 0)) 0 + ((T'.Dlt k t) (e 1)) 1| + ‖fderiv ℝ (T'.uL k t) 0‖ ≤
          1.006e-5 * σ := by
    intro t ht
    have htI : t ∈ Icc (T.t k) (T'.manStart (k + 1)) := Ioo_subset_Icc_self ht
    obtain ⟨-, -, hvert, hy, _, _, hsplit, hDk, _, _, ⟨_, _⟩, _, _, ⟨_, _⟩, -, -⟩ := hwin t htI
    have hhold :=
      (WindowKit.child_sweep_band_aux_hold T' k (T.t k) (T'.manStart (k + 1)) t
          (hrun.window_law t htI) ht
      _ hy.ne' hvert).1
    refine ⟨by have := hξat t ht; rwa [hsplit] at this, ?_, hhold, ?_, ?_⟩
    · have h := (hηd t ⟨htkm1.le.trans ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds (htkm1.trans ht.1) ht.2)
      rw [hDk] at h
      have h1 := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).comp_hasDerivAt t h
      refine h1.congr_deriv ?_
      change (-(ContinuousLinearMap.adjoint (T'.Dlt k t) (T'.xiN k t))) 1 = _
      rw [PiLp.neg_apply, WindowKit.child_sweep_band_aux_adj, inner_coord]
      have h0 : T'.xiN k t 0 = 0 := by
        have := congrArg (fun v : R2 ↦ v 0) hvert; simp only [Fin.isValue, e, PiLp.smul_apply,
            ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
            smul_eq_mul, mul_zero] at this; exact this
      rw [h0]; ring
    · exact (child_coeff_band_aux_rate Cg Cε T k hk hS βnext c T' hrun hcond habs10 t ht
          (ζ t) (hband t ht).1).1
    · exact (child_coeff_band_aux_rate Cg Cε T k hk hS βnext c T' hrun hcond habs10 t ht
          (ζ t) (hband t ht).1).2
  have hK : ∀ t ∈ Icc (T.t k) (T'.manStart (k + 1)), ‖T'.xiN (k + 1) t‖ ≤
      1.4143 * |T'.xiN (k + 1) t 0| := by
    intro t ht
    obtain ⟨-, -, -, -, hξ0, hz, -⟩ := hwin t ht
    obtain ⟨hz1, hz2, -⟩ := hzm t ht
    have hξ1 : |T'.xiN (k + 1) t 1| ≤ T'.xiN (k + 1) t 0 := by
      rw [hz, abs_le] at *
      constructor
      · have := (le_div_iff₀ hξ0).1 hz1; linarith
      · have := (div_le_iff₀ hξ0).1 hz2; linarith
    have hn := (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).2.2.2.2
    rw [abs_of_pos hξ0]
    have hsq : ‖T'.xiN (k + 1) t‖ ^ 2 ≤ (1.4143 * T'.xiN (k + 1) t 0) ^ 2 := by
      have h1 : T'.xiN (k + 1) t 1 ^ 2 ≤ T'.xiN (k + 1) t 0 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hξ1 2; rwa [sq_abs] at this
      rw [hn, show (1.4143 * T'.xiN (k + 1) t 0) ^ 2 = 2.00024449 * T'.xiN (k + 1) t 0 ^ 2 by ring]
      nlinarith [sq_nonneg (T'.xiN (k + 1) t 0)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ0.le) two_ne_zero).1 hsq
  obtain ⟨-, -, -, hy0', hξ0', -⟩ := hwin (T.t k) ⟨le_rfl, ht0D.le⟩
  have hz00 : T'.childZ k (T.t k) = -1 :=
    (hwin (T.t k) ⟨le_rfl, ht0D.le⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hI5 := WindowKit.window_transport_estimates (fun s ↦ T'.Dlt k s) (fun s ↦
      fderiv ℝ (T'.uL k s) 0) (T'.xiN (k + 1))
    (fun s ↦ T'.xiN k s 1) (T'.childZ k) ζ (T.t k) (T'.manStart (k + 1)) 0.00316
      (1.46e-5 * σ) (1.006e-5 * σ)
    1.4143 hξc hyc hzc (fun s hs ↦ (hD s hs).1) (fun s hs ↦ (hD s hs).2.1) hζd
    (fun s hs ↦ (hD s hs).2.2.1) (fun s hs ↦ (hD s hs).2.2.2.1) (fun s hs ↦ (hD s hs).2.2.2.2) hK
    (by positivity) (by positivity) (by norm_num) hy0' hξ0'
  intro t ht
  obtain ⟨hyt, hξt, hlo, hhi, hprod⟩ := hI5 t ht
  obtain ⟨hz1, hz2, hdur⟩ := hzm t ht
  have hdur' : σ * (t - T.t k) ≤ 0.953 := by linarith
  have hdt : 0 ≤ t - T.t k := by linarith [ht.1]
  have hσdt := mul_nonneg hσpos.le hdt
  refine ⟨hyt, hξt, ?_, ?_, ?_, hξ00⟩
  · linarith
  · rw [hz00] at hhi; linarith
  · refine hprod.trans ?_; linarith

/-- On the free window the feed coefficient of the child, `σ a (1 + childZ^2)`, lies in
`[0.999, 1.015] sigmaFlat k`, and the torque coefficient `σ b` lies in `[0.992, 1.001] sigmaFlat k`.
-/
private theorem child_coeff_band {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (hwf : (T'.bg (k + 1) (T'.t (k + 1))).WellFormed)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j))
    (R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1))))
    (hR : T'.IsKinOn (k + 1) (T'.t (k + 1)) R) :
    0 < T'.sigmaFlat k ∧
    ∀ t' ∈ Ioo (T.t k) (T'.manStart (k + 1)),
      0.999 * T'.sigmaFlat k ≤
          (T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.a t' * (1 + T'.childZ k t' ^ 2) ∧
        (T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.a t' * (1 + T'.childZ k t' ^ 2) ≤
          1.015 * T'.sigmaFlat k ∧
      0.992 * T'.sigmaFlat k ≤ (T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.b t' ∧
        (T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.b t' ≤ 1.001 * T'.sigmaFlat k := by
  obtain ⟨hκ, htk, ht0D, htD1, htInk1, _, _, hlay, -, -, -, _, -, -, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hσk : 0 < T'.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ (hlay k le_rfl).1)
  refine ⟨hσk, fun t ht ↦ ?_⟩
  have htI : t ∈ Icc (T.t k) (T'.manStart (k + 1)) := Ioo_subset_Icc_self ht
  obtain ⟨-, -, _, _, hξ0, hz, -⟩ :=
    child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun hcond habs10 t htI
  obtain ⟨-, -, -, hy0, -⟩ :=
    child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun hcond habs10 (T.t k)
        ⟨le_rfl, ht0D.le⟩
  obtain ⟨hG1, hG2, hA1, hA2, hA0pos⟩ :=
    child_coeff_band_aux_G Cg Cε T k hk hS βnext c T' hrun hcond habs10 t htI
  obtain ⟨hyt, -, hlo, hhi, hprod, hξ00⟩ :=
    child_coeff_band_aux_stretch Cg Cε T k hk hS βnext c T' hrun hcond hwf habs10 t htI
  obtain ⟨hTeq, hTneg, hN, hA⟩ :=
    child_coeff_band_aux_Theta Cg Cε T k hk hS βnext c T' hrun hcond habs10 t htI
  obtain ⟨-, -, -, hAt0⟩ :=
    child_coeff_band_aux_Theta Cg Cε T k hk hS βnext c T' hrun hcond habs10 (T.t k)
        ⟨le_rfl, ht0D.le⟩
  obtain ⟨hz1, hz2, -⟩ := child_coeff_band_aux_zmono Cg Cε T k hk hS βnext c T' hrun hcond
      hwf habs10 t htI
  obtain ⟨-, hb, ha⟩ := WindowKit.child_coeff_band_aux_coef T' (k + 1) (by omega)
      (T'.t (k + 1)) t R hR
    ⟨by rw [htInk1]; exact ht.1.le, ht.2.le.trans htD1.le⟩
  obtain ⟨-, -, hσ, -⟩ := WindowKit.child_coeff_band_aux_bg T' (k + 1) (T'.t (k + 1)) t
      (ht.2.le.trans htD1.le)
    (by rw [htInk1]; linarith)
  have hAflat0 : T'.Aflat k = -(T'.Theta k (T.t k)) * T'.N k * T'.xiN k (T.t k) 1 := by
    unfold TowerData.Aflat; rw [htk]; exact hAt0
  have hΘN : 0 < -(T'.Theta k (T.t k)) * T'.N k := mul_pos (neg_pos.2 hTneg) hN
  have hn := (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) t)).2.2.2.2
  have hξ1le : |T'.xiN (k + 1) t 1| ≤ T'.xiN (k + 1) t 0 := by
    rw [hz] at hz1 hz2
    rw [abs_le]; constructor
    · have := (le_div_iff₀ hξ0).1 hz1; linarith
    · have := (div_le_iff₀ hξ0).1 hz2; linarith
  have hnorm : ‖T'.xiN (k + 1) t‖ ≤ 1.4143 * T'.xiN (k + 1) t 0 := by
    have h1 : T'.xiN (k + 1) t 1 ^ 2 ≤ T'.xiN (k + 1) t 0 ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hξ1le 2; rwa [sq_abs] at this
    have hsq : ‖T'.xiN (k + 1) t‖ ^ 2 ≤ (1.4143 * T'.xiN (k + 1) t 0) ^ 2 := by
      rw [hn, show (1.4143 * T'.xiN (k + 1) t 0) ^ 2 = 2.00024449 * T'.xiN (k + 1) t 0 ^ 2 by ring]
      nlinarith [sq_nonneg (T'.xiN (k + 1) t 0)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ0.le) two_ne_zero).1 hsq
  have hPpos : 0 < T'.xiN k t 1 / T'.xiN k (T.t k) 1 := div_pos hyt hy0
  have hQpos : 0 < T'.xiN (k + 1) t 0 * T'.xiN k t 1 / T'.xiN k (T.t k) 1 :=
    div_pos (mul_pos hξ0 hyt) hy0
  rw [hξ00, one_mul] at hprod
  rw [hA] at hA1 hG1
  obtain ⟨hP1, hP2, hQ1, hQ2, hρ1, hs1, hs2, hAf4pos⟩ :=
    WindowKit.child_coeff_band_aux_sizes _ _ _ _ _ _ _ _ hA0pos hξ0
    hPpos hQpos hA1 (hG1.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))) hnorm
    (hG2.trans (by linarith)) hlo hhi hprod
  obtain ⟨hid1, hid2⟩ := WindowKit.child_coeff_band_aux_ident κ (T'.Aflat k)
      (-(T'.Theta k (T.t k)) * T'.N k)
    (T'.xiN k t 1) (T'.xiN k (T.t k) 1) (T'.xiN (k + 1) t 0) (T'.xiN (k + 1) t 1)
    (-(inner ℝ (perp (T'.xiN (k + 1) t)) (T'.Glt (k + 1) t))) (T'.Aflat4 (k + 1)) hκ
      hΘN hyt hy0 hξ0
    hAf4pos hAflat0
  rw [hσ, ha, hb, hn, hz, hid1, hid2]
  exact WindowKit.child_coeff_band_aux_arith (T'.sigmaFlat k) _ _ _ _ hσk hP1 hP2 hQ1
      hQ2 hρ1 hs1 hs2

/-- The comparison step of `window_gain_lower_of_bands`: along a sweep of `Z` from `-1` to `1` with
the rate band, the amplitude pair `(G, W)` grows at least as fast as the solution with the lowest
coefficients. -/
theorem window_gain_lower_of_bands_aux1 (G W Z P Q ζ : ℝ → ℝ) (t0 tD σk ωm ωp μm μp νm νp : ℝ)
    (hσ : 0 < σk) (ht : t0 < tD)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, ωm * σk ≤ ζ t ∧ ζ t ≤ ωp * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - μm) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + μp) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - νm) * σk ≤ Q t ∧ Q t ≤ (1 + νp) * σk)
    (hωm : 0 < ωm) (hμm : 0 ≤ μm ∧ μm < 1) (hμp : 0 ≤ μp) (hνm : 0 ≤ νm) (hνp : 0 ≤ νp)
    (hZ0 : Z t0 = -1) (hZ1 : Z tD = 1) :
    Fan.GapWindowPert (fun τ ↦ ζ (t0 + τ / σk) / σk) (fun τ ↦ P (t0 + τ / σk) / σk)
      (fun τ ↦ Q (t0 + τ / σk) / σk) (fun τ ↦ Z (t0 + τ / σk)) (fun τ ↦ G (t0 + τ / σk))
      (fun τ ↦ W (t0 + τ / σk)) 1 ωm ωp μm μp νm νp (σk * (tD - t0)) := by
  set φ : ℝ → ℝ := fun τ ↦ t0 + τ / σk with hφ
  have hφd : ∀ τ, HasDerivAt φ (1 / σk) τ := fun τ ↦ by cas
  have hφc : Continuous φ := by rw [hφ]; fun_prop
  have hφIcc : MapsTo φ (Icc 0 (σk * (tD - t0))) (Icc t0 tD) := by
    intro τ hτ
    simp only [hφ, mem_Icc] at hτ ⊢
    constructor
    · have : 0 ≤ τ / σk := div_nonneg hτ.1 hσ.le; linarith
    · have : τ / σk ≤ tD - t0 := by rw [div_le_iff₀ hσ]; linarith
      linarith
  have hφIoo : ∀ τ ∈ Ioo 0 (σk * (tD - t0)), φ τ ∈ Ioo t0 tD := by
    intro τ hτ
    simp only [hφ, mem_Ioo] at hτ ⊢
    constructor
    · have : 0 < τ / σk := div_pos hτ.1 hσ; linarith
    · have : τ / σk < tD - t0 := by rw [div_lt_iff₀ hσ]; linarith
      linarith
  refine
    { X_pos := one_pos
      T_pos := mul_pos hσ (by linarith)
      solves :=
        { cont_z := hcZ.comp hφc.continuousOn hφIcc
          cont_Θ := hcG.comp hφc.continuousOn hφIcc
          cont_W := hcW.comp hφc.continuousOn hφIcc
          dz := fun τ hτ ↦ by
            have h := (hdZ (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
            exact h.congr_deriv (by rw [hφ]; field_simp)
          dΘ := fun τ hτ ↦ by
            have h := (hdG (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
            exact h.congr_deriv (by rw [hφ]; field_simp)
          dW := fun τ hτ ↦ by
            have h := (hdW (φ τ) (hφIoo τ hτ)).comp τ (hφd τ)
            exact h.congr_deriv (by rw [hφ]; field_simp) }
      Ωm_pos := hωm
      band := fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := hband (φ τ) (hφIoo τ hτ)
        exact ⟨by rw [le_div_iff₀ hσ]; exact h1, by rw [div_le_iff₀ hσ]; exact h2⟩
      feed := fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := hfeed (φ τ) (hφIoo τ hτ)
        refine ⟨?_, ?_⟩
        · rw [div_mul_eq_mul_div, le_div_iff₀ hσ]; exact h1
        · rw [div_mul_eq_mul_div, div_le_iff₀ hσ]; exact h2
      torque := fun τ hτ ↦ by
        obtain ⟨h1, h2⟩ := htorque (φ τ) (hφIoo τ hτ)
        exact ⟨by rw [le_div_iff₀ hσ]; exact h1, by rw [div_le_iff₀ hσ]; exact h2⟩
      μm_nonneg := hμm.1
      μm_lt_one := hμm.2
      μp_nonneg := hμp
      νm_nonneg := hνm
      νp_nonneg := hνp
      entry := by show Z (t0 + 0 / σk) = -1; rw [zero_div, add_zero, hZ0]
      exit := by grind }

/-- An abstract growth bound. If `Z` sweeps from `-1` to `1` at a rate in `[ωm, ωp] σ` with
`ωp sqrt ρ ≤ 2.68`, and `(G, W)` solves `G' = P W`, `W' = Q G` from `(1, 0)` with `P (1 + Z^2)` and
`Q` within the given fractions of `σ`, then `log G ≥ 0.634 ρ^(1/2)` at the end and `W / G` ends in
`[0.9, 1.5]`. -/
theorem window_gain_lower_of_bands (G W Z P Q ζ : ℝ → ℝ) (t0 tD σk ρ ωm ωp μm μp νm νp : ℝ)
    (hσ : 0 < σk) (ht : t0 < tD) (hρ : (1e10 : ℝ) ≤ ρ)
    (hcG : ContinuousOn G (Icc t0 tD)) (hcW : ContinuousOn W (Icc t0 tD))
    (hcZ : ContinuousOn Z (Icc t0 tD))
    (hdZ : ∀ t ∈ Ioo t0 tD, HasDerivAt Z (ζ t) t)
    (hdG : ∀ t ∈ Ioo t0 tD, HasDerivAt G (P t * W t) t)
    (hdW : ∀ t ∈ Ioo t0 tD, HasDerivAt W (Q t * G t) t)
    (hband : ∀ t ∈ Ioo t0 tD, ωm * σk ≤ ζ t ∧ ζ t ≤ ωp * σk)
    (hfeed : ∀ t ∈ Ioo t0 tD, (1 - μm) * σk ≤ P t * (1 + Z t ^ 2) ∧
      P t * (1 + Z t ^ 2) ≤ (1 + μp) * σk)
    (htorque : ∀ t ∈ Ioo t0 tD, (1 - νm) * σk ≤ Q t ∧ Q t ≤ (1 + νp) * σk)
    (hωm : 0 < ωm) (hωp : ωp * Real.sqrt ρ ≤ 2.68)
    (hμm : 0 ≤ μm ∧ μm ≤ 1 / 1000) (hμp : 0 ≤ μp ∧ μp ≤ 3 / 200)
    (hνm : 0 ≤ νm ∧ νm ≤ 1 / 125) (hνp : 0 ≤ νp ∧ νp ≤ 1 / 1000)
    (hZ0 : Z t0 = -1) (hZ1 : Z tD = 1) (hG0 : G t0 = 1) (hW0 : W t0 = 0) :
    0.634 * ρ ^ (1 / 2 : ℝ) ≤ Real.log (G tD) ∧ 0 < G tD ∧
    0.9 ≤ W tD / G tD ∧ W tD / G tD ≤ 1.5 := by
  have hw := window_gain_lower_of_bands_aux1 G W Z P Q ζ t0 tD σk ωm ωp μm μp νm νp hσ ht
      hcG hcW hcZ hdZ
    hdG hdW hband hfeed htorque hωm ⟨hμm.1, by linarith [hμm.2]⟩ hμp.1 hνm.1 hνp.1 hZ0 hZ1
  set Tw := σk * (tD - t0) with hTw
  have hs : (1e5 : ℝ) ≤ Real.sqrt ρ := by
    rw [show (1e5 : ℝ) = Real.sqrt
        1e10 by rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hρ
  have hs0 : 0 < Real.sqrt ρ := lt_of_lt_of_le (by norm_num) hs
  have hmid : Tw / 2 ∈ Ioo 0 Tw := ⟨by linarith [hw.T_pos], by linarith [hw.T_pos]⟩
  have hωmp : ωm ≤ ωp := le_trans (hw.band _ hmid).1 (hw.band _ hmid).2
  have hωp0 : 0 < ωp := lt_of_lt_of_le hωm hωmp
  have hωp1 : ωp ≤ 2.68 / Real.sqrt ρ := by rw [le_div_iff₀ hs0]; exact hωp
  have hωp2 : ωp ≤ 1 / 1000 := hωp1.trans (by rw [div_le_iff₀ hs0]; linarith)
  obtain ⟨htrap, hclimb⟩ := Fan.pert_constants ωp μm μp νm νp hωp2 hμm.1 hμm.2 hμp.2
    hνm.2 hνp.2
  have hclimb0 : 0 < Fan.pertClimb 1 μp νm (1 / 50) := lt_of_lt_of_le (by norm_num) hclimb
  have hρ1 : Fan.eigenSlope 1 = Real.sqrt 2 := by unfold Fan.eigenSlope; norm_num
  have hs2 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : 1.414 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have htstar : Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) ≤ 354 := by
    rw [div_le_iff₀ hclimb0, hρ1]; nlinarith
  obtain ⟨-, -, -, -, hT1, -⟩ := Fan.pert_sweep _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
  have hTlong : Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) < Tw := by
    have h1 : 2 * 1 / (2.68 / Real.sqrt ρ) ≤ 2 * 1 / ωp :=
      div_le_div_of_nonneg_left (by norm_num) hωp0 hωp1
    have h2 : 2 * 1 / (2.68 / Real.sqrt ρ) = 2 * Real.sqrt ρ / 2.68 := by field_simp
    have h3 : (354 : ℝ) < 2 * Real.sqrt ρ / 2.68 := by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2.68)]
      linarith only [hs]
    calc Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50) ≤ 354 := htstar
      _ < 2 * Real.sqrt ρ / 2.68 := h3
      _ = 2 * 1 / (2.68 / Real.sqrt ρ) := h2.symm
      _ ≤ 2 * 1 / ωp := h1
      _ ≤ Tw := hT1
  have hΘ0 : 0 < G (t0 + 0 / σk) := by rw [zero_div, add_zero, hG0]; norm_num
  have hW0' : 0 ≤ W (t0 + 0 / σk) := by rw [zero_div, add_zero, hW0]
  have hbelow : W (t0 + 0 / σk) / G (t0 + 0 / σk) ≤ Fan.eigenSlope (Z (t0 + 0 / σk)) + 1 / 50 := by
    rw [zero_div, add_zero, hW0, zero_div]; unfold Fan.eigenSlope; positivity
  obtain ⟨hpos, -, -, hexit, hgain, hΛlo, -, -, -⟩ :=
    Fan.gapWindowPert_capture_growth _ _ _ _ _ _ 1 ωm ωp μm μp νm νp Tw hw
    (1 / 50) (by norm_num) (by norm_num) htrap hclimb0 hTlong hΘ0 hW0' hbelow
  have hTD : t0 + Tw / σk = tD := by rw [hTw, mul_div_cancel_left₀ _ hσ.ne']; ring
  have h00 : t0 + 0 / σk = t0 := by rw [zero_div, add_zero]
  simp only [hTD, h00, hG0, div_one] at hpos hexit hgain
  have hTmem : Tw ∈ Icc 0 Tw := right_mem_Icc.2 hw.T_pos.le
  have hGpos : 0 < G tD := by have := (hpos Tw hTmem).1; rwa [hTD] at this
  refine ⟨?_, hGpos, ?_, ?_⟩
  · set I := ∫ t in (0 : ℝ)..Tw, Fan.gapRate (Z (t0 + t / σk))
    set ts := Fan.eigenSlope 1 / Fan.pertClimb 1 μp νm (1 / 50)
    have hΛ : 1.7627 * Real.sqrt ρ / 2.68 ≤ I := by
      have h1 : 1.7627 / ωp ≤ 2 * arsinh 1 / ωp :=
        div_le_div_of_nonneg_right Fan.two_arsinh_one.1 hωp0.le
      have h2 : 1.7627 / (2.68 / Real.sqrt ρ) ≤ 1.7627 / ωp :=
        div_le_div_of_nonneg_left (by norm_num) hωp0 hωp1
      have h3 : 1.7627 / (2.68 / Real.sqrt ρ) = 1.7627 * Real.sqrt ρ / 2.68 := by field_simp
      calc 1.7627 * Real.sqrt ρ / 2.68 = 1.7627 / (2.68 / Real.sqrt ρ) := h3.symm
        _ ≤ 1.7627 / ωp := h2
        _ ≤ 2 * arsinh 1 / ωp := h1
        _ ≤ I := hΛlo
    have hΛnum : (65000 : ℝ) ≤ 1.7627 * Real.sqrt ρ / 2.68 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2.68)]
      linarith only [hs]
    have hfac : 0.97902 ≤ (1 - μm) * (1 - 1 / 50) := by linarith [hμm.2]
    have hbr : 0 ≤ I - ts := by linarith
    have hkey : 0.97902 * (1.7627 * Real.sqrt ρ / 2.68 - 354) ≤ Real.log (G tD) := by
      calc 0.97902 * (1.7627 * Real.sqrt ρ / 2.68 - 354)
          ≤ 0.97902 * (I - ts) := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
        _ ≤ (1 - μm) * (1 - 1 / 50) * (I - ts) := mul_le_mul_of_nonneg_right hfac hbr
        _ ≤ Real.log (G tD) := hgain
    have hfin : 0.634 * Real.sqrt ρ ≤ 0.97902 * (1.7627 * Real.sqrt ρ / 2.68 - 354) := by
      norm_num at hs ⊢
      linarith only [hs]
    rw [← Real.sqrt_eq_rpow ρ]
    exact hfin.trans hkey
  · rw [hρ1] at hexit
    have := (abs_le.1 hexit).1
    norm_num at this ⊢; linarith
  · rw [hρ1] at hexit
    have := (abs_le.1 hexit).2
    norm_num at this ⊢; linarith

/-- The gain of the free window: at the start of its manoeuvre the child's growth is positive with
`log growth ≥ 0.634 rho k^(1/2)`, its ratio `whatD / growth` lies in `[0.9, 1.5]`, and `childZ` has
reached `1`. -/
theorem window_gain_lower {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ) (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hS : T.State Cg k) (βnext : ℝ) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext)
    (hcond : ∀ s ∈ Icc (T.t k) (T'.manStart (k + 1)), StageRecords Cg Cε T T' k s)
    (hwf : (T'.bg (k + 1) (T'.t (k + 1))).WellFormed)
    (habs10 : Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j)) :
    0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ Real.log (T'.growth (k + 1) (T'.manStart (k + 1))) ∧
    0 < T'.growth (k + 1) (T'.manStart (k + 1)) ∧
    0.9 ≤ T'.whatD (k + 1) (T'.manStart (k + 1)) / T'.growth (k + 1) (T'.manStart (k + 1)) ∧
    T'.whatD (k + 1) (T'.manStart (k + 1)) / T'.growth (k + 1) (T'.manStart (k + 1)) ≤ 1.5 ∧
    T'.childZ k (T'.manStart (k + 1)) = 1 := by
  obtain ⟨hκ, _, ht0D, _, _, _, _, hlay, -, -, -, hψ0, hσpos, -, -⟩ :=
    child_sweep_band_aux_consts Cg Cε T k hk hS βnext c T' hrun hcond habs10
  have hSR := hS.1
  obtain ⟨R, hR⟩ := hrun.kin (k + 1) (by omega) le_rfl
  obtain ⟨hGc, hWc, hODE, hG0, hW0⟩ := child_window_kinematics T k βnext c T' hrun R hR
  obtain ⟨hZc, ζ, hζd, hband⟩ := child_sweep_band Cg Cε T k hk hS βnext c T' hrun hcond hwf habs10
  obtain ⟨hσk, hcoef⟩ := child_coeff_band Cg Cε T k hk hS βnext c T' hrun hcond hwf habs10 R hR
  have hwin := fun t ht ↦ child_sweep_band_aux_window Cg Cε T k hk hS βnext c T' hrun
      hcond habs10 t ht
  have hρ10 : (1e10 : ℝ) ≤ T.rho k := hSR.S7_rho k hk le_rfl
  have hρpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) hρ10
  have hsqσ : ∀ i, T'.sigmaFlat i = Real.sqrt κ * Real.sqrt (T'.Aflat i) :=
    fun i ↦ Real.sqrt_mul hκ.le _
  have hσk_eq : T'.sigmaFlat k = T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k) := by
    rw [hsqσ, hsqσ, mul_assoc, ← Real.sqrt_mul (hlay (k - 1) (by omega)).1.le]
    congr 2
    rw [(hlay k le_rfl).2.1, (hlay (k - 1) (by omega)).2.1]
    unfold TowerData.rho
    field_simp [(hSR.Aflat_pos (k - 1) (by omega)).ne']
  have hsρ : 0 < Real.sqrt (T.rho k) := Real.sqrt_pos.2 hρpos
  have hband' : ∀ t ∈ Ioo (T.t k) (T'.manStart (k + 1)),
      2.0987 / Real.sqrt (T.rho k) * T'.sigmaFlat k ≤ ζ t ∧
      ζ t ≤ 2.6664 / Real.sqrt (T.rho k) * T'.sigmaFlat k := by
    intro t ht
    obtain ⟨h1, h2⟩ := hband t ht
    obtain ⟨hΩup, hΩlo⟩ := (hwin t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2.2.2.2.2.1
    have hΩabs : T'.Omega (k - 1) t ≤ 2.64 * T'.sigmaFlat (k - 1) := le_trans (le_abs_self _) hΩup
    rw [hσk_eq]
    constructor
    · rw [show 2.0987 / Real.sqrt (T.rho k) * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k)) =
        2.0987 * T'.sigmaFlat (k - 1) by field_simp]
      linarith
    · rw [show 2.6664 / Real.sqrt (T.rho k) * (T'.sigmaFlat (k - 1) * Real.sqrt (T.rho k)) =
        2.6664 * T'.sigmaFlat (k - 1) by field_simp]
      linarith
  have hZ0 : T'.childZ k (T.t k) = -1 :=
    (hwin (T.t k) ⟨le_rfl, ht0D.le⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hZ1 : T'.childZ k (T'.manStart (k + 1)) = 1 := by
    have hout := hrun.slope_out
    have hX : TowerData.entryXOf (k + 1) = 1 := by
      unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
    rw [hX, one_mul] at hout
    unfold TowerData.childZ; rw [hout, div_self hψ0.ne']
  have hmain := window_gain_lower_of_bands (T'.growth (k + 1)) (T'.whatD (k + 1)) (T'.childZ k)
    (fun t ↦ (T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.a t) (fun t ↦
      (T'.bg (k + 1) (T'.t (k + 1))).sigma κ * R.b t)
    ζ (T.t k) (T'.manStart (k + 1)) (T'.sigmaFlat k) (T.rho k) (2.0987 / Real.sqrt (T.rho k))
    (2.6664 / Real.sqrt (T.rho k)) (1 / 1000) (3 / 200) (1 / 125) (1 / 1000) hσk ht0D hρ10
      hGc hWc hZc hζd
    (fun t ht ↦ (hODE t ht).1) (fun t ht ↦ (hODE t ht).2) hband'
    (fun t ht ↦ by
      obtain ⟨h1, h2, -, -⟩ := hcoef t ht
      exact ⟨by linarith, by linarith⟩)
    (fun t ht ↦ by
      obtain ⟨-, -, h3, h4⟩ := hcoef t ht
      exact ⟨by linarith, by linarith⟩)
    (div_pos (by norm_num) hsρ)
    (by rw [div_mul_cancel₀ _ hsρ.ne']; norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩
    hZ0 hZ1 hG0 hW0
  obtain ⟨hgain, hpos, hlo, hhi⟩ := hmain
  exact ⟨hgain, hpos, hlo, hhi, hZ1⟩

/-- A gain bound at the start of the manoeuvre persists to the parking time when the growth does not
decrease in between. -/
theorem window_gain_lower_parked {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (ρ : ℝ)
    (hgain : 0.634 * ρ ^ (1 / 2 : ℝ) ≤ Real.log (T'.growth (k + 1) (T'.manStart (k + 1))))
    (hpos : 0 < T'.growth (k + 1) (T'.manStart (k + 1)))
    (hmono : MonotoneOn (T'.growth (k + 1)) (Icc (T'.manStart (k + 1)) (T'.t (k + 1))))
    (hle : T'.manStart (k + 1) ≤ T'.t (k + 1)) :
    0.634 * ρ ^ (1 / 2 : ℝ) ≤ Real.log (T'.growth (k + 1) (T'.t (k + 1))) := by
  have h := hmono (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  exact hgain.trans (Real.log_le_log hpos h)

end Tower
end BoussinesqBlowup
