/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.MemberRuns
import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.ChainStep
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer
public import BoussinesqBlowup.Original.StageStep.NextStage.DressedDrive
import CAS.CEGA

/-!
# The bootstrap over a stage

The step of the bootstrap (`theoremH_chain_at`): if the carried facts hold before a time, the
records and the carried facts hold at that time and a little after. Induction over the interval of
the stage turns it into the records on the whole stage (`theoremH_bootstrap`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- At `t k` the stirrer of a partial run turns at speed at most `1`. -/
private theorem stageDrive_at_park_aux_steer_one {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) :
    |deriv T'.ψ (T.t k)| ≤ 1 := by
  have hA := hrun.1
  have hSR := hD.state.1
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have htk' : T'.t k = T.t k := (hsc1 k le_rfl).1
  have h0k : 0 < T.t k := by
    rw [← hSR.t_zero]
    exact hSR.t_mono (by simp) (by simp)
      (Nat.pos_of_ne_zero (by have := hD.hk; omega))
  have hdiff : DifferentiableAt ℝ T'.ψ (T.t k) := hrun.2.2.2.2.2.2.2.2.2.2.1.1
  have hvel := hS'.1.S9_vel (T'.t k) ⟨by rw [htk']; exact h0k.le, le_rfl⟩
  rw [htk'] at hvel
  rwa [hdiff.derivWithin (uniqueDiffOn_Icc h0k (T.t k) ⟨h0k.le, le_rfl⟩)] at hvel

/-- At the parking time `t k` a partial run with its conditions, partial differential equation rows
and jets has its drive records and the class facts of Theorem R. -/
private theorem stageDrive_at_park {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁)
    (hcond : StageCond T T' k (T.t k)) (hpde : StagePDE Cg T' k (T.t k))
    (hjets : StageJets Cε T' k (T.t k)) :
    StageDrive T T' k (T.t k) ∧ TowerEstimates.TowerData.ClassFacts T' k (T.t k) := by
  have hSR := hD.state.1
  have hk := hD.hk
  have hA := hrun.1
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have htk' : T'.t k = T.t k := (hsc1 k le_rfl).1
  have ht0D : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have hkt₁ : T.t k ≤ t₁ := hrun.2.2.2.1
  have hpin : T'.childC k (T.t k) = -(TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) :=
    hrun.2.2.2.2.2.1
  obtain ⟨hdiffk, -, hd⟩ := hrun.2.2.2.2.2.2.2.2.2.2.1
  have hsteer1 := stageDrive_at_park_aux_steer_one NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
  have hv0 : T'.xiN k (T.t k) ≠ 0 := by
    intro h0
    have h := (hS'.1.W3_stretch k hk le_rfl).1
    rw [htk', h0, norm_zero, mul_zero] at h; linarith
  obtain ⟨hcos0, hsin0, htilt0⟩ := TowerEstimates.tilt_geometry (T'.xiN k (T.t k)) hv0
  have hφ : Complex.arg (⟨T'.xiN k (T.t k) 0, T'.xiN k (T.t k) 1⟩ : ℂ) = Real.pi / 2 := by
    have h := hS'.1.S1_vertical; unfold TowerData.phiAng TowerData.zc at h; rw [htk'] at h; exact h
  have hτ0 : T'.tauTilt k (T.t k) = 0 := by
    unfold TowerData.tauTilt TowerData.zc
    rw [htilt0 (by rw [hφ]; linarith [Real.pi_pos]), hφ]; ring
  have hypos : 0 < ‖T'.xiN k (T.t k)‖ := norm_pos_iff.2 hv0
  have hx0 : T'.xiN k (T.t k) 0 = 0 := by
    have h := hcos0; rw [hφ, Real.cos_pi_div_two, mul_zero] at h; exact h
  have hx1 : T'.xiN k (T.t k) 1 = ‖T'.xiN k (T.t k)‖ := by
    have h := hsin0; rw [hφ, Real.sin_pi_div_two, mul_one] at h; exact h
  have hvert : T'.xiN k (T.t k) = ‖T'.xiN k (T.t k)‖ • e 1 := by
    ext i; fin_cases i
    · simp [e, hx0]
    · simp only [Fin.mk_one, Fin.isValue, e, PiLp.smul_apply, PiLp.single_eq_same,
          smul_eq_mul, mul_one]; exact hx1
  have hΩk : T'.Omega k (T.t k) = 0 := by have h := hS'.1.S1_sign.2; rwa [htk'] at h
  obtain ⟨R, hR, -⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2 (k + 1) (by omega) le_rfl
  have htInk1 : T'.tIn (k + 1) = T.t k := by
    change T'.t (k + 1 - 1) = T.t k; rw [show k + 1 - 1 = k from rfl, htk']
  have hM := Evolution.reg_solOp_size_aux_M (T'.P (k + 1))
  have hxiR : R.xiN (T'.tIn (k + 1)) = T'.xiN (k + 1) (T'.tIn (k + 1)) := by
    have hmem : T'.tIn (k + 1) ∈ Icc (T'.tIn (k + 1)) t₁ := ⟨le_rfl, by rw [htInk1]; exact hkt₁⟩
    have hX : Analysis.Poly.eval (R.Xt (T'.tIn (k + 1))) = T'.X (k + 1) (T'.tIn (k + 1)) := by
      funext x; exact hR.X_eq _ hmem x
    rw [TowerData.xiN, ite_eq_right (by omega), RecipeKin.xiN, Layer.xiN,
        TowerEstimates.TowerData.reduced_amplitude_exact_aux_linVec, hX]
  have hξin : T'.xiN (k + 1) (T.t k) = (T'.bg (k + 1) t₁).seedDir := by
    rw [← htInk1, ← hxiR]; exact xiN_tIn_eq_seedDir (T'.bg (k + 1) t₁) (T'.P (k + 1)).M
        hM R.Xt R.phase
  have hξ00 : T'.xiN (k + 1) (T.t k) 0 = 1 := by
    rw [hξin]
    have hframe : T'.frameAt (k + 1) = 0 := by
      unfold TowerData.frameAt
      rw [ite_eq_right (by omega), show k + 1 - 1 = k from rfl, htInk1]
      have hx : T'.xiN k (T.t k) = (pd 0 (T'.X k (T.t k)) 0) • e 0 +
          (pd 1 (T'.X k (T.t k)) 0) • e 1 := by
        unfold TowerData.xiN; rw [ite_eq_right (by omega)]
      have h0 : pd 0 (T'.X k (T.t k)) 0 = 0 := by
        have := congrArg (fun v : R2 ↦ v 0) hx; simp [e] at this
        linarith [hx0]
      have h1 : pd 1 (T'.X k (T.t k)) 0 = T'.xiN k (T.t k) 1 := by
        have := congrArg (fun v : R2 ↦ v 1) hx; simp [e] at this; linarith
      rw [h0, h1]
      have : (⟨0, T'.xiN k (T.t k) 1⟩ : ℂ) = ((T'.xiN k (T.t k) 1 : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [this, Complex.arg_real_mul _ (by rw [hx1]; exact hypos), Complex.arg_I]; ring
    have hX : TowerData.entryXOf (k + 1) = 1 := by
      unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
    change (Background.seedDir (T'.bg (k + 1) t₁)) 0 = 1
    unfold Background.seedDir Background.e1' Background.e2'
    change (frameE1 (T'.frameAt (k + 1)) - TowerData.entryXOf (k + 1) •
        frameE2 (T'.frameAt (k + 1))) 0 = 1
    rw [hframe, hX]; simp [frameE1, frameE2, e]
  have hlevel : 0 < inner ℝ (perp (T'.xiN (k + 1) (T.t k))) (T'.xiN k (T.t k)) := by
    rw [hvert, inner_smul_right,
        (WindowKit.child_sweep_band_aux_frame (T'.xiN (k + 1) (T.t k))).1, hξ00, mul_one]
    exact hypos
  have htsI : T.t k ∈ Icc (T.t k) t₁ := ⟨le_rfl, hkt₁⟩
  have hrecI : ∀ s ∈ Icc (T.t k) (T.t k), StageCond T T' k s ∧ StagePDE Cg T' k s ∧
      StageJets Cε T' k s := by
    grind
  have hsteer : |deriv T'.ψ (T.t k)| ≤ 0.02 :=
    chain_drive_classfacts_aux_rate_window0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      (T.t k) htsI hrecI
      (fun h ↦ absurd h (not_le.2 ht0D)) (T.t k) ⟨le_rfl, le_min le_rfl ht0D.le⟩ hd
  have hσ0 : ∀ i, 0 ≤ T.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have hσ0' : ∀ i, 0 ≤ T'.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  refine ⟨⟨fun _ _ ↦ ?_, fun h ↦ absurd h (not_le.2 ht0D), fun h ↦ absurd h (not_le.2 ht0D), hlevel,
    fun h ↦ absurd h (not_le.2 ht0D), fun _ h ↦ absurd h (not_le.2 ht0D), fun u hu ↦
      ?_, fun u hu h _ ↦ ?_, fun u hu ↦ ?_⟩,
    ⟨fun t' ht' ↦ ?_, ⟨htk'.le, fun h ↦ absurd h (not_le.2 ht0D)⟩, ?_, fun t' ht' ↦
      ?_, fun t' ht' ↦ ?_, ?_⟩⟩
  · have : 0 ≤ 1.09 / T.sigmaFlat (k - 1) := div_nonneg (by norm_num) (hσ0 _); linarith
  · have hu' : u = T.t k := le_antisymm hu.2 hu.1
    exact ⟨fun _ ↦ by rw [hu', hpin], fun h ↦ absurd (h.trans hu.2) (not_le.2 ht0D)⟩
  · exact absurd (h.trans hu.2) (not_le.2 ht0D)
  · rw [le_antisymm hu.2 hu.1]; exact hsteer.trans (by norm_num)
  · have ht'' : t' = T.t k := le_antisymm ht'.2 (htk' ▸ ht'.1)
    exact ⟨fun _ ↦ by rw [ht'']; exact hτ0, fun h ↦ absurd (h.trans ht'.2) (not_le.2 ht0D)⟩
  · rw [min_eq_left ht0D.le, htk', sub_self]; exact div_nonneg (by norm_num) (hσ0' _)
  · have ht'' : t' = T.t k := le_antisymm ht'.2 (htk' ▸ ht'.1)
    rw [ht'', hΩk]; exact ⟨le_rfl, by have := hσ0' k; positivity⟩
  · have ht'' : t' = T.t k := le_antisymm ht'.2 (htk' ▸ ht'.1)
    rw [ht'']; exact hsteer1
  · exact ⟨by rw [htk']; exact hdiffk, hdiffk⟩

/-- The length bound of the bootstrap: if the free part takes at most `1.09 / sigmaFlat (k - 1)` and
the parent's gradient stays close to its flat value, then `ts - t k ≤ e^0.0022 varsigma k`. -/
private theorem theoremH_chain_at_aux_len {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hcond : StageCond T T' k ts)
    (hlen : (min ts (T'.manStart (k + 1)) - T.t k ≤ 1.09 / T.sigmaFlat (k - 1)) ∧
      (T'.manStart (k + 1) < ts → T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.Aflat k)) :
    ts - T.t k ≤ Real.exp 0.0022 * T'.varsigma k := by
  have hSR := hD.state.1
  have hk := hD.hk
  have hκ := hD.kpos
  have hA := hrun.1
  obtain ⟨hsc1, _, hsc3, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  rw [hsc3 k le_rfl]
  have hAk : 0 < T.Aflat k := hSR.Aflat_pos k le_rfl
  have hAk1 : 0 < T.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (by omega)
  have hfk : 0 < T.frakA k := mul_pos hκ hAk
  have hfk1 : 0 < T.frakA (k - 1) := mul_pos hκ hAk1
  have hρk : 0 < T.rho k := by
    unfold TowerData.rho; exact div_pos hAk hAk1
  have hθpos : 0 < T.steerSched (k + 1) := (steerSched_pos T k hfk hρk (T'.P (k + 1)) hrun.2.2.1).1
  have hσ1 : 1.09 / T.sigmaFlat (k - 1) = 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
    unfold TowerData.sigmaFlat
    rw [Real.rpow_neg hfk1.le, Real.sqrt_eq_rpow, div_eq_mul_inv]; rfl
  have hvs : T.varsigma k = 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
      3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ)) := rfl
  have hT2 : 0 ≤ 3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ)) := by positivity
  have hT1 : 0 ≤ 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by positivity
  have he22 : (1 : ℝ) ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  have hwin := hlen.1
  rw [hσ1] at hwin
  rcases le_or_gt ts (T'.manStart (k + 1)) with hle | hlt
  · rw [min_eq_left hle] at hwin
    rw [hvs, mul_add]
    have hW : 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) ≤
        Real.exp 0.0022 * (1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ))) := by
      nlinarith
    have hZ : 0 ≤ Real.exp 0.0022 * (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) :=
      mul_nonneg (Real.exp_pos _).le hT2
    exact (hwin.trans hW).trans (le_add_of_nonneg_right hZ)
  · have hms := hlt.le
    rw [min_eq_right hms] at hwin
    have hel := helapsed hms
    have hAms := hlen.2 hlt
    have hmst1 : T'.manStart (k + 1) ≤ t₁ := hms.trans hts.2
    have hpin := (hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hmst1).1
    have hψeq : T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ)) := by
      change (T'.P (k + 1)).steer * (T'.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
      rw [hrun.2.2.1, hpin]; rfl
    have hσk : T'.sigmaFlat k = Real.sqrt (T.frakA k) := by
      rw [(hsc1 k le_rfl).2.2.2.2.2.2.2.1]; unfold TowerData.sigmaFlat TowerData.frakA; rfl
    have htkms : T.t k ≤ T'.manStart (k + 1) := le_of_lt hrun.2.2.2.2.1
    have hApos : 0 < T'.Agrad k (T'.manStart (k + 1)) := by
      have h1 := (hcond.2.2.2.2.1 (T'.manStart (k + 1)) ⟨htkms, hms⟩).1
      have hAf : 0 < T'.Aflat k := by rw [(hsc1 k le_rfl).2.2.2.2.1]; exact hAk
      rw [le_div_iff₀ hAf] at h1
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) h1
    have ham : 0 < κ * T'.Agrad k (T'.manStart (k + 1)) := mul_pos hκ hApos
    have ham_le : κ * T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.frakA k := by
      unfold TowerData.frakA; nlinarith [hκ.le]
    have hr : (Real.exp 0.0064 * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
        (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ham ham_le (by norm_num)
    have hsplit : (Real.exp 0.0064 * T.frakA k) ^ (-(1 / 3 : ℝ)) =
        Real.exp (-(0.0064 / 3)) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]; norm_num
    have hψlo : T.steerSched (k + 1) * (Real.exp (-(0.0064 / 3)) * T.frakA k ^ (-(1 / 3 : ℝ))) ≤
        T'.psi0 (k + 1) := by
      rw [hψeq, ← hsplit]; exact mul_le_mul_of_nonneg_left hr hθpos.le
    have hX : 0 < T'.psi0 (k + 1) * T'.sigmaFlat k := by
      rw [hσk]; exact mul_pos (lt_of_lt_of_le
          (by have := Real.rpow_pos_of_pos hfk (-(1/3 : ℝ)); positivity) hψlo)
        (Real.sqrt_pos.2 hfk)
    have hdur : ts - T'.manStart (k + 1) ≤ 3.8 / (T'.psi0 (k + 1) * T'.sigmaFlat k) := by
      rw [le_div_iff₀ hX]; exact hel
    have hkey : 3.8 / (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤
        Real.exp (0.0064 / 3) * (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) := by
      rw [div_le_iff₀ hX]
      have hid : Real.exp (0.0064 / 3) *
          (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) *
          (T.steerSched (k + 1) * (Real.exp (-(0.0064 / 3)) * T.frakA k ^ (-(1 / 3 : ℝ))) *
            Real.sqrt (T.frakA k)) = 3.8 := by
        have h1 : T.frakA k ^ (-(1 / 6 : ℝ)) *
            (T.frakA k ^ (-(1 / 3 : ℝ)) * Real.sqrt (T.frakA k)) = 1 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hfk, ← Real.rpow_add hfk]; norm_num
        have h2 : Real.exp (0.0064 / 3) * Real.exp (-(0.0064 / 3)) = 1 := by
          rw [← Real.exp_add]; norm_num
        field_simp
        nlinarith [h1, h2, Real.rpow_pos_of_pos hfk (-(1/6 : ℝ)),
            Real.rpow_pos_of_pos hfk (-(1/3 : ℝ)),
            Real.sqrt_pos.2 hfk,
          Real.exp_pos (0.0064/3), Real.exp_pos (-(0.0064/3))]
      calc (3.8 : ℝ) = Real.exp (0.0064 / 3) *
            (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) *
            (T.steerSched (k + 1) * (Real.exp (-(0.0064 / 3)) * T.frakA k ^ (-(1 / 3 : ℝ))) *
              Real.sqrt (T.frakA k)) := hid.symm
        _ ≤ Real.exp (0.0064 / 3) * (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) *
            (T'.psi0 (k + 1) * T'.sigmaFlat k) := by
            rw [hσk]
            refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hψlo (Real.sqrt_nonneg _)) ?_
            exact mul_nonneg (Real.exp_pos _).le hT2
    have he3 : Real.exp (0.0064 / 3) ≤ Real.exp 0.0022 := Real.exp_le_exp.2 (by norm_num)
    rw [hvs]
    have h1 : ts - T.t k = (T'.manStart (k + 1) - T.t k) + (ts - T'.manStart (k + 1)) := by ring
    rw [h1, mul_add]
    have hB := (hdur.trans hkey).trans (mul_le_mul_of_nonneg_right he3 hT2)
    have hW : 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) ≤
        Real.exp 0.0022 * (1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ))) := by
      have := mul_le_mul_of_nonneg_right he22 hT1; linarith
    exact add_le_add (hwin.trans hW) hB

/-- The parked amplitudes of the built layers: `|Theta m (t m)| = θpark`, with the sign `sgnAmp`. -/
private theorem theoremH_chain_at_aux_parked {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) :
    ∀ m, 1 ≤ m → m ≤ k → |T'.Theta m (T'.t m)| = (T'.P m).thetaPark ∧ 0 < (T'.P m).thetaSeed ∧
      T'.Theta m (T'.t m) = TowerData.sgnAmp * (T'.P m).thetaPark := by
  intro m hm hmk
  have hS' : T'.State Cg k := state_transport Cg T T' k hrun.1 hD.state
  obtain ⟨tv, -, -, -, -, -, -, hΛ⟩ := hS'.2.birth m hm hmk
  have hm0 : m ≠ 0 := by omega
  have hNm : 0 < T'.N (m - 1) := by
    unfold TowerData.N; split_ifs
    · rw [hrun.1.base]; exact T.base.N0_pos
    · exact Real.exp_pos _
  have hramp : T'.ramp m (T'.t m) = 1 := by
    unfold TowerData.ramp; apply Pr.hw.one
    have hre := hS'.1.ramp_end m hm hmk
    have h1 : (T'.N (m - 1))⁻¹ ≤ T'.t m - T'.tIn m := by linarith
    calc (1 : ℝ) = T'.N (m - 1) * (T'.N (m - 1))⁻¹ := by rw [mul_inv_cancel₀ hNm.ne']
      _ ≤ T'.N (m - 1) * (T'.t m - T'.tIn m) := mul_le_mul_of_nonneg_left h1 hNm.le
  set p := T'.P m
  have hβ : 0 < p.β := by
    have := hS'.1.beta_dyadic m m hm le_rfl hmk; exact this.1
  have hden : (0 : ℝ) < (p.m0 : ℝ) + p.β := by positivity
  have hNp : 0 < p.N := p.N_pos
  have hexpΛ : Real.exp p.Λ = p.N ^ ((p.m0 : ℝ) + p.β) := by
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have hkey : p.thetaSeed * T'.growth m (T'.t m) = p.thetaPark := by
    rw [← hΛ, hexpΛ]
    unfold LayerParams.thetaSeed LayerParams.thetaPark
    rw [← Real.rpow_add hNp]; congr 1; ring
  have hΘ : T'.Theta m (T'.t m) = TowerData.sgnAmp * p.thetaPark := by
    unfold TowerData.Theta; rw [ite_eq_right hm0, hramp, ← hkey]; ring
  have hpark : 0 < p.thetaPark := p.thetaPark_pos
  refine ⟨?_, hseed, hΘ⟩
  rw [hΘ]; unfold TowerData.sgnAmp; rw [abs_mul]; simp [abs_of_pos hpark]

/-- At a time `s > t k` where the carried facts hold before, the records and the class facts hold.
-/
private theorem theoremH_chain_at_aux_pointwise {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (s : ℝ)
    (hs : s ∈ Icc (T.t k) t₁) (htks : T.t k < s)
    (helapsed : T'.manStart (k + 1) ≤ s →
      (s - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k s ≤ sv + c.D + 1 / 20)
    (hcond : ∀ u ∈ Icc (T.t k) s, StageCond T T' k u)
    (hsteer : ∀ u ∈ Icc (T.t k) s, |deriv T'.ψ u| ≤ 1)
    (hH1 : ∀ u ∈ Icc (T.t k) s, StageH1 Cg T T' k u) (hH2 : ∀ u ∈ Icc (T.t k) s, StageH2 T' k u)
    (hamp : ∀ u ∈ Icc (T.t k) s, StageAmp T T' k u)
    (hlen : (min s (T'.manStart (k + 1)) - T.t k ≤ 1.09 / T.sigmaFlat (k - 1)) ∧
      (T'.manStart (k + 1) < s → T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.0064 * T.Aflat k)) :
    StageRecords Cg Cε T T' k s ∧ TowerEstimates.TowerData.ClassFacts T' k s := by
  have hSR := hD.state.1
  have hk := hD.hk
  have hκ := hD.kpos
  have hA := hrun.1
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have htk' : T'.t k = T.t k := (hsc1 k le_rfl).1
  have htle : ∀ j, j ≤ k → T'.t j ≤ T'.t k := fun j hj ↦ by
    rw [(hsc1 j hj).1, htk']; exact hSR.t_mono.monotoneOn (by simpa using hj) (by simp) hj
  have hCex : ∀ m, ∃ C : ℝ, (1 ≤ m → m ≤ k → 0 < C ∧ 2 * C ≤ (T.P m).gauge (Cg (T.P m).β) ∧
      T.H1m m C (T.t m) ∧
      T.H1m m (1.05 * C) (T.t k)) := by
    intro m
    by_cases h : 1 ≤ m ∧ m ≤ k
    · obtain ⟨C, hC⟩ := hD.state.2.H1own m h.1 h.2
      exact ⟨C, fun _ _ ↦ hC⟩
    · exact ⟨1, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose C hC using hCex
  have hBex : ∀ m, ∃ tv : ℝ, (1 ≤ m → m ≤ k → T'.tIn m < tv ∧ tv < T'.t m ∧
      (∀ t' ∈ Icc (T'.tIn m) (T'.tIn m + (T'.N (m - 1))⁻¹),
        ‖T'.Rhat m t' (T'.tIn m)‖ ≤ Real.exp 3) ∧
      MonotoneOn (T'.growth m) (Icc tv (T'.t m)) ∧ (∀ t' ∈ Ico tv (T'.t m), 0 < T'.whatD m t') ∧
      T'.whatD m (T'.t m) = 0 ∧ Real.exp (T'.P m).Λ = T'.growth m (T'.t m)) := by
    intro m
    by_cases h : 1 ≤ m ∧ m ≤ k
    · obtain ⟨tv, htv⟩ := hS'.2.birth m h.1 h.2
      exact ⟨tv, fun _ _ ↦ htv⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose tv htv using hBex
  have hpark := theoremH_chain_at_aux_parked NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
  have hX : 0 ≤ T'.psi0 (k + 1) * T'.sigmaFlat k := by
    have hρk : 0 < T.rho k := by
      unfold TowerData.rho; exact div_pos (hSR.Aflat_pos k le_rfl)
          (hSR.Aflat_pos (k - 1) (by omega))
    have hψ : 0 < T'.psi0 (k + 1) :=
      (steerSched_pos T k (mul_pos hκ (hSR.Aflat_pos k le_rfl)) hρk (T'.P (k + 1)) hrun.2.2.1).2
    exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
  have helapsed_u : ∀ u, u ≤ s → T'.manStart (k + 1) ≤ u →
      (u - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8 := by
    intro u hus hmu
    have h1 := helapsed (hmu.trans hus)
    have h2 : (u - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤
        (s - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
    linarith
  have hlen_u : ∀ u ∈ Icc (T.t k) s, u - T.t k ≤ Real.exp 0.0022 * T'.varsigma k := by
    intro u hu
    refine theoremH_chain_at_aux_len NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun u
        ⟨hu.1, hu.2.trans hs.2⟩
      (fun hmu ↦ helapsed_u u hu.2 hmu) (hcond u hu) ⟨?_, fun hlt ↦ hlen.2 (hlt.trans_le hu.2)⟩
    exact le_trans (by have := min_le_min hu.2 (le_refl (T'.manStart (k + 1))); linarith) hlen.1
  have hampAt : ∀ u ∈ Icc (T.t k) s, ∀ m, 1 ≤ m → m ≤ k → ∀ v ∈ Icc (T'.tIn m) u,
      0 ≤ T'.growth m v ∧ T'.growth m v * (T'.P m).thetaSeed ≤ 2 * (T'.P m).thetaPark := by
    intro u hu m hm hmk v hv
    obtain ⟨habs, hseed, hΘm⟩ := hpark m hm hmk
    rcases le_or_gt v (T.t k) with hvk | hvk
    · obtain ⟨R, hK, hAmpR, -⟩ := hS'.2.kin m hm hmk
      have hvJ : v ∈ Icc (T'.tIn m) (T'.t k) := ⟨hv.1, by rw [htk']; exact hvk⟩
      have h := hAmpR v hvJ
      have hg : R.growth v = T'.growth m v := by
        change R.Rhat v (T'.tIn m) (e 0) 0 = T'.Rhat m v (T'.tIn m) (e 0) 0
        rw [hK.Rhat_eq (T'.tIn m) ⟨le_rfl, hv.1.trans hvJ.2⟩ v hvJ]
      rw [hg] at h; exact h
    · obtain ⟨hr1, hr2⟩ := hamp u hu m hm hmk v ⟨hvk.le, hv.2⟩
      have hm0 : m ≠ 0 := by omega
      have hNm : 0 < T'.N (m - 1) := by
        unfold TowerData.N; split_ifs
        · rw [hA.base]; exact T.base.N0_pos
        · exact Real.exp_pos _
      have hramp : T'.ramp m v = 1 := by
        unfold TowerData.ramp; apply Pr.hw.one
        have hre := hS'.1.ramp_end m hm hmk
        have htm : T'.t m ≤ v := (htle m hmk).trans (by rw [htk']; exact hvk.le)
        have h1 : (T'.N (m - 1))⁻¹ ≤ v - T'.tIn m := by linarith
        calc (1 : ℝ) = T'.N (m - 1) * (T'.N (m - 1))⁻¹ := by rw [mul_inv_cancel₀ hNm.ne']
          _ ≤ T'.N (m - 1) * (v - T'.tIn m) := mul_le_mul_of_nonneg_left h1 hNm.le
      have hΘv : T'.Theta m v = TowerData.sgnAmp * ((T'.P m).thetaSeed * T'.growth m v) := by
        unfold TowerData.Theta; rw [ite_eq_right hm0, hramp]; ring
      have hpark_pos : 0 < (T'.P m).thetaPark := by
        have : 0 < |T'.Theta m (T'.t m)| := by
          rw [habs]; unfold LayerParams.thetaPark LayerParams.N; exact Real.rpow_pos_of_pos
              (Real.exp_pos _) _
        rwa [habs] at this
      have hratio : T'.Theta m v / T'.Theta m (T'.t m) =
          (T'.P m).thetaSeed * T'.growth m v / (T'.P m).thetaPark := by
        rw [hΘv, hΘm]; unfold TowerData.sgnAmp; field_simp
      rw [hratio] at hr1 hr2
      rw [le_div_iff₀ hpark_pos] at hr1
      rw [div_le_iff₀ hpark_pos] at hr2
      have he1 : 0 < Real.exp (-2e-8 : ℝ) := Real.exp_pos _
      have he2 : Real.exp (2e-8 : ℝ) ≤ 2 := by cega
      constructor
      · have hsg : 0 < (T'.P m).thetaSeed * T'.growth m v := lt_of_lt_of_le
            (mul_pos he1 hpark_pos) hr1
        exact (pos_of_mul_pos_right hsg hseed.le).le
      · rw [mul_comm]; nlinarith [hpark_pos]
  have hpde : ∀ u ∈ Icc (T.t k) s, StagePDE Cg T' k u ∧ StageSizes Cg T' k u := by
    intro u hu
    have huI : u ∈ Icc (T.t k) t₁ := ⟨hu.1, hu.2.trans hs.2⟩
    refine chain_pde NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' u huI (fun u' hu' ↦
        hcond u' ⟨hu'.1, hu'.2.trans hu.2⟩)
      (fun u' hu' ↦ hsteer u' ⟨hu'.1, hu'.2.trans hu.2⟩) (hlen_u u hu) (fun m ↦ 1.1 * C m)
      (fun m hm hmk ↦ by have := (hC m hm hmk).1; positivity)
      (fun m hm hmk ↦ by rw [(hsc1 m hmk).2.2.1]; linarith [(hC m hm hmk).1, (hC m hm hmk).2.1])
      (fun m hm hmk ↦ hH1 u hu m hm hmk (C m) (hC m hm hmk).1 (hC m hm hmk).2.1
        (hC m hm hmk).2.2.1 (hC m hm hmk).2.2.2)
      (fun m hm hmk ↦ hH2 u hu m hm hmk) (fun m hm hmk v hv ↦ hampAt u hu m hm hmk v hv) tv
      (fun m hm hmk ↦ ⟨(htv m hm hmk).1, (htv m hm hmk).2.1⟩) (fun m hm hmk ↦ (htv m hm hmk).2.2.1)
      (fun m hm hmk ↦ ⟨(htv m hm hmk).2.2.2.1, (htv m hm hmk).2.2.2.2.1,
        (htv m hm hmk).2.2.2.2.2.1⟩)
      (fun m hm hmk ↦ (htv m hm hmk).2.2.2.2.2.2)
  have hjets : ∀ u ∈ Icc (T.t k) s, StageJets Cε T' k u := fun u hu ↦
    chain_jets NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' u ⟨hu.1, hu.2.trans hs.2⟩
      (fun u' hu' ↦ hcond u' ⟨hu'.1, hu'.2.trans hu.2⟩) (hpde u hu)
  have hcross : ∀ u ∈ Icc (T.t k) s, T'.LeverCross (T'.epsJ Cε) k u := fun u hu ↦
    chain_cross NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun u
      ⟨hu.1, hu.2.trans hs.2⟩ (hpde u hu)
  have hwf :=
    (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun s ⟨htks, hs.2⟩
        (fun u hu ↦ (hpde u hu).1)).1
  obtain ⟨hdrive, hclass⟩ :=
    chain_drive NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun s hs helapsed hov
    (fun u hu ↦ ⟨hcond u hu, (hpde u hu).1, hjets u hu⟩) hwf hcross
  exact ⟨⟨hcond s ⟨hs.1, le_rfl⟩, hdrive, (hpde s ⟨hs.1, le_rfl⟩).1, (hpde s ⟨hs.1, le_rfl⟩).2,
      hjets s ⟨hs.1, le_rfl⟩⟩,
    hclass⟩

/-- The carried bounds pass to the limit at `ts`: stirrer speed, propagator and Jacobian bounds,
amplitudes and the length bounds. -/
private theorem theoremH_chain_at_aux_limits {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : ControlMember flatScheme) (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (htk : T.t k < ts)
    (ht0 : 0 ≤ T.t k) (htin : ∀ m, 1 ≤ m → m ≤ k → T'.tIn m ≤ T.t k)
    (hweak : ∀ s ∈ Ico (T.t k) ts, StageCarried Cg T T' k s)
    (hcont : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
      ContinuousOn (T'.growth m) (Icc (T.t k) t₁) ∧
      ContinuousOn (fun u ↦ ‖T'.xi m u‖) (Icc (T.t k) t₁) ∧
      ContinuousOn (T'.Agrad m) (Icc (T.t k) t₁)) :
    |deriv T'.ψ ts| ≤ 1 ∧ StageH1 Cg T T' k ts ∧ StageH2 T' k ts ∧ StageAmp T T' k ts ∧
    (min ts (T'.manStart (k + 1)) - T.t k ≤ 1.09 / T.sigmaFlat (k - 1)) ∧
    (T'.manStart (k + 1) < ts → T'.Agrad k (T'.manStart (k + 1)) ≤
        Real.exp 0.0064 * T.Aflat k) := by
  obtain ⟨_, -, -, _, -, -, -, -, -, hsmooth, ⟨hdiffk, hdifft₁, -⟩, _, -, _⟩ := id hrun
  have hsub : Icc (T.t k) t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc ht0 le_rfl
  have htsI : ts ∈ Icc (T.t k) t₁ := hts
  have pick : ∀ u, u < ts → ∃ s ∈ Ico (T.t k) ts, u ≤ s := fun u hu ↦
    ⟨max u (T.t k), ⟨le_max_right _ _, max_lt hu htk⟩, le_max_left _ _⟩
  have hψ1 : |deriv T'.ψ ts| ≤ 1 := by
    have hdiff : ∀ u ∈ Icc (T.t k) t₁, DifferentiableAt ℝ T'.ψ u := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with h1 | h1
      · rw [← h1]; exact hdiffk
      rcases eq_or_lt_of_le hu.2 with h2 | h2
      · rw [h2]; exact hdifft₁
      exact ((hsmooth.differentiableOn (by simp)) u (hsub hu)).differentiableAt
          (Icc_mem_nhds (ht0.trans_lt h1) h2)
    have hcd : ContinuousOn (derivWithin T'.ψ (Icc 0 t₁)) (Icc 0 t₁) :=
      hsmooth.continuousOn_derivWithin
        (uniqueDiffOn_Icc (ht0.trans_lt (htk.trans_le hts.2))) (by simp)
    have heq : ∀ u ∈ Icc (T.t k) t₁, deriv T'.ψ u = derivWithin T'.ψ (Icc 0 t₁) u := fun u hu ↦
      ((hdiff u hu).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc (ht0.trans_lt (htk.trans_le hts.2)) u (hsub hu))).symm
    have hc : ContinuousWithinAt (fun u ↦ |deriv T'.ψ u|) (Icc (T.t k) ts) ts := by
      have h1 : ContinuousOn (fun u ↦ |derivWithin T'.ψ (Icc 0 t₁) u|) (Icc (T.t k) t₁) :=
        (continuous_abs.comp_continuousOn hcd).mono hsub
      have h2 : ContinuousOn (fun u ↦ |deriv T'.ψ u|) (Icc (T.t k) t₁) :=
        h1.congr fun u hu ↦ by rw [heq u hu]
      exact chain_closed_aux_cwa h2 le_rfl htsI
    exact chain_closed_aux_le_of_Ico (f := fun u ↦ |deriv T'.ψ u|) htk hc fun u hu ↦
        (hweak u hu).2.1
  have slice1 : ∀ {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {lo : ℝ}, lo ≤ T.t k →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc lo t₁ ×ˢ Icc lo t₁) →
      ∀ s' ∈ Icc lo t₁, ContinuousOn (fun u ↦ ‖F u s'‖) (Icc (T.t k) t₁) := by
    intro F lo hlo hF s' hs'
    have hmaps : MapsTo (fun u : ℝ ↦ (u, s')) (Icc (T.t k) t₁) (Icc lo t₁ ×ˢ Icc lo t₁) :=
      fun u hu ↦ ⟨⟨hlo.trans hu.1, hu.2⟩, hs'⟩
    exact (hF.comp (continuousOn_id.prodMk continuousOn_const) hmaps).norm
  have slice2 : ∀ {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {lo : ℝ}, lo ≤ T.t k →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc lo t₁ ×ˢ Icc lo t₁) →
      ∀ u ∈ Icc lo t₁, ContinuousOn (fun s' ↦ ‖F u s'‖) (Icc (T.t k) t₁) := by
    intro F lo hlo hF u hu
    have hmaps : MapsTo (fun s' : ℝ ↦ (u, s')) (Icc (T.t k) t₁) (Icc lo t₁ ×ˢ Icc lo t₁) :=
      fun s hs ↦ ⟨hu, ⟨hlo.trans hs.1, hs.2⟩⟩
    exact (hF.comp (continuousOn_const.prodMk continuousOn_id) hmaps).norm
  have diag : ∀ {F : ℝ → ℝ → (R2 →L[ℝ] R2)} {lo : ℝ}, lo ≤ T.t k →
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc lo t₁ ×ˢ Icc lo t₁) →
      ContinuousOn (fun u ↦ ‖F u u‖) (Icc (T.t k) t₁) := by
    intro F lo hlo hF
    have hmaps : MapsTo (fun u : ℝ ↦ (u, u)) (Icc (T.t k) t₁) (Icc lo t₁ ×ˢ Icc lo t₁) :=
      fun u hu ↦ ⟨⟨hlo.trans hu.1, hu.2⟩, ⟨hlo.trans hu.1, hu.2⟩⟩
    exact (hF.comp (continuousOn_id.prodMk continuousOn_id) hmaps).norm
  have hH1 : StageH1 Cg T T' k ts := by
    intro m hm1 hm C hC0 hCg h1 h2 s' hs' u hu
    obtain ⟨hRc, -, hGc, -, -⟩ := hcont m hm1 hm
    have htin' := htin m hm1 hm
    have early : ∀ s'' u', T'.tIn m ≤ s'' → s'' ≤ u' → u' < ts →
        ‖T'.Rhat m u' s''‖ * T'.growth m s'' ≤ 1.1 * C * T'.growth m u' := by
      intro s'' u' h1' h2' h3'
      obtain ⟨s, hs, hus⟩ := pick u' h3'
      exact (hweak s hs).2.2.1 m hm1 hm C hC0 hCg h1 h2 s'' ⟨h1', h2'.trans hus⟩ u' ⟨h2', hus⟩
    rcases eq_or_lt_of_le hu.2 with hut | hut
    · rw [hut]
      rcases eq_or_lt_of_le hs'.2 with hst | hst
      · rw [hst]
        have hf : ContinuousWithinAt (fun v ↦
            ‖T'.Rhat m v v‖ * T'.growth m v - 1.1 * C * T'.growth m v)
            (Icc (T.t k) ts) ts :=
          chain_closed_aux_cwa (((diag htin' hRc).mul hGc).sub (continuousOn_const.mul hGc))
            le_rfl htsI
        have := chain_closed_aux_le_of_Ico (f := fun v ↦
            ‖T'.Rhat m v v‖ * T'.growth m v - 1.1 * C * T'.growth m v)
          (c := 0) htk hf fun v hv ↦ by
          have := early v v (htin'.trans hv.1) le_rfl hv.2; linarith
        linarith
      · have hlo : max s' (T.t k) < ts := max_lt hst htk
        have hs'I : s' ∈ Icc (T'.tIn m) t₁ := ⟨hs'.1, hs'.2.trans hts.2⟩
        have hf : ContinuousWithinAt (fun v ↦
            ‖T'.Rhat m v s'‖ * T'.growth m s' - 1.1 * C * T'.growth m v)
            (Icc (max s' (T.t k)) ts) ts :=
          chain_closed_aux_cwa ((((slice1 htin' hRc) s' hs'I).mul continuousOn_const).sub
            (continuousOn_const.mul hGc))
            (le_max_right _ _) htsI
        have := chain_closed_aux_le_of_Ico (f := fun v ↦
            ‖T'.Rhat m v s'‖ * T'.growth m s' - 1.1 * C * T'.growth m v)
          (c := 0) hlo hf fun v hv ↦ by
          have := early s' v hs'.1 ((le_max_left _ _).trans hv.1) hv.2; linarith
        linarith
    · exact early s' u hs'.1 hu.1 hut
  have hH2 : StageH2 T' k ts := by
    intro m hm1 hm
    obtain ⟨-, hPc, -, hxc, -⟩ := hcont m hm1 hm
    have htin' := htin m hm1 hm
    have earlyP : ∀ s'' u', T'.tIn m ≤ s'' → T'.tIn m ≤ u' → s'' < ts → u' < ts →
        ‖T'.Phi m u' s''‖ ≤ 10 / T'.psi0 m := by
      intro s'' u' h1' h2' h3' h4'
      obtain ⟨s, hs, hus⟩ := pick (max s'' u') (max_lt h3' h4')
      exact ((hweak s hs).2.2.2.1 m hm1 hm).1 s'' ⟨h1', (le_max_left _ _).trans hus⟩ u' ⟨h2',
          (le_max_right _ _).trans hus⟩
    have earlyX : ∀ u', T'.tIn m ≤ u' → u' < ts →
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.N m ≤ ‖T'.xi m u'‖ ∧
        ‖T'.xi m u'‖ ≤ 6.5 * T'.N m / T'.psi0 m := by
      intro u' h1' h2'
      obtain ⟨s, hs, hus⟩ := pick u' h2'
      exact ((hweak s hs).2.2.2.1 m hm1 hm).2 u' ⟨h1', hus⟩
    refine ⟨fun s' hs' u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases eq_or_lt_of_le hu.2 with hut | hut <;> rcases eq_or_lt_of_le hs'.2 with hst | hst
      · rw [hut, hst]
        exact chain_closed_aux_le_of_Ico (f := fun v ↦ ‖T'.Phi m v v‖) htk
          (chain_closed_aux_cwa (diag htin' hPc) le_rfl htsI)
          fun v hv ↦ earlyP v v (htin'.trans hv.1) (htin'.trans hv.1) hv.2 hv.2
      · rw [hut]
        have hlo : max s' (T.t k) < ts := max_lt hst htk
        exact chain_closed_aux_le_of_Ico (f := fun v ↦ ‖T'.Phi m v s'‖) hlo
          (chain_closed_aux_cwa ((slice1 htin' hPc) s' ⟨hs'.1, hs'.2.trans hts.2⟩)
            (le_max_right _ _) htsI)
          fun v hv ↦ earlyP s' v hs'.1 (htin'.trans ((le_max_right _ _).trans hv.1)) hst hv.2
      · rw [hst]
        have hlo : max u (T.t k) < ts := max_lt hut htk
        exact chain_closed_aux_le_of_Ico (f := fun v ↦ ‖T'.Phi m u v‖) hlo
          (chain_closed_aux_cwa ((slice2 htin' hPc) u ⟨hu.1, hu.2.trans hts.2⟩)
            (le_max_right _ _) htsI)
          fun v hv ↦ earlyP v u (htin'.trans ((le_max_right _ _).trans hv.1)) hu.1 hv.2 hut
      · exact earlyP s' u hs'.1 hu.1 hst hut
    · rcases eq_or_lt_of_le hu.2 with hut | hut
      · rw [hut]
        exact chain_closed_aux_mem_Icc_of_Ico (f := fun v ↦ ‖T'.xi m v‖) htk
            (chain_closed_aux_cwa hxc le_rfl htsI)
          fun v hv ↦ earlyX v (htin'.trans hv.1) hv.2
      · exact earlyX u hu.1 hut
  have hAmp : StageAmp T T' k ts := by
    intro m hm1 hm u hu
    obtain ⟨-, -, hGc, -, -⟩ := hcont m hm1 hm
    have early : ∀ u', T.t k ≤ u' → u' < ts →
        Real.exp (-2e-8) ≤ T'.Theta m u' / T'.Theta m (T'.t m) ∧
        T'.Theta m u' / T'.Theta m (T'.t m) ≤ Real.exp 2e-8 := by
      intro u' h1' h2'
      obtain ⟨s, hs, hus⟩ := pick u' h2'
      exact (hweak s hs).2.2.2.2.1 m hm1 hm u' ⟨h1', hus⟩
    rcases eq_or_lt_of_le hu.2 with hut | hut
    · rw [hut]
      have hTheta : ContinuousOn (T'.Theta m) (Icc (T.t k) t₁) := by
        have heq : T'.Theta m = fun s ↦
            TowerData.sgnAmp * (T'.ramp m s * (T'.P m).thetaSeed * T'.growth m s) := by
          funext s; simp [TowerData.Theta, show m ≠ 0 by omega]
        rw [heq]
        have hramp : ContinuousOn (T'.ramp m) (Icc (T.t k) t₁) :=
          (Pr.hw.smooth.continuous.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
        exact continuousOn_const.mul (((hramp.mul continuousOn_const)).mul hGc)
      have hf : ContinuousWithinAt (fun v ↦ T'.Theta m v / T'.Theta m (T'.t m))
          (Icc (T.t k) ts) ts :=
        chain_closed_aux_cwa (hTheta.div_const _) le_rfl htsI
      exact chain_closed_aux_mem_Icc_of_Ico (f := fun v ↦ T'.Theta m v / T'.Theta m (T'.t m)) htk hf
        fun v hv ↦ early v hv.1 hv.2
    · exact early u hu.1 hut
  have hLen1 : min ts (T'.manStart (k + 1)) - T.t k ≤ 1.09 / T.sigmaFlat (k - 1) := by
    by_cases hms : T'.manStart (k + 1) < ts
    · obtain ⟨s, hs, hus⟩ := pick _ hms
      have h := (hweak s hs).2.2.2.2.2.1
      rw [min_eq_right hus] at h
      rw [min_eq_right hms.le]; exact h
    · push Not at hms
      rw [min_eq_left hms]
      have hf : ContinuousWithinAt (fun u ↦ u - T.t k) (Icc (T.t k) ts) ts :=
        (continuous_id.sub continuous_const).continuousWithinAt
      exact chain_closed_aux_le_of_Ico (f := fun u ↦ u - T.t k) htk hf fun u hu ↦ by
        have h := (hweak u hu).2.2.2.2.2.1
        rw [min_eq_left (hu.2.le.trans hms)] at h; exact h
  have hLen2 : T'.manStart (k + 1) < ts → T'.Agrad k (T'.manStart (k + 1)) ≤
      Real.exp 0.0064 * T.Aflat k := by
    intro hms
    obtain ⟨s, hs, hus⟩ := pick _ hms
    exact (hweak s hs).2.2.2.2.2.2 hus
  exact ⟨hψ1, hH1, hH2, hAmp, hLen1, hLen2⟩

/-- At `t k` a partial run has its records and its carried facts. -/
private theorem theoremH_chain_at_aux_park {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) :
    StageRecords Cg Cε T T' k (T.t k) ∧ StageCarried Cg T T' k (T.t k) := by
  have hk := hD.hk
  have hκ := hD.kpos
  have hS := hD.state
  have hSR : T.StateRed k := hS.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, hsched, hvs, -, -, hsite, -, -, hkin, -⟩ :=
    state_transport_aux_dict T T' k hA hSR.hk hSR.t_zero hSR.t_mono
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hS
  have hPDE' := hS'.2
  have htk : T'.t k = T.t k := (hsc k le_rfl).1
  have ht : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (hsc i hi).1
  have hP : ∀ i, i ≤ k → T'.P i = T.P i := fun i hi ↦ (hsc i hi).2.2.1
  have htIn : ∀ i, i ≤ k + 1 → T'.tIn i = T.tIn i := fun i hi ↦ (hsched i hi).2
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  have htk1 : T.t k ≤ t₁ := hrun.2.2.2.1
  have hms : T.t k < T'.manStart (k + 1) := hrun.2.2.2.2.1
  have hcond := stageCond_at_park NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
  have htk0 : 0 ≤ T.t k := by have := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at this
  have hjets : StageJets Cε T' k (T.t k) := fun i hi ↦ by
    have heps : T'.epsJ Cε i = T.epsJ Cε i := by
      unfold TowerData.epsJ TowerData.gaugeJ Tower.TowerData.N; rw [hA.base, hP i hi]
    exact rinputs_of_records_aux_jets T T' k hA hSR.t_mono _ _ i hi heps (T.t k) htk0 le_rfl
      (hD.jetsPrefix i hi (T.t k) ⟨hmonoT i k hi le_rfl, le_rfl⟩)
  have hsteer : |deriv T'.ψ (T.t k)| ≤ 1 := by
    have hd : DifferentiableAt ℝ T'.ψ (T.t k) := hrun.2.2.2.2.2.2.2.2.2.2.1.1
    have htkpos : 0 < T.t k := by
      have := hSR.t_mono (show 0 ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
          (by omega : 0 < k)
      rwa [hSR.t_zero] at this
    have hmem : T.t k ∈ Icc 0 (T'.t k) := ⟨htkpos.le, by rw [htk]⟩
    have h := hS'.1.S9_vel (T.t k) hmem
    rwa [hd.derivWithin (uniqueDiffOn_Icc (by rw [htk]; exact htkpos) _ hmem)] at h
  have hgr : ∀ m, 1 ≤ m → m ≤ k → ∀ R : RecipeKin κ (T'.P m).M (T'.bg m (T'.t k)),
      T'.IsKinOn m (T'.t k) R →
      ∀ s ∈ Icc (T'.tIn m) (T'.t k), R.growth s = T'.growth m s := fun m _ _ R hK s hs ↦ by
    change R.Rhat s (T'.tIn m) (e 0) 0 = T'.Rhat m s (T'.tIn m) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn m) ⟨le_rfl, hs.1.trans hs.2⟩ s hs]
  have hH2 : ∀ m, 1 ≤ m → m ≤ k → T'.H2m m (T.t k) := by
    intro m hm hmk
    obtain ⟨R, hK, -, K, hs4, -, -⟩ := hPDE'.kin m hm hmk
    rw [← htk]
    have hNm : 0 < T'.N m := by
      unfold TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
    refine ⟨fun s hs u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← hK.Phi_eq s hs u hu]
      exact hs4.deform s hs u hu
    · obtain ⟨h1, h2⟩ := hs4.stretch u hu
      have hxi : T'.xi m u = T'.N m • R.xiN u := by
        unfold TowerData.xi; rw [TowerEstimates.TowerData.xiN_eq_recipe T' m
            hm (T'.t k) R hK u hu]; rfl
      rw [hxi, norm_smul, Real.norm_of_nonneg hNm.le]
      refine ⟨?_, ?_⟩
      · calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * T'.N m = T'.N m * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := mul_comm _ _
          _ ≤ T'.N m * ‖R.xiN u‖ := mul_le_mul_of_nonneg_left h1 hNm.le
      · calc T'.N m * ‖R.xiN u‖ ≤
              T'.N m * (6.5 / (T'.P m).psi0) := mul_le_mul_of_nonneg_left h2 hNm.le
          _ = 6.5 * T'.N m / T'.psi0 m := by unfold TowerData.psi0; ring
  have hamp : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.tIn m) (T.t k),
      0 ≤ T'.growth m u ∧ T'.growth m u * (T'.P m).thetaSeed ≤ 2 * (T'.P m).thetaPark := by
    intro m hm hmk u hu
    obtain ⟨R, hK, hampR, -⟩ := hPDE'.kin m hm hmk
    rw [← htk] at hu
    rw [← hgr m hm hmk R hK u hu]; exact hampR u hu
  have hexC : ∀ m, ∃ C : ℝ, 1 ≤ m → m ≤ k → 0 < C ∧ 2 * C ≤ (T'.P m).gauge (Cg (T'.P m).β) ∧
      T'.H1m m C (T'.t m) ∧ T'.H1m m (1.05 * C) (T'.t k) := by
    intro m
    by_cases h : 1 ≤ m ∧ m ≤ k
    · obtain ⟨C, hC⟩ := hPDE'.H1own m h.1 h.2; exact ⟨C, fun _ _ ↦ hC⟩
    · exact ⟨1, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose C hC using hexC
  have hexV : ∀ m, ∃ tv : ℝ, 1 ≤ m → m ≤ k → T'.tIn m < tv ∧ tv < T'.t m ∧
      (∀ t' ∈ Icc (T'.tIn m) (T'.tIn m + (T'.N (m - 1))⁻¹),
        ‖T'.Rhat m t' (T'.tIn m)‖ ≤ Real.exp 3) ∧
      MonotoneOn (T'.growth m) (Icc tv (T'.t m)) ∧ (∀ t' ∈ Ico tv (T'.t m), 0 < T'.whatD m t') ∧
      T'.whatD m (T'.t m) = 0 ∧ Real.exp (T'.P m).Λ = T'.growth m (T'.t m) := by
    intro m
    by_cases h : 1 ≤ m ∧ m ≤ k
    · obtain ⟨tv, htv⟩ := hPDE'.birth m h.1 h.2; exact ⟨tv, fun _ _ ↦ htv⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose tv htv using hexV
  have hς : 0 < T'.varsigma k := by
    rw [hvs k le_rfl]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
      TowerEstimates.TowerData.schedule_sizes T k Cg hS
    exact (hlast k hk le_rfl).1
  obtain ⟨hpde, hsizes⟩ := chain_pde NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB'
      (T.t k) ⟨le_rfl, htk1⟩
    (fun s hs ↦ by obtain rfl : s = T.t k := le_antisymm hs.2 hs.1; exact hcond)
    (fun s hs ↦ by obtain rfl : s = T.t k := le_antisymm hs.2 hs.1; exact hsteer)
    (by rw [sub_self]; exact mul_nonneg (Real.exp_pos _).le hς.le)
    (fun m ↦ 1.05 * C m) (fun m hm hmk ↦ by have := (hC m hm hmk).1; positivity)
    (fun m hm hmk ↦ by have := (hC m hm hmk).1; linarith [(hC m hm hmk).2.1])
    (fun m hm hmk ↦ by rw [← htk]; exact (hC m hm hmk).2.2.2) hH2 hamp tv
    (fun m hm hmk ↦ ⟨(htv m hm hmk).1, (htv m hm hmk).2.1⟩) (fun m hm hmk ↦ (htv m hm hmk).2.2.1)
    (fun m hm hmk ↦ ⟨(htv m hm hmk).2.2.2.1, (htv m hm hmk).2.2.2.2.1, (htv m hm hmk).2.2.2.2.2.1⟩)
    (fun m hm hmk ↦ (htv m hm hmk).2.2.2.2.2.2)
  obtain ⟨hdrive, -⟩ := stageDrive_at_park NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      hcond hpde hjets
  refine ⟨⟨hcond, hdrive, hpde, hsizes, hjets⟩, hcond, hsteer, ?_, hH2, ?_, ?_⟩
  · intro m hm hmk C' hC0 _ _ hH105 s hs u hu
    have hsT : s ∈ Icc (T.tIn m) (T.t k) := by rw [← htIn m (by omega)]; exact hs
    have h := hH105 s hsT u hu
    rw [← (hkin m hmk s hs.2 u hu.2).2, ← (hsite m hmk s hs.2).2.2.2.2.2.2.2.2.1,
        ← (hsite m hmk u hu.2).2.2.2.2.2.2.2.2.1] at h
    have hg0 : 0 ≤ T'.growth m u := (hamp m hm hmk u ⟨hs.1.trans hu.1, hu.2⟩).1
    calc ‖T'.Rhat m u s‖ * T'.growth m s ≤ 1.05 * C' * T'.growth m u := h
      _ ≤ 1.1 * C' * T'.growth m u := by nlinarith only [hg0, hC0]
  · intro m hm hmk u hu
    obtain rfl : u = T.t k := le_antisymm hu.2 hu.1
    have htm : T.t m ≤ T.t k := hmonoT m k hmk le_rfl
    obtain ⟨h1, h2⟩ := hS'.1.S5_amp m hmk (T.t k) ⟨by rw [ht m hmk]; exact htm, by rw [htk]⟩
    have hwb : ∀ x, 0 ≤ Pr.wb x := fun x ↦ by
      have hmono := monotone_of_deriv_nonneg (Pr.hw.smooth.differentiable (by simp)) (fun y ↦
          (Pr.hw.deriv_range y).1)
      have h := hmono (min_le_left x 0)
      rw [Pr.hw.zero _ (min_le_right x 0)] at h; exact h
    have hin : T'.tIn m ≤ T'.t m := by
      rw [htIn m (by omega), ht m hmk]; unfold TowerData.tIn; exact hmonoT _ _ (by omega) hmk
    have hgk := (hamp m hm hmk (T.t k) ⟨hin.trans (by rw [ht m hmk]; exact htm), le_rfl⟩).1
    have hgm := (hamp m hm hmk (T'.t m) ⟨hin, by rw [ht m hmk]; exact htm⟩).1
    have e : ∀ w, T'.Theta m w = (TowerData.sgnAmp * (T'.P m).thetaSeed) *
        (T'.ramp m w * T'.growth m w) := fun w ↦ by
      simp only [TowerData.Theta, ite_eq_right (show m ≠ 0 by omega)]; ring
    have hnonneg : 0 ≤ T'.Theta m (T.t k) / T'.Theta m (T'.t m) := by
      rw [e, e]
      rcases eq_or_ne (TowerData.sgnAmp * (T'.P m).thetaSeed) 0 with h0 | h0
      · rw [h0, zero_mul, zero_div]
      · rw [mul_div_mul_left _ _ h0]
        exact div_nonneg (mul_nonneg (by unfold TowerData.ramp; exact hwb _) hgk)
          (mul_nonneg (by unfold TowerData.ramp; exact hwb _) hgm)
    have habs : |T'.Theta m (T.t k)| / |T'.Theta m (T'.t m)| =
        T'.Theta m (T.t k) / T'.Theta m (T'.t m) := by
      rw [← abs_div, abs_of_nonneg hnonneg]
    rw [habs] at h1 h2
    have he1 : Real.exp (-2e-8) ≤ Real.exp (-(1e-8 * (1 + 1e-5))) := Real.exp_le_exp.2 (by norm_num)
    have he2 : Real.exp (1e-8 * (1 + 1e-5)) ≤ Real.exp 2e-8 := Real.exp_le_exp.2 (by norm_num)
    exact ⟨he1.trans h1, h2.trans he2⟩
  · constructor
    · rw [min_eq_left hms.le, sub_self]
      exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · intro h; exact absurd h (not_le.2 hms)

/-- The step of the bootstrap. If the carried facts hold on `[t k, ts)`, then the records and the
carried facts hold at `ts`, and the carried facts hold on `[ts, ts + ε)` for some `ε > 0`. -/
theorem theoremH_chain_at {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.slow k ts ≤ sv + c.D + 1 / 20)
    (hweak : ∀ s ∈ Ico (T.t k) ts, StageCarried Cg T T' k s) :
    StageRecords Cg Cε T T' k ts ∧ StageCarried Cg T T' k ts ∧
    (∃ ε > 0, ∀ s ∈ Ico ts (ts + ε), s ≤ t₁ → StageCarried Cg T T' k s) := by
  have hSR := hD.state.1
  have hk := hD.hk
  have hκ := hD.kpos
  have hA := hrun.1
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have htk' : T'.t k = T.t k := (hsc1 k le_rfl).1
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]; exact hSR.t_mono.monotoneOn (by simp) (by simp) (Nat.zero_le _)
  have htle : ∀ j, j ≤ k → T'.t j ≤ T.t k := fun j hj ↦ by
    rw [(hsc1 j hj).1]; exact hSR.t_mono.monotoneOn (by simpa using hj) (by simp) hj
  have htin : ∀ m, m ≤ k + 1 → T'.tIn m ≤ T.t k := fun m hm ↦ by
    change T'.t (m - 1) ≤ T.t k; exact htle (m - 1) (by omega)
  rcases eq_or_lt_of_le hts.1 with heq | htk
  · subst heq
    obtain ⟨hrecP, hcarP⟩ := theoremH_chain_at_aux_park NStar Cg Cε Nrow Kexp T k βnext hD
        c T' t₁ hrun hB'
    have hclass :=
      (stageDrive_at_park NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hrecP.1
          hrecP.2.2.1 hrecP.2.2.2.2).2
    have hrecI : ∀ s ∈ Icc (T.t k) (T.t k), StageRecords Cg Cε T T' k s := fun s hs ↦ by grind
    exact ⟨hrecP, hcarP, chain_open NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' (T.t k)
        hts hrecI hclass hcarP⟩
  have hpark : StageCond T T' k (T.t k) :=
    stageCond_at_park NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
  have hcondts : StageCond T T' k ts :=
    chain_closed NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hpark
        (fun s hs ↦ (hweak s hs).1)
  have hcondI : ∀ u ∈ Icc (T.t k) ts, StageCond T T' k u := by
    intro u hu
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hcondts
    · exact (hweak u ⟨hu.1, h⟩).1
  have hAfl : ∀ m, m ≤ k → 0 < T'.Aflat m := fun m hm ↦ by
    rw [(hsc1 m hm).2.2.2.2.1]; exact hSR.Aflat_pos m hm
  have hApos : ∀ m, m ≤ k → 0 < T'.Agrad m ts := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      have hf : ∀ s', ‖frameE2 (T'.ψ s')‖ = 1 := fun s' ↦ by
        have h5 := (WindowKit.child_sweep_band_aux_frame (frameE2 (T'.ψ s'))).2.2.2.2
        have h2 : ‖frameE2 (T'.ψ s')‖ ^ 2 = 1 := by rw [h5]; simp [frameE2, e]
        nlinarith [norm_nonneg (frameE2 (T'.ψ s'))]
      have : T'.Agrad 0 ts = T'.Aflat 0 := by
        change T'.Agrad 0 ts = T'.Agrad 0 (T'.t 0)
        unfold TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
        simp [norm_smul, hf]
      rw [this]; exact hAfl 0 (by omega)
    · rcases eq_or_lt_of_le hm with hmk | hmk
      · subst hmk
        have h1 := (hcondts.2.2.2.2.1 ts ⟨hts.1, le_rfl⟩).1
        rw [le_div_iff₀ (hAfl m le_rfl)] at h1
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAfl m le_rfl)) h1
      · have hIL := (hcondts.2.2.1 m hpos hm).1
        have :=
          (hIL.A_window ts ⟨(htin m (by omega)).trans hts.1, le_rfl⟩ ((htle m hm).trans hts.1)).1
        linarith [hAfl m hm]
  have hz : ∀ m, m ≤ k → T'.xiN m ts ≠ 0 := by
    intro m hm h0
    have : T'.Agrad m ts = 0 := by
      unfold TowerData.Agrad TowerData.xi; rw [h0, smul_zero, norm_zero, mul_zero]
    linarith [hApos m hm]
  have hzc : ∀ m, m ≤ k → T'.zc m ts ≠ 0 := by
    intro m hm h
    apply hz m hm
    unfold TowerData.zc at h
    have h0 := congrArg Complex.re h; have h1 :=
      congrArg Complex.im h; simp only [Fin.isValue, Complex.zero_re, Complex.zero_im] at h0 h1
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hψsmall : ∀ m, m + 1 ≤ k → 0 < T'.psi0 (m + 1) ∧ T'.psi0 (m + 1) ≤ 0.0069 := by
    intro m hm
    obtain ⟨hsz1, -, -, -, -⟩ := TowerEstimates.TowerData.schedule_sizes T k Cg hD.state
    obtain ⟨h0, h1, -, -⟩ := hsz1 (m + 1) (by omega) (by omega)
    rw [(hsc1 (m + 1) hm).2.2.2.2.2.2.2.2]
    exact ⟨h0, h1⟩
  have hslit : ∀ m, m + 1 ≤ k → T'.zc m ts * (starRingEnd ℂ) (T'.zc (m + 1) ts) ∈
      Complex.slitPlane ∧
      T'.zc m ts * (starRingEnd ℂ) Complex.I ∈ Complex.slitPlane := by
    intro m hm
    obtain ⟨hψ0, hψ1⟩ := hψsmall m hm
    have htm1 : T'.t (m + 1) ≤ ts := (htle (m + 1) hm).trans hts.1
    have htinm : T'.tIn m ≤ ts := (htin m (by omega)).trans hts.1
    have hδ : 0.1538 * T'.psi0 (m + 1) ≤ T'.delta m ts ∧
        T'.delta m ts ≤ 0.312 * T'.psi0 (m + 1) := by
      by_cases h2 : m + 2 ≤ k
      · exact (hcondts.1 m h2).angle ts ⟨htinm, le_rfl⟩ htm1
      · exact (hcondts.2.1 m (by omega)).angle ts ⟨htinm, le_rfl⟩ htm1
    have hτ : T'.tauTilt m ts ≤ 0.312 * T'.psi0 (m + 1) := by
      by_cases h2 : m + 2 ≤ k
      · exact (hcondts.1 m h2).tilt ts ⟨htinm, le_rfl⟩ htm1
      · exact (hcondts.2.1 m (by omega)).tilt ts ⟨htinm, le_rfl⟩ htm1
    constructor
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by rw [map_ne_zero]; exact hzc (m + 1) hm)⟩
      change T'.delta m ts ≠ Real.pi
      intro h; rw [h] at hδ; nlinarith [Real.pi_gt_three, hδ.2]
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, mul_ne_zero (hzc m (by omega)) (by simp)⟩
      change T'.tauTilt m ts ≠ Real.pi
      intro h; rw [h] at hτ; nlinarith [Real.pi_gt_three]
  obtain ⟨hc1, -, -, hcΦ, hcG, hcR⟩ :=
    chain_open_aux_continuity T k βnext c T' t₁ hrun ts hts hslit ht0 htin
  have hcont : ∀ m, 1 ≤ m → m ≤ k →
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Rhat m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ T'.Phi m p.1 p.2) (Icc (T'.tIn m) t₁ ×ˢ Icc (T'.tIn m) t₁) ∧
      ContinuousOn (T'.growth m) (Icc (T.t k) t₁) ∧
      ContinuousOn (fun u ↦ ‖T'.xi m u‖) (Icc (T.t k) t₁) ∧
      ContinuousOn (T'.Agrad m) (Icc (T.t k) t₁) := fun m hm hmk ↦
    ⟨hcR m hm hmk, hcΦ m hm hmk, (hcG m hm (by omega)).1, (hc1 m hmk).2.2, (hc1 m hmk).2.1⟩
  obtain ⟨hsteerT, hH1T, hH2T, hampT, hlen1T, hlen2T⟩ :=
    theoremH_chain_at_aux_limits Cg T k βnext c T' t₁ hrun ts hts htk ht0
      (fun m _ hmk ↦ htin m (by omega)) hweak hcont
  have hsteerI : ∀ u ∈ Icc (T.t k) ts, |deriv T'.ψ u| ≤ 1 := by
    intro u hu; rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hsteerT
    · exact (hweak u ⟨hu.1, h⟩).2.1
  have hH1I : ∀ u ∈ Icc (T.t k) ts, StageH1 Cg T T' k u := by
    intro u hu; rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hH1T
    · exact (hweak u ⟨hu.1, h⟩).2.2.1
  have hH2I : ∀ u ∈ Icc (T.t k) ts, StageH2 T' k u := by
    intro u hu; rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hH2T
    · exact (hweak u ⟨hu.1, h⟩).2.2.2.1
  have hampI : ∀ u ∈ Icc (T.t k) ts, StageAmp T T' k u := by
    intro u hu; rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hampT
    · exact (hweak u ⟨hu.1, h⟩).2.2.2.2.1
  have hX : 0 ≤ T'.psi0 (k + 1) * T'.sigmaFlat k := by
    have hρk : 0 < T.rho k := by
      unfold TowerData.rho; exact div_pos (hSR.Aflat_pos k le_rfl)
          (hSR.Aflat_pos (k - 1) (by omega))
    have hψ : 0 < T'.psi0 (k + 1) :=
      (steerSched_pos T k (mul_pos hκ (hSR.Aflat_pos k le_rfl)) hρk (T'.P (k + 1)) hrun.2.2.1).2
    exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
  have helapsed_u : ∀ u, u ≤ ts → T'.manStart (k + 1) ≤ u →
      (u - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8 := by
    intro u hus hmu
    have h1 := helapsed (hmu.trans hus)
    have h2 : (u - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤
        (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
    linarith
  have hϖ : 0 ≤ T'.varpiS k := by
    unfold TowerData.varpiS
    have hρk : 0 < T.rho k := by
      unfold TowerData.rho; exact div_pos (hSR.Aflat_pos k le_rfl)
          (hSR.Aflat_pos (k - 1) (by omega))
    have hψ : 0 < T'.psi0 (k + 1) :=
      (steerSched_pos T k (mul_pos hκ (hSR.Aflat_pos k le_rfl)) hρk (T'.P (k + 1)) hrun.2.2.1).2
    exact mul_nonneg hψ.le (Real.sqrt_nonneg _)
  have hov_u : ∀ u, u ≤ ts → ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv →
      T'.slow k u ≤ sv + c.D + 1 / 20 := by
    intro u hus sv hx
    have h1 := hov sv hx
    have h2 : T'.slow k u ≤ T'.slow k ts := by
      unfold TowerData.slow
      have : T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) = T'.varpiS k := rfl
      rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ
    linarith
  have hrecAt : ∀ u ∈ Icc (T.t k) ts, T.t k < u → StageRecords Cg Cε T T' k u ∧
      TowerEstimates.TowerData.ClassFacts T' k u := by
    intro u hu htku
    exact theoremH_chain_at_aux_pointwise NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' u
        ⟨hu.1, hu.2.trans hts.2⟩ htku (helapsed_u u hu.2)
      (hov_u u hu.2) (fun u' hu' ↦ hcondI u' ⟨hu'.1, hu'.2.trans hu.2⟩) (fun u' hu' ↦
        hsteerI u' ⟨hu'.1, hu'.2.trans hu.2⟩)
      (fun u' hu' ↦ hH1I u' ⟨hu'.1, hu'.2.trans hu.2⟩) (fun u' hu' ↦
        hH2I u' ⟨hu'.1, hu'.2.trans hu.2⟩)
      (fun u' hu' ↦ hampI u' ⟨hu'.1, hu'.2.trans hu.2⟩)
      ⟨le_trans (by have := min_le_min hu.2 (le_refl (T'.manStart (k + 1))); linarith) hlen1T,
        fun hlt ↦ hlen2T (hlt.trans_le hu.2)⟩
  obtain ⟨hrecP, -⟩ := theoremH_chain_at_aux_park NStar Cg Cε Nrow Kexp T k βnext hD
      c T' t₁ hrun hB'
  have hrecI : ∀ u ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k u := by grind
  obtain ⟨hrecT, hclassT⟩ := hrecAt ts ⟨hts.1, le_rfl⟩ htk
  have hlen2 : T'.manStart (k + 1) ≤ ts → T'.Agrad k (T'.manStart (k + 1)) ≤
      Real.exp 0.0064 * T.Aflat k := by
    intro hms
    rcases eq_or_lt_of_le hms with _ | h
    · have hwf := (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts ⟨htk, hts.2⟩
          (fun u hu ↦ (hrecI u hu).2.2.1)).1
      obtain ⟨-, -, -, hexit⟩ :=
        chain_drive_window NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
        (fun u hu ↦ ⟨(hrecI u hu).1, (hrecI u hu).2.2.1, (hrecI u hu).2.2.2.2⟩) hwf
      exact (hexit hms).2.2.2.2.1
    · exact hlen2T h
  have hcarT : StageCarried Cg T T' k ts := ⟨hcondts, hsteerT, hH1T, hH2T, hampT, hlen1T, hlen2⟩
  exact ⟨hrecT, hcarT, chain_open NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB' ts
      hts hrecI hclassT hcarT⟩

/-- Continuity induction on `[a, b]`: a property that holds at `t` whenever it holds on `[a, t)`,
and extends a little past every `t` up to which it holds, holds on the whole interval. -/
theorem theoremH_bootstrap_aux_induction (a b : ℝ) (P : ℝ → Prop)
    (hleft : ∀ t ∈ Icc a b, (∀ s ∈ Ico a t, P s) → P t)
    (hopen : ∀ t ∈ Ico a b, (∀ s ∈ Icc a t, P s) → ∃ ε > 0, ∀ s ∈ Ico t (t + ε), s ≤ b → P s) :
    ∀ t ∈ Icc a b, P t := by
  by_cases hab : a ≤ b
  swap
  · intro t ht; exact absurd (ht.1.trans ht.2) hab
  have h0 : P a := hleft a ⟨le_rfl, hab⟩ (fun s hs ↦ absurd hs.2 (not_lt.mpr hs.1))
  refine Kit.continuity_induction a b hab P h0 ?_ hopen
  rw [← closure_subset_iff_isClosed]
  intro t ht
  rw [Metric.mem_closure_iff] at ht
  have htab : t ∈ Icc a b := by
    have hsub : {t ∈ Icc a b | ∀ s ∈ Icc a t, P s} ⊆ Icc a b := fun u hu ↦ hu.1
    refine isClosed_Icc.closure_subset_iff.mpr hsub ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, hu, hd⟩ := ht ε hε
    exact ⟨u, hu, hd⟩
  refine ⟨htab, ?_⟩
  have hlt : ∀ s ∈ Ico a t, P s := by
    intro s hs
    obtain ⟨u, ⟨hub, hu⟩, hd⟩ := ht (t - s) (by linarith [hs.2])
    have : s < u := by
      rw [Real.dist_eq] at hd
      have := abs_lt.mp hd
      linarith [this.1, this.2]
    exact hu s ⟨hs.1, this.le⟩
  intro s hs
  rcases lt_or_eq_of_le hs.2 with h | h
  · exact hlt s ⟨hs.1, h⟩
  · rw [h]; exact hleft t htab hlt

/-- Under the stage hypotheses the child's scheduled steering and the parent's flat value are
positive. -/
theorem theoremH_bootstrap_aux_steerSched_pos {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) : 0 < T.steerSched (k + 1) ∧
    0 < T.Aflat k := by
  have hA : ∀ m, m ≤ k → 0 < T.Aflat m := hD.state.1.Aflat_pos
  have hκ := hD.kpos
  refine ⟨?_, hA k le_rfl⟩
  unfold TowerData.steerSched Schedule.steerR
  split_ifs with h
  · positivity
  · have h1 :
        0 < T.frakA (k + 1 - 1) := by
          unfold TowerData.frakA; simp only [add_tsub_cancel_right]; exact mul_pos hκ (hA k le_rfl)
    have h2 : 0 < T.rho (k + 1 - 1) := by
      unfold TowerData.rho; simp only [add_tsub_cancel_right]; exact div_pos (hA k le_rfl)
          (hA (k - 1) (Nat.sub_le k 1))
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _)

/-- `e^(5e-7) · 3.7 + 0.09 ≤ 3.8`. -/
theorem theoremH_bootstrap_aux_exp_small : Real.exp (5e-7) * 3.7 + 0.09 ≤ 3.8 := by cega

/-- A bound on the slow clock before `t` passes to `t`. -/
theorem theoremH_bootstrap_aux_slow_le {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (hϖ : 0 < T'.varpiS k)
    {t B : ℝ} (hmt : T'.manStart (k + 1) < t)
    (h : ∀ s, T'.manStart (k + 1) ≤ s → s < t → T'.slow k s ≤ B) : T'.slow k t ≤ B := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set δ := min (ε / (2 * T'.varpiS k)) ((t - T'.manStart (k + 1)) / 2)
  have hδpos : 0 < δ := lt_min (div_pos hε (by positivity)) (by linarith)
  have hδ1 : δ ≤ ε / (2 * T'.varpiS k) := min_le_left _ _
  have hδ2 : δ ≤ (t - T'.manStart (k + 1)) / 2 := min_le_right _ _
  have hs := h (t - δ) (by linarith) (by linarith)
  have hid : T'.slow k t = T'.slow k (t - δ) + T'.varpiS k * δ := by
    unfold TowerData.slow TowerData.varpiS; ring
  have hsmall : T'.varpiS k * δ < ε := by
    calc T'.varpiS k * δ ≤ T'.varpiS k *
          (ε / (2 * T'.varpiS k)) := mul_le_mul_of_nonneg_left hδ1 hϖ.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  linarith

/-- On a stage run with its records before `ts`, the manoeuvre has used at most `e^(5e-7) 3.7` units
of the time `psi0 sigmaFlat`. -/
theorem theoremH_bootstrap_aux_elapsed {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext) (hpr : IsPartialRun T T' k c βnext (T'.t (k + 1)))
    (ts : ℝ) (hts : ts ∈ Icc (T.t k) (T'.t (k + 1)))
    (hrec : ∀ s ∈ Ico (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ Real.exp (5e-7) * 3.7 := by
  rcases hms.lt_or_eq with hlt | heq
  swap
  · rw [heq, sub_self, zero_mul]; positivity
  obtain ⟨hsteer, hAflat⟩ :=
    theoremH_bootstrap_aux_steerSched_pos NStar Cg Cε Nrow Kexp T k βnext hD
  have hmono : T.t (k - 1) ≤ T.t k :=
    (hD.state.1.t_mono.le_iff_le (by simp) (by simp)).mpr (Nat.sub_le k 1)
  have htkm : T.t k < T'.manStart (k + 1) := hrun.tD_gt.1
  set u := (T'.manStart (k + 1) + ts) / 2 with hu
  have hu1 : T'.manStart (k + 1) < u := by rw [hu]; linarith
  have hu2 : u < ts := by rw [hu]; linarith
  have hwin := stepFacts_suppliers_aux_sc_window (hrec u ⟨by linarith, hu2⟩).1 (T'.manStart (k + 1))
      ⟨htkm.le, hu1.le⟩
  obtain ⟨hcl, -, -, hϖpos⟩ :=
    stepFacts_suppliers_aux_clock_alg T T' k c βnext _ hD.kpos hsteer hAflat hmono hpr
      hrun.tD_gt.2.le hwin
  obtain ⟨ψref, -, -, hexc⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hβlt, -, -, -, hSD⟩ := hexc
  have hD16 : c.D ≤ 1.60 := by have h := c.le; rw [flatScheme.Dhi_eq] at h; exact h
  have hslow_eq : ∀ t, T'.slow k t = T'.varpiS k * (t - T'.manStart (k + 1)) := fun t ↦ by rfl
  have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := fun a b hab ↦ by cas
  have hslow_smono : ∀ a b, a < b → T'.slow k a < T'.slow k b := fun a b hab ↦ by cas
  have hcross : ∀ s, T'.manStart (k + 1) ≤ s → s < ts → T'.slow k s < sv → T'.slow k s ≤ 2.1 := by
    intro s hms' hs hsl
    have hdrv := (hrec s ⟨htkm.le.trans hms', hs⟩).2.1
    exact hdrv.2.1 hms' fun s' hs' ↦ hβlt s' ⟨hs'.1, hs'.2.trans_lt hsl⟩
  have hbud : T'.slow k ts ≤ 3.7 := by
    by_cases hc : T'.slow k ts ≤ sv
    · have h21 : T'.slow k ts ≤ 2.1 :=
        theoremH_bootstrap_aux_slow_le T' k hϖpos hlt fun s hms' hs ↦
          hcross s hms' hs ((hslow_smono _ _ hs).trans_le hc)
      linarith
    · push Not at hc
      set tx := T'.ofSlow k sv with htx
      have hslow_tx : T'.slow k tx = sv := by
        rw [hslow_eq, htx]; unfold TowerData.ofSlow
        rw [add_sub_cancel_left, mul_div_assoc', mul_div_cancel_left₀ _ hϖpos.ne']
      have hmtx : T'.manStart (k + 1) < tx := by
        rw [htx]; unfold TowerData.ofSlow; have := div_pos hsv hϖpos; linarith
      have htxts : tx < ts := by grind
      have hsv21 : sv ≤ 2.1 := by
        rw [← hslow_tx]
        refine theoremH_bootstrap_aux_slow_le T' k hϖpos hmtx fun s hms' hs ↦
            hcross s hms' (hs.trans htxts) ?_
        rw [← hslow_tx]; exact hslow_smono _ _ hs
      have h1 : T'.slow k ts ≤ T'.slow k (T'.t (k + 1)) := hslow_mono _ _ hts.2
      rw [hSD] at h1
      linarith
  have hslow : T'.slow k ts = T'.varpiS k * (ts - T'.manStart (k + 1)) := hslow_eq ts
  calc (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k)
      ≤ (ts - T'.manStart (k + 1)) * (Real.exp (5e-7) * T'.varpiS k) :=
        mul_le_mul_of_nonneg_left hcl (by linarith)
    _ = Real.exp (5e-7) * T'.slow k ts := by rw [hslow]; ring
    _ ≤ Real.exp (5e-7) * 3.7 := mul_le_mul_of_nonneg_left hbud (Real.exp_pos _).le

/-- The bootstrap over a stage: a stage run has its records and the class facts on the whole stage,
the layer bounds of its built layers at the end, and its carried facts everywhere. -/
theorem theoremH_bootstrap {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (hrun : T.IsStageRun flatScheme T' k c βnext) (hB' : T'.BaseOK) :
    (∀ s ∈ Icc (T.t k) (T'.t (k + 1)), StageRecords Cg Cε T T' k s) ∧
    (StagePDE Cg T' k (T'.t (k + 1)) ∧ StageSizes Cg T' k (T'.t (k + 1)) ∧
      StageJets Cε T' k (T'.t (k + 1)) ∧
      Abs10UpTo (k + 1) (T'.epsJ Cε) (fun j ↦ T'.psi0 j) ∧
      TowerEstimates.TowerData.ClassFacts T' k (T'.t (k + 1)) ∧
      ∀ m, 1 ≤ m → m ≤ k → T'.IntervalL m (T'.tIn m) (T'.t (k + 1))) ∧
    (∀ s ∈ Icc (T.t k) (T'.t (k + 1)), StageCarried Cg T T' k s) := by
  have hSR : T.StateRed k := hD.state.1
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]; exact (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.zero_le _)
  set t₁ := T'.t (k + 1) with ht₁
  have htk1 : T.t k ≤ t₁ := (hrun.tD_gt.1.trans hrun.tD_gt.2).le
  have hpr : IsPartialRun T T' k c βnext t₁ :=
    isPartialRun_of_isStageRun T T' k c βnext hrun ht0 _ ⟨htk1, le_rfl⟩
  have hnl₁ := Evolution.Tower.notLandedBefore_of_isStageRun T T' k c βnext hrun
  have hovAt : ∀ ts, ts ≤ t₁ → ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv →
      T'.slow k ts ≤ sv + c.D + 1 / 20 := by
    intro ts hts sv hx
    have hland : t₁ ≤ T'.ofSlow k (sv + c.D) := hnl₁ sv hx
    have hpos : 0 < sv + c.D := by linarith [hx.1, c.pos]
    have hms : T'.manStart (k + 1) < t₁ := hrun.tD_gt.2
    have hϖ : 0 < T'.varpiS k := by
      by_contra h
      push Not at h
      have h1 : (sv + c.D) / T'.varpiS k ≤ 0 := by
        rw [div_eq_mul_inv]; exact mul_nonpos_iff.mpr (Or.inl ⟨hpos.le, inv_nonpos.mpr h⟩)
      have h2 : T'.ofSlow k (sv + c.D) ≤ T'.manStart (k + 1) := by
        unfold TowerData.ofSlow; linarith
      linarith
    have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - T'.manStart (k + 1)) := fun u ↦ by rfl
    have h3 : T'.slow k ts ≤ T'.slow k (T'.ofSlow k (sv + c.D)) := by cas
    have h4 : T'.slow k (T'.ofSlow k (sv + c.D)) = sv + c.D := by
      rw [hslow_eq]; unfold TowerData.ofSlow
      rw [add_sub_cancel_left, mul_div_assoc', mul_div_cancel_left₀ _ hϖ.ne']
    linarith
  have hE := fun ts hts hrec hms ↦
    theoremH_bootstrap_aux_elapsed NStar Cg Cε Nrow Kexp T k βnext hD c T' hrun hpr ts hts hrec hms
  have hE38 : ∀ ts ∈ Icc (T.t k) t₁, (∀ s ∈ Ico (T.t k) ts, StageRecords Cg Cε T T' k s) →
      T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8 :=
    fun ts hts hrec hms ↦ (hE ts hts hrec hms).trans
      (by linarith [theoremH_bootstrap_aux_exp_small])
  have both : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s ∧ StageCarried Cg T T' k s := by
    refine theoremH_bootstrap_aux_induction (T.t k) t₁ (fun s ↦ StageRecords Cg Cε T T' k s ∧
        StageCarried Cg T T' k s)
      ?_ ?_
    · intro t ht hw
      have h := theoremH_chain_at NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hpr hB' t ht
        (hE38 t ht fun s hs ↦ (hw s hs).1) (hovAt t ht.2) (fun s hs ↦ (hw s hs).2)
      exact ⟨h.1, h.2.1⟩
    · intro t ht hw
      have hwI : ∀ s ∈ Ico (T.t k) t, StageRecords Cg Cε T T' k s :=
        fun s hs ↦ (hw s ⟨hs.1, hs.2.le⟩).1
      obtain ⟨ε, hε, hsc⟩ :=
        (theoremH_chain_at NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hpr hB' t ⟨ht.1, ht.2.le⟩
        (hE38 t ⟨ht.1, ht.2.le⟩ hwI) (hovAt t ht.2.le) (fun s hs ↦ (hw s ⟨hs.1, hs.2.le⟩).2)).2.2
      set X := T'.psi0 (k + 1) * T'.sigmaFlat k
      have hfactor : 0.09 / (|X| + 1) * |X| ≤ 0.09 := by
        rw [div_mul_eq_mul_div,
          div_le_iff₀ (by positivity : (0 : ℝ) < |X| + 1)]
        linarith only
      refine ⟨min ε (0.09 / (|X| + 1)), lt_min hε (by positivity), fun s hs hst₁ ↦ ?_⟩
      have hsε : s < t + ε := hs.2.trans_le (by linarith [min_le_left ε (0.09 / (|X| + 1))])
      have hsδ : s - t ≤ 0.09 / (|X| + 1) := by linarith [hs.2, min_le_right ε (0.09 / (|X| + 1))]
      have hel : T'.manStart (k + 1) ≤ s → (s - T'.manStart (k + 1)) * X ≤ 3.8 := by
        intro hms
        have hslack : (s - t) * X ≤ 0.09 := by
          have h1 : (s - t) * X ≤ (s - t) * |X| :=
            mul_le_mul_of_nonneg_left (le_abs_self X) (by linarith [hs.1])
          have h2 : (s - t) * |X| ≤ 0.09 / (|X| + 1) * |X| :=
            mul_le_mul_of_nonneg_right hsδ (abs_nonneg X)
          have h3 : 0.09 / (|X| + 1) * |X| ≤ 0.09 := hfactor
          linarith
        by_cases hmt : T'.manStart (k + 1) ≤ t
        · have h := hE t ⟨ht.1, ht.2.le⟩ hwI hmt
          have : (s - T'.manStart (k + 1)) * X = (t - T'.manStart (k + 1)) * X +
              (s - t) * X := by ring
          rw [this]; linarith [theoremH_bootstrap_aux_exp_small]
        · push Not at hmt
          have h1 : (s - T'.manStart (k + 1)) * X ≤ (s - T'.manStart (k + 1)) * |X| :=
            mul_le_mul_of_nonneg_left (le_abs_self X) (by linarith)
          have h2 : (s - T'.manStart (k + 1)) * |X| ≤ (s - t) * |X| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg X)
          have h3 : (s - t) * |X| ≤ 0.09 := by
            have h2' : (s - t) * |X| ≤ 0.09 / (|X| + 1) * |X| :=
              mul_le_mul_of_nonneg_right hsδ (abs_nonneg X)
            have h3' : 0.09 / (|X| + 1) * |X| ≤ 0.09 := hfactor
            linarith
          linarith
      have hweak : ∀ u ∈ Ico (T.t k) s, StageCarried Cg T T' k u := by grind
      have h := theoremH_chain_at NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hpr hB' s
          ⟨ht.1.trans hs.1, hst₁⟩ hel (hovAt s hst₁)
        hweak
      exact ⟨h.1, h.2.1⟩
  have records : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s := fun s hs ↦ (both s hs).1
  refine ⟨records, ?_, fun s hs ↦ (both s hs).2⟩
  obtain ⟨hcond, -, hpde, hsizes, hjets⟩ := records t₁ ⟨htk1, le_rfl⟩
  have hwf := (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hpr t₁
    ⟨hrun.tD_gt.1.trans hrun.tD_gt.2, le_rfl⟩ fun s hs ↦ (records s hs).2.2.1).1
  have hcr : ∀ s ∈ Icc (T.t k) t₁, T'.LeverCross (T'.epsJ Cε) k s := fun s hs ↦
    chain_cross NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hpr s hs
      ⟨(records s hs).2.2.1, (records s hs).2.2.2.1⟩
  have hclass := (chain_drive NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hpr t₁ ⟨htk1, le_rfl⟩
    (hE38 t₁ ⟨htk1, le_rfl⟩ fun s hs ↦ records s ⟨hs.1, hs.2.le⟩) (hovAt t₁ le_rfl)
    (fun s hs ↦ ⟨(records s hs).1, (records s hs).2.2.1, (records s hs).2.2.2.2⟩) hwf hcr).2
  refine ⟨hpde, hsizes, hjets, ?_, hclass, fun m hm hmk ↦ (hcond.2.2.1 m hm hmk).1⟩
  have hA := hrun.agrees
  have hmonoT := hSR.t_mono
  obtain ⟨hsc1, hsc2, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hmonoT
  have hepsJ : ∀ j, j ≤ k → T'.epsJ Cε j = T.epsJ Cε j := by
    intro j hj
    obtain ⟨-, -, hP, hN, -⟩ := hsc1 j hj
    unfold TowerData.epsJ TowerData.gaugeJ
    rw [hP, hN]
  have hstate' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  obtain ⟨hsz1, hsz2, -, hsz4, -⟩ := TowerEstimates.TowerData.schedule_sizes T' k Cg hstate'
  have hpin : ∀ j, j + 1 ≤ k + 1 → Real.exp (-0.05) * T.psi0Sched (j + 1) ≤ T'.psi0 (j + 1) ∧
      0 ≤ Real.exp (-0.05) * T.psi0Sched (j + 1) := by
    intro j hj
    have hSched : T'.psi0Sched (j + 1) = T.psi0Sched (j + 1) := (hsc2 (j + 1) hj).2
    have hS0 : 0 ≤ T.psi0Sched (j + 1) := by rw [← hSched]; exact (hsz2 (j + 1) (by omega) hj).1.le
    have hexp : Real.exp (-0.05) ≤ Real.exp (-0.042) := Real.exp_le_exp.2 (by norm_num)
    refine ⟨?_, mul_nonneg (Real.exp_pos _).le hS0⟩
    have hlow : Real.exp (-0.042) * T'.psi0Sched (j + 1) ≤ T'.psi0 (j + 1) := by
      rcases Nat.lt_or_ge (j + 1) (k + 1) with hlt | hge
      · exact (hsz1 (j + 1) (by omega) (by omega)).2.2.1
      · have hjk : j = k := by omega
        subst hjk
        have hwin := stepFacts_suppliers_aux_sc_window hcond (T'.manStart (j + 1))
            ⟨hrun.tD_gt.1.le, hrun.tD_gt.2.le⟩
        have hAf : 0 < T'.Aflat j := by
          have := (hsc1 j le_rfl).2.2.2.2.1; rw [this]; exact hSR.Aflat_pos j le_rfl
        have hst : (T'.P (j + 1)).steer = T'.steerSched (j + 1) := by
          rw [(hsc2 (j + 1) le_rfl).1]; exact hrun.sched.1
        have h1 : Real.exp (-(1e-6 : ℝ)) * T'.frakA j ≤ T'.frakAman j := by
          unfold TowerData.frakA TowerData.frakAman
          have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hAf).1 hwin.1) hD.kpos.le
          linarith
        have h2 : T'.frakAman j ≤ Real.exp 0.123 * T'.frakA j := by
          unfold TowerData.frakA TowerData.frakAman
          have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hAf).1 hwin.2) hD.kpos.le
          linarith
        exact (hsz4 hst hrun.sched.2 h1 h2).2.1
    rw [hSched] at hlow
    exact (mul_le_mul_of_nonneg_right hexp hS0).trans hlow
  obtain ⟨h0, h1, h2⟩ := abs10UpTo_of_sched T Cε (k + 1) hD.abs10
  refine ⟨by rw [hepsJ 0 (Nat.zero_le _)]; exact h0, fun j hj ↦ ?_, ?_⟩
  · rw [hepsJ j (by omega)]
    obtain ⟨ha, hb⟩ := h1 j hj
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
    exact pow_le_pow_left₀ (hpin j hj).2 (hpin j hj).1 2
  · rw [Finset.sum_congr rfl fun j hj ↦ hepsJ j (by simp at hj; omega)]
    exact h2

end Tower
end BoussinesqBlowup
