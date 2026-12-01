/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.LocalStep
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.AngleFan
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.StageFamily.Uniqueness

/-!
# The family of stage runs

Stage runs extend a little past their end (`stageSystem_extend`): the records regenerate along an
extension, and a landed partial run is relabelled as a stage run with a smooth stirrer. The landing
function of a family of stage runs is continuous on `[0.2, 1.60]` (`landing_continuous`). Lemma H0
builds the family `run` of stage runs, one for every hump length (`lemmaH0`). The uniqueness of
stage runs `stageRun_unique` is in `BoussinesqBlowup.StageStep.NextStage.StageFamily.Uniqueness`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The records regenerate along an extension: a run with its carried facts and records at `t₀` has
its records on the whole extension. -/
private theorem stageSystem_extend_aux_regen {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T T' : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (hsteer : 0 < T.steerSched (k + 1)) (hAflat : 0 < T.Aflat k) (t₀ t₁ : ℝ)
    (ht₀ : t₀ ∈ Icc (T.t k) t₁)
    (hrun : IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hcap : t₁ - t₀ ≤
      0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)))
    (hslow0 : T'.manStart (k + 1) ≤ t₀ → T'.varpiS k * (t₀ - T'.manStart (k + 1)) ≤ 3.7)
    (hnl0 : ∀ sv, Evolution.Tower.Crossed T' k sv → T'.slow k t₀ ≤ sv + c.D) :
    ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s := by
  have hmono : T.t (k - 1) ≤ T.t k :=
    (hD.state.1.t_mono.le_iff_le (by simp) (by simp)).mpr (Nat.sub_le k 1)
  have hlt : T.t k < T'.manStart (k + 1) := stepFacts_suppliers_aux_pr_lt hrun
  have hmaxpos : 0 < (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) := by
    exact mul_pos hsteer (Real.rpow_pos_of_pos (by have := hD.kpos; positivity) _)
  have helapsed : ∀ ts ∈ Icc (T.t k) t₁, (∀ s ∈ Ico (T.t k) ts, StageCarried Cg T T' k s) →
      T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8 := by
    intro ts hts hw hms
    rcases hms.lt_or_eq with hlt' | heq
    swap
    · rw [heq, sub_self, zero_mul]; norm_num
    set u := (T'.manStart (k + 1) + ts) / 2 with hu
    have hu1 : T'.manStart (k + 1) < u := by rw [hu]; linarith
    have hu2 : u < ts := by rw [hu]; linarith
    have hwin := stepFacts_suppliers_aux_sc_window (hw u ⟨by linarith, hu2⟩).1 (T'.manStart (k + 1))
        ⟨hlt.le, hu1.le⟩
    obtain ⟨hcl, -, hϖmax, hϖpos⟩ :=
      stepFacts_suppliers_aux_clock_alg T T' k c βnext t₁ hD.kpos hsteer hAflat hmono hrun
        (by linarith [hts.2]) hwin
    have hbud : T'.varpiS k * (ts - T'.manStart (k + 1)) ≤ 3.75 := by
      have h2 : T'.varpiS k * (t₁ - t₀) ≤ 0.05 := by
        calc T'.varpiS k * (t₁ - t₀) ≤
              (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) *
              (0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ))) :=
              mul_le_mul hϖmax hcap (by linarith [ht₀.2]) hmaxpos.le
          _ = 0.05 := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hmaxpos.ne'
      by_cases hm0 : T'.manStart (k + 1) ≤ t₀
      · have h1 := hslow0 hm0
        have : T'.varpiS k * (ts - T'.manStart (k + 1)) =
            T'.varpiS k * (t₀ - T'.manStart (k + 1)) + T'.varpiS k * (ts - t₀) := by ring
        have h3 : T'.varpiS k * (ts - t₀) ≤ T'.varpiS k * (t₁ - t₀) :=
          mul_le_mul_of_nonneg_left (by linarith [hts.2]) hϖpos.le
        linarith
      · push Not at hm0
        have h3 : T'.varpiS k * (ts - T'.manStart (k + 1)) ≤ T'.varpiS k * (t₁ - t₀) :=
          mul_le_mul_of_nonneg_left (by linarith [hts.2]) hϖpos.le
        linarith
    calc (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k)
        ≤ (ts - T'.manStart (k + 1)) * (Real.exp (5e-7) * T'.varpiS k) :=
          mul_le_mul_of_nonneg_left hcl (by linarith)
      _ = Real.exp (5e-7) * (T'.varpiS k * (ts - T'.manStart (k + 1))) := by ring
      _ ≤ Real.exp (5e-7) * 3.75 := mul_le_mul_of_nonneg_left hbud (Real.exp_pos _).le
      _ ≤ 3.8 := stageSystem_extend_aux_exp_small
  have hov : ∀ ts ∈ Icc (T.t k) t₁, (∀ s ∈ Ico (T.t k) ts, StageCarried Cg T T' k s) →
      ∀ sv, Evolution.Tower.Crossed T' k sv → T'.slow k ts ≤ sv + c.D + 1 / 20 := by
    intro ts hts hw sv hcr
    have hsv : 0 < sv := hcr.1
    have hDp : 0 < c.D := c.pos
    have hϖnn : 0 ≤ T'.varpiS k :=
      stageSystem_extend_aux_varpiS_nonneg T T' k c βnext t₁ hrun hsteer
    have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - T'.manStart (k + 1)) := by
      intro u; unfold TowerData.slow TowerData.varpiS; ring
    by_cases hms : ts ≤ T'.manStart (k + 1)
    · have : T'.slow k ts ≤ 0 := by
        rw [hslow_eq]; exact mul_nonpos_of_nonneg_of_nonpos hϖnn (by linarith)
      linarith
    · push Not at hms
      set u := (T'.manStart (k + 1) + ts) / 2 with hu
      have hu1 : T'.manStart (k + 1) < u := by rw [hu]; linarith
      have hu2 : u < ts := by rw [hu]; linarith
      have hwin := stepFacts_suppliers_aux_sc_window (hw u ⟨by linarith, hu2⟩).1
          (T'.manStart (k + 1)) ⟨hlt.le, hu1.le⟩
      obtain ⟨-, -, hϖmax, hϖpos⟩ :=
        stepFacts_suppliers_aux_clock_alg T T' k c βnext t₁ hD.kpos hsteer hAflat hmono hrun
          (by linarith [hts.2]) hwin
      have h2 : T'.varpiS k * (t₁ - t₀) ≤ 0.05 := by
        calc T'.varpiS k * (t₁ - t₀) ≤
              (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) *
              (0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ))) :=
              mul_le_mul hϖmax hcap (by linarith [ht₀.2]) hmaxpos.le
          _ = 0.05 := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hmaxpos.ne'
      have h3 : T'.varpiS k * (ts - t₀) ≤ T'.varpiS k * (t₁ - t₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hts.2]) hϖpos.le
      have h4 : T'.slow k ts = T'.slow k t₀ + T'.varpiS k * (ts - t₀) := by
        rw [hslow_eq, hslow_eq]; ring
      have h5 := hnl0 sv hcr
      linarith
  have ch := fun ts (hts : ts ∈ Icc (T.t k) t₁) (hw : ∀ s ∈ Ico (T.t k) ts,
      StageCarried Cg T T' k s) ↦
    theoremH_chain_at NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun hB ts hts (helapsed ts hts hw)
      (hov ts hts hw) hw
  have key := theoremH_bootstrap_aux_induction (T.t k) t₁ (fun s ↦ StageCarried Cg T T' k s)
    (fun t ht hw ↦ (ch t ht hw).2.1)
    (fun t ht hw ↦ (ch t ⟨ht.1, ht.2.le⟩ (fun s hs ↦ hw s ⟨hs.1, hs.2.le⟩)).2.2)
  intro s hs
  exact (ch s hs (fun u hu ↦ key u ⟨hu.1, hu.2.le.trans hs.2⟩)).1

/-- A recipe transported along equalities of degree and background keeps its kinematics and layers.
-/
private theorem stageSystem_extend_aux_kin_transport {κ' : ℝ} {M M' : ℕ} (hM : M = M')
    {B B' : Background} (hB : B = B')
    (R : RecipeKin κ' M B) (Pr' : Profiles) (p : LayerParams) (N : ℝ) :
    ∃ R' : RecipeKin κ' M' B', (∀ t x, R'.X t x = R.X t x) ∧ (∀ t s, R'.Phi t s = R.Phi t s) ∧
      (∀ t s, R'.Rhat t s = R.Rhat t s) ∧
      ∀ t x, thetaLayer Pr' p R' N t x = thetaLayer Pr' p R N t x ∧
        omegaLayer Pr' p R' N t x = omegaLayer Pr' p R N t x ∧ uLayer Pr' p R' N t x =
          uLayer Pr' p R N t x := by
  subst hM; subst hB
  exact ⟨R, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- A partial run can be relabelled with a new parking time `tD`, hump length and `Λ` without
changing its stirrer, kinematics or layers. -/
theorem stageSystem_extend_aux_relabel_run {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext t₁ tD Λ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK) :
    ∃ Tf : TowerData κ Pr, IsPartialRun T Tf k c βnext t₁ ∧ Tf.BaseOK ∧ Tf.ψ = T'.ψ ∧
    Tf.manStart = T'.manStart ∧
      Tf.psi0 (k + 1) = T'.psi0 (k + 1) ∧ Tf.childC k = T'.childC k ∧ Tf.varpiS k = T'.varpiS k ∧
      Tf.slow k = T'.slow k ∧
      Tf.ofSlow k = T'.ofSlow k ∧ Tf.t (k + 1) = tD ∧ Tf.Dsel k = c.D ∧ (Tf.P (k + 1)).Λ = Λ ∧
      Tf.growth (k + 1) = T'.growth (k + 1) ∧
      (Tf.X = T'.X ∧ Tf.Phi = T'.Phi ∧ Tf.Rhat = T'.Rhat ∧ ∀ m, m ≤ k → Tf.θL m = T'.θL m ∧
        Tf.omL m = T'.omL m ∧ Tf.uL m = T'.uL m) := by
  obtain ⟨R₁, hK₁, -⟩ := stepFacts_suppliers_aux_pr_kin hrun (k + 1) (by omega) le_rfl
  let p : LayerParams := ⟨(T'.P (k + 1)).β, Λ, (T'.P (k + 1)).steer, (T'.P (k + 1)).aPrev,
      (T'.P (k + 1)).β_pos,
    (T'.P (k + 1)).β_le, (T'.P (k + 1)).aPrev_pos⟩
  let D : ℝ := c.D
  let θn : ℝ → R2 → ℝ := fun t x ↦ thetaLayer Pr p R₁ (T'.N k) t x
  let omn : ℝ → R2 → ℝ := fun t x ↦ omegaLayer Pr p R₁ (T'.N k) t x
  let un : ℝ → R2 → R2 := fun t x ↦ uLayer Pr p R₁ (T'.N k) t x
  let Tf : TowerData κ Pr := ⟨T'.base, Function.update T'.P (k + 1) p,
      Function.update T'.t (k + 1) tD, T'.manStart, T'.ψ,
    Function.update T'.Dsel k D, Function.update T'.θL (k + 1) θn,
      Function.update T'.omL (k + 1) omn,
    Function.update T'.uL (k + 1) un, T'.X, T'.Phi, T'.Rhat⟩
  have rl_ψ : Tf.ψ = T'.ψ := rfl
  have rl_base : Tf.base = T'.base := rfl
  have rl_X : Tf.X = T'.X := rfl
  have rl_Rhat : Tf.Rhat = T'.Rhat := rfl
  have rl_manStart : Tf.manStart = T'.manStart := rfl
  have rl_t : ∀ {m : ℕ} (_ : m ≠ k + 1), Tf.t m = T'.t m := by
    intro m hm
    change Function.update T'.t (k + 1) tD m = T'.t m; rw [Function.update_of_ne hm]
  have rl_t_same : Tf.t (k + 1) = tD := by
    change Function.update T'.t (k + 1) tD (k + 1) = tD; rw [Function.update_self]
  have rl_P : ∀ {m : ℕ} (_ : m ≠ k + 1), Tf.P m = T'.P m := by
    intro m hm
    change Function.update T'.P (k + 1) p m = T'.P m; rw [Function.update_of_ne hm]
  have rl_P_same : Tf.P (k + 1) = p := by
    change Function.update T'.P (k + 1) p (k + 1) = p; rw [Function.update_self]
  have rl_Dsel : ∀ {m : ℕ} (_ : m ≠ k), Tf.Dsel m = T'.Dsel m := by
    intro m hm
    change Function.update T'.Dsel k D m = T'.Dsel m; rw [Function.update_of_ne hm]
  have rl_Dsel_same : Tf.Dsel k = D := by
    change Function.update T'.Dsel k D k = D; rw [Function.update_self]
  have rl_θL : ∀ {m : ℕ} (_ : m ≠ k + 1), Tf.θL m = T'.θL m := by
    intro m hm
    change Function.update T'.θL (k + 1) θn m = T'.θL m; rw [Function.update_of_ne hm]
  have rl_omL : ∀ {m : ℕ} (_ : m ≠ k + 1), Tf.omL m = T'.omL m := by
    intro m hm
    change Function.update T'.omL (k + 1) omn m = T'.omL m; rw [Function.update_of_ne hm]
  have rl_uL : ∀ {m : ℕ} (_ : m ≠ k + 1), Tf.uL m = T'.uL m := by
    intro m hm
    change Function.update T'.uL (k + 1) un m = T'.uL m; rw [Function.update_of_ne hm]
  have rl_θL_same : Tf.θL (k + 1) = θn := by
    change Function.update T'.θL (k + 1) θn (k + 1) = θn; rw [Function.update_self]
  have rl_omL_same : Tf.omL (k + 1) = omn := by
    change Function.update T'.omL (k + 1) omn (k + 1) = omn; rw [Function.update_self]
  have rl_uL_same : Tf.uL (k + 1) = un := by
    change Function.update T'.uL (k + 1) un (k + 1) = un; rw [Function.update_self]
  have rl_tIn : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.tIn m = T'.tIn m := by
    intro m hm
    unfold TowerData.tIn; exact rl_t (m := m - 1) (by omega)
  have rl_N : ∀ {m : ℕ} (_ : m ≠ k + 1), Tf.N m = T'.N m := by
    intro m hm
    unfold TowerData.N; rw [rl_base, rl_P hm]
  have rl_xiN : ∀ (m : ℕ), Tf.xiN m = T'.xiN m := by
    intro m
    funext t; unfold TowerData.xiN; rw [rl_ψ, rl_X]
  have rl_uSt : Tf.uSt = T'.uSt := rfl
  have rl_omSt : Tf.omSt = T'.omSt := rfl
  have rl_Ult : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.Ult m = T'.Ult m := by
    intro m hm
    funext t x; unfold TowerData.Ult
    rw [rl_uSt]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [rl_uL (by simp at hi; omega)]
  have rl_Thlt : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.Thlt m = T'.Thlt m := by
    intro m hm
    funext t x; unfold TowerData.Thlt
    exact Finset.sum_congr rfl fun i hi ↦ by rw [rl_θL (by simp at hi; omega)]
  have rl_Omlt : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.Omlt m = T'.Omlt m := by
    intro m hm
    funext t x; unfold TowerData.Omlt
    rw [rl_omSt]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [rl_omL (by simp at hi; omega)]
  have rl_frameAt : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.frameAt m = T'.frameAt m := by
    intro m hm
    unfold TowerData.frameAt; rw [rl_ψ, rl_X, rl_tIn hm]
  have rl_bg : ∀ {m : ℕ} (_ : m ≤ k + 1) (τ : ℝ), Tf.bg m τ = T'.bg m τ := by
    intro m hm τ
    unfold TowerData.bg
    rw [rl_tIn hm, rl_ψ, rl_Ult hm, rl_Thlt hm,
    rl_Omlt hm, rl_frameAt hm]
  have rl_Dlt : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.Dlt m = T'.Dlt m := by
    intro m hm
    funext t; unfold TowerData.Dlt; rw [rl_bg hm]
  have rl_Strue : Tf.Strue k = T'.Strue k := by
    funext t; unfold TowerData.Strue; rw [rl_Dlt (m := k) (by omega), rl_ψ, rl_xiN]
  have rl_growth : ∀ {m : ℕ} (_ : m ≤ k + 1), Tf.growth m = T'.growth m := by
    intro m hm
    funext t; unfold TowerData.growth; rw [rl_Rhat, rl_tIn hm]
  have rl_ramp : ∀ {m : ℕ} (_ : m ≤ k + 1) (_ : 1 ≤ m), Tf.ramp m = T'.ramp m := by
    intro m hm hm1
    funext t; unfold TowerData.ramp
    rw [rl_N (m := m - 1) (by omega), rl_tIn hm]
  have rl_Theta : ∀ {m : ℕ} (_ : m ≤ k), Tf.Theta m = T'.Theta m := by
    intro m hm
    funext t; unfold TowerData.Theta
    by_cases h0 : m = 0
    · simp [h0, rl_base]
    · rw [ite_eq_right h0, ite_eq_right h0,
          rl_ramp (m := m) (by omega) (Nat.one_le_iff_ne_zero.mpr h0),
    rl_P (m := m) (by omega), rl_growth (m := m) (by omega)]
  have rl_Agrad : ∀ {m : ℕ} (_ : m ≤ k), Tf.Agrad m = T'.Agrad m := by
    intro m hm
    funext t; unfold TowerData.Agrad TowerData.xi
    rw [rl_Theta hm, rl_N (m := m) (by omega), rl_xiN]
  have rl_frakAman : Tf.frakAman k = T'.frakAman k := by
    unfold TowerData.frakAman; rw [rl_Agrad le_rfl, rl_manStart]
  have rl_psi0 : ∀ (_ : p.psi0 = (T'.P (k + 1)).psi0), Tf.psi0 (k + 1) = T'.psi0 (k + 1) := by
    intro hp
    unfold TowerData.psi0; rw [rl_P_same, hp]
  have rl_childC : ∀ (_ : p.psi0 = (T'.P (k + 1)).psi0), Tf.childC k = T'.childC k := by
    intro hp
    funext t; unfold TowerData.childC; rw [rl_psi0 hp, rl_xiN, rl_xiN]
  have rl_varpiS : ∀ (_ : p.psi0 = (T'.P (k + 1)).psi0), Tf.varpiS k = T'.varpiS k := by
    intro hp
    unfold TowerData.varpiS
    rw [rl_psi0 hp, rl_Agrad le_rfl, rl_manStart]
  have rl_slow : ∀ (_ : p.psi0 = (T'.P (k + 1)).psi0), Tf.slow k = T'.slow k := by
    intro hp
    funext t; unfold TowerData.slow
    rw [rl_psi0 hp, rl_Agrad le_rfl, rl_manStart]
  have rl_ofSlow : ∀ (_ : p.psi0 = (T'.P (k + 1)).psi0), Tf.ofSlow k = T'.ofSlow k := by
    intro hp
    funext s; unfold TowerData.ofSlow; rw [rl_varpiS hp, rl_manStart]
  have hpsi0 : p.psi0 = (T'.P (k + 1)).psi0 := rfl
  refine ⟨Tf, ?_, ?_, rfl, rfl, rl_psi0 hpsi0, rl_childC hpsi0, rl_varpiS hpsi0, rl_slow hpsi0,
      rl_ofSlow hpsi0, rl_t_same,
    rl_Dsel_same, by rw [rl_P_same], rl_growth le_rfl,
    ⟨rfl, rfl, rfl, fun m hm ↦ ⟨rl_θL (by omega), rl_omL (by omega), rl_uL (by omega)⟩⟩⟩
  · obtain ⟨hag, hβ, hst, hkt, hlt, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hrun
    have hpsi : p.psi0 = (T'.P (k + 1)).psi0 := rfl
    have Epsi := rl_psi0 hpsi
    have EC := rl_childC hpsi
    have ES := rl_Strue
    have Esl := rl_slow hpsi
    have Efr := rl_frakAman
    refine ⟨?_, ?_, ?_, hkt, hlt, ?_, ?_, ?_, ?_, h10, by rw [ES]; exact h11, ?_, ?_, ?_⟩
    · refine ⟨hag.base, fun m hm ↦ ⟨?_, fun hmk ↦ ?_⟩, fun m hm ↦
          ⟨?_, (hag.times m hm).2⟩, hag.control,
        hag.control_deriv, fun m hm t' ht' ↦ ?_, hag.kin⟩
      · rw [rl_P (m := m) (by omega)]; exact (hag.params m hm).1
      · rw [rl_Dsel (m := m) (by omega)]; exact (hag.params m hm).2 hmk
      · rw [rl_t (m := m) (by omega)]; exact (hag.times m hm).1
      · rw [rl_θL (m := m) (by omega), rl_omL (m := m) (by omega),
          rl_uL (m := m) (by omega)]
        exact hag.fields m hm t' ht'
    · rw [rl_P_same]; exact hβ
    · rw [rl_P_same]; exact hst
    · rw [EC, Epsi]; exact h6
    · rw [EC, Epsi]; exact h7
    · rw [EC, Epsi]; exact h8
    · intro t' ht'
      have := h9 t' ht'
      rw [ES]; exact this
    · intro m hm1 hm
      rw [rl_tIn hm]
      exact h12 m hm1 hm
    · intro hms
      refine ⟨?_, ?_⟩
      · rw [rl_P_same, Efr]; exact (h13 hms).1
      · rw [Epsi, Esl, EC, ES]; exact (h13 hms).2
    · intro m hm1 hm
      rcases Nat.lt_or_eq_of_le hm with hlt' | heq
      · obtain ⟨R, hK, hreal⟩ := h14 m hm1 hm
        have hP : T'.P m = Tf.P m := (rl_P (m := m) (by omega)).symm
        have hBg : T'.bg m t₁ = Tf.bg m t₁ := (rl_bg hm t₁).symm
        obtain ⟨R', hX', hPhi', hRhat', hL'⟩ :=
          stageSystem_extend_aux_kin_transport (congrArg LayerParams.M hP) hBg R Pr
            (Tf.P m) (T'.N (m - 1))
        refine ⟨R', ⟨fun t' ht' x ↦ ?_, fun s hs t' ht' ↦
            ?_, fun s hs t' ht' ↦ ?_⟩, fun t' ht' x ↦ ?_⟩
        · rw [hX']; rw [rl_tIn hm] at ht'; exact hK.X_eq t' ht' x
        · rw [hPhi']; rw [rl_tIn hm] at hs ht'; exact hK.Phi_eq s hs t' ht'
        · rw [hRhat']; rw [rl_tIn hm] at hs ht'; exact hK.Rhat_eq s hs t' ht'
        · rw [rl_tIn hm] at ht'
          obtain ⟨a, b, c'⟩ := hreal t' ht' x
          obtain ⟨l1, l2, l3⟩ := hL' t' x
          rw [rl_N (m := m - 1) (by omega), rl_θL (m := m) (by omega),
            rl_omL (m := m) (by omega), rl_uL (m := m) (by omega), l1, l2, l3, ← hP]
          exact ⟨a, b, c'⟩
      · subst heq
        have hP : p = Tf.P (k + 1) := (rl_P_same).symm
        have hBg : T'.bg (k + 1) t₁ = Tf.bg (k + 1) t₁ :=
          (rl_bg le_rfl t₁).symm
        have hM : (T'.P (k + 1)).M = (Tf.P (k + 1)).M := by rw [← hP]; rfl
        obtain ⟨R', hX', hPhi', hRhat', hL'⟩ :=
          stageSystem_extend_aux_kin_transport hM hBg R₁ Pr (Tf.P (k + 1)) (T'.N k)
        have hL₁ : ∀ t x, thetaLayer Pr (Tf.P (k + 1)) R₁ (T'.N k) t x = θn t x ∧
            omegaLayer Pr (Tf.P (k + 1)) R₁ (T'.N k) t x = omn t x ∧
            uLayer Pr (Tf.P (k + 1)) R₁ (T'.N k) t x = un t x := by
          intro t x; rw [rl_P_same]; exact ⟨rfl, rfl, rfl⟩
        refine ⟨R', ⟨fun t' ht' x ↦ ?_, fun s hs t' ht' ↦
            ?_, fun s hs t' ht' ↦ ?_⟩, fun t' _ x ↦ ?_⟩
        · rw [hX']; rw [rl_tIn le_rfl] at ht'; exact hK₁.X_eq t' ht' x
        · rw [hPhi']; rw [rl_tIn le_rfl] at hs ht'; exact hK₁.Phi_eq s hs t' ht'
        · rw [hRhat']; rw [rl_tIn le_rfl] at hs ht'; exact hK₁.Rhat_eq s hs t' ht'
        · obtain ⟨l1, l2, l3⟩ := hL' t' x
          obtain ⟨m1, m2, m3⟩ := hL₁ t' x
          rw [show k + 1 - 1 = k from rfl, rl_N (m := k) (by omega), rl_θL_same, rl_omL_same,
            rl_uL_same, l1, l2, l3, m1, m2, m3]
          exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨t0, rest, fw, norm, N0, th0, u0, om0, b1, s1, un1, ms1, fg⟩ := hB
    have Exi0 : Tf.xi 0 = T'.xi 0 := by
      funext t; unfold TowerData.xi; rw [rl_N (m := 0) (by omega), rl_xiN]
    have EOm0 : Tf.Om0 = T'.Om0 := rfl
    have Ebp : Tf.basePsi = T'.basePsi := by
      funext t x; unfold TowerData.basePsi; rw [EOm0, rl_base, Exi0, rl_ψ]
    have Ewh : Tf.whatD 1 = T'.whatD 1 := by
      funext t; unfold TowerData.whatD; rw [rl_Rhat, rl_tIn (m := 1) (by omega)]
    have rl_Pβ : ∀ m, (Tf.P m).β = (T'.P m).β := by
      intro m; by_cases hm : m = k + 1
      · subst hm; rw [rl_P_same]
      · rw [rl_P hm]
    have rl_Pst : ∀ m, (Tf.P m).steer = (T'.P m).steer := by
      intro m; by_cases hm : m = k + 1
      · subst hm; rw [rl_P_same]
      · rw [rl_P hm]
    have rl_Pap : ∀ m, (Tf.P m).aPrev = (T'.P m).aPrev := by
      intro m; by_cases hm : m = k + 1
      · subst hm; rw [rl_P_same]
      · rw [rl_P hm]
    have Egr1 : Tf.growth 1 = T'.growth 1 := by
      funext t; unfold TowerData.growth; rw [rl_Rhat, rl_tIn (m := 1) (by omega)]
    refine ⟨?_, ?_, fw, norm, N0, ?_, ?_, ?_, ?_, ?_, ?_, ms1, ?_⟩
    · rw [rl_t (m := 0) (by omega)]; exact t0
    · refine ⟨by rw [rl_ψ]; exact rest.1, ?_⟩
      rw [rl_ψ]
      by_cases h1 : (1 : ℕ) = k + 1
      · rw [h1, rl_t_same]
        have hw : 0 < T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0) :=
          div_pos T'.base.firstFreeLength_pos (Real.sqrt_pos.mpr (by rw [norm]; norm_num))
        have hev : T'.ψ =ᶠ[𝓝[Icc (0 : ℝ) tD] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          have hmem : Icc (0 : ℝ) tD ∩ Iio (T'.base.firstFreeLength / Real.sqrt (κ * T'.base.A0)) ∈
              𝓝[Icc (0 : ℝ) tD] (0 : ℝ) :=
            inter_mem_nhdsWithin _ (Iio_mem_nhds hw)
          filter_upwards [hmem] with s hs
          exact fw s ⟨hs.1.1, le_of_lt hs.2⟩
        rw [hev.derivWithin_eq (fw 0 ⟨le_rfl, hw.le⟩)]
        exact congrFun (derivWithin_const (Icc (0 : ℝ) tD) (0 : ℝ)) 0
      · rw [rl_t h1]; exact rest.2
    · intro t' ht' x; rw [rl_θL (m := 0) (by omega), rl_base, Exi0, rl_ψ]; exact th0 t' ht' x
    · intro t' ht' x; rw [rl_uL (m := 0) (by omega), Ebp]; exact u0 t' ht' x
    · intro t' ht' x
      rw [rl_omL (m := 0) (by omega), rl_uL (m := 0) (by omega)]; exact om0 t' ht' x
    · rw [rl_Pβ]; exact b1
    · rw [rl_Pst]; exact s1
    · rw [rl_Pap, rl_base]; exact un1
    · intro t' ht'
      rw [Egr1, Ewh, rl_base]; exact fg t' (by rwa [rl_manStart] at ht')

/-- The realised control depends on the child tilt only through its value at `s`. -/
theorem stageSystem_extend_aux_fRC_congr (ψ₀ σv D sv : ℝ) {C C' : ℝ → ℝ} {s : ℝ} (h : C s = C' s) :
    ReducedSystem.flatRealizedControl ψ₀ σv D sv C s =
      ReducedSystem.flatRealizedControl ψ₀ σv D sv C' s := by
  unfold ReducedSystem.flatRealizedControl; rw [h]

/-- A partial run that has crossed and finished its hump realises the excursion of the flat scheme.
-/
theorem stageSystem_extend_aux_manoeuvre_of_partial {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hϖ : 0 < T'.varpiS k) (sv : ℝ) (hsv0 : 0 < sv)
    (hsvb : ∀ s ∈ Ico 0 sv, overTilt (T'.psi0 (k + 1)) (flatControl s)
      (T'.childC k (T'.ofSlow k s)) < 1)
    (hsv1 : overTilt (T'.psi0 (k + 1)) (flatControl sv) (T'.childC k (T'.ofSlow k sv)) = 1)
    (htD : T'.ofSlow k (sv + c.D) ≤ t₁) :
    ∃ ψref : ℝ → ℝ, ψref (T'.manStart (k + 1)) = T'.ψ (T'.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T'.manStart (k + 1)) (T'.ofSlow k (sv + c.D)),
        HasDerivWithinAt ψref (-(T'.Strue k t'))
          (Icc (T'.manStart (k + 1)) (T'.ofSlow k (sv + c.D))) t') ∧
      flatScheme.IsExcursion (T'.psi0 (k + 1)) c.D
        (fun s ↦ T'.ψ (T'.ofSlow k s) - ψref (T'.ofSlow k s)) (fun s ↦ T'.childC k (T'.ofSlow k s))
        (T'.slow k (T'.ofSlow k (sv + c.D))) := by
  have hD : 0 < c.D := c.pos
  set ms := T'.manStart (k + 1) with hms_def
  set ψ₀ := T'.psi0 (k + 1)
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold TowerData.slow TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' h; unfold TowerData.ofSlow; have := div_le_div_of_nonneg_right h hϖ.le; linarith
  have hms : ms ≤ t₁ := (hofSlow_ge _ (by linarith)).trans htD
  obtain ⟨-, ψref, pe, C, SD, h0, hder, hexc, hC⟩ := stepFacts_suppliers_aux_pr_man hrun hms
  have hCC : ∀ s, 0 ≤ s → T'.ofSlow k s ≤ t₁ → C s = T'.childC k (T'.ofSlow k s) := by grind
  have hsvt : T'.ofSlow k sv ≤ t₁ := (hofSlow_mono sv (sv + c.D) (by linarith)).trans htD
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧ (∀ s ∈ Ico 0 sv', overTilt ψ₀ (flatControl s) (C s) < 1) ∧
      overTilt ψ₀ (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) σv (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv' C s) ∧
      SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', hd', hpe, _⟩ := hexc'
  have hsv_eq : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have a := hsvb sv' ⟨hsv'0.le, h⟩
      rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvt)] at a
      linarith [h1']
    · exact h
    · have a := hb' sv ⟨hsv0.le, h⟩
      rw [hCC sv hsv0.le hsvt] at a
      linarith [hsv1]
  subst hsv_eq
  let C' : ℝ → ℝ := fun s ↦ T'.childC k (T'.ofSlow k s)
  let ψref' : ℝ → ℝ := fun t ↦
      if t ≤ t₁ then
          ψref t else T'.ψ t - ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv' C' (T'.slow k t)
  have hψref'_eq : ∀ t, t ≤ t₁ → ψref' t = ψref t := fun t ht ↦ by simp only [ψref', ite_eq_left ht]
  refine ⟨ψref', by rw [hψref'_eq ms hms]; exact h0, fun t' ht' ↦ ?_, ?_⟩
  · have h := (hder t' ⟨ht'.1, ht'.2.trans htD⟩).mono (Icc_subset_Icc_right htD)
    exact h.congr (fun u hu ↦ hψref'_eq u (hu.2.trans htD)) (hψref'_eq t' (ht'.2.trans htD))
  · refine ⟨sv', σv, hsv'0, hsvb, hsv1, ?_, fun s hs ↦ ?_, by rw [hso]⟩
    · refine hd'.congr_of_eventuallyEq ?_
          (by change overTilt ψ₀ _ (T'.childC k (T'.ofSlow k sv')) =
               _; rw [← hCC sv' hsv'0.le hsvt])
      have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
      filter_upwards [hmem] with s hs
      change overTilt ψ₀ (flatControl s) (C' s) = overTilt ψ₀ (flatControl s) (C s)
      rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvt)]
    · change T'.ψ (T'.ofSlow k s) - ψref' (T'.ofSlow k s) =
          ψ₀ * ReducedSystem.flatRealizedControl ψ₀ σv c.D sv' C' s
      by_cases hst : T'.ofSlow k s ≤ t₁
      · rw [hψref'_eq _ hst]
        have := (hC (T'.ofSlow k s) ⟨hofSlow_ge s hs, hst⟩).2
        rw [hso] at this
        rw [this, hpe s hs, stageSystem_extend_aux_fRC_congr ψ₀ σv c.D sv'
            (C' := C') (hCC s hs hst)]; ring
      · simp only [ψref', ite_eq_right hst, hso]; ring

/-- The assembly step: a landed partial run is relabelled as a stage run that extends a little past
its end with a smooth stirrer and its records. -/
private theorem stageSystem_extend_aux_assemble {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T T' : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (hsteer : 0 < T.steerSched (k + 1)) (hAflat : 0 < T.Aflat k) (t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hB : T'.BaseOK)
    (hclk : ∃ t₀ ∈ Icc (T.t k) t₁, t₁ - t₀ ≤
      0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) ∧
      (T'.manStart (k + 1) ≤ t₀ → T'.varpiS k * (t₀ - T'.manStart (k + 1)) ≤ 3.7) ∧
      (∀ sv, Evolution.Tower.Crossed T' k sv → T'.slow k t₀ ≤ sv + c.D))
    (sv : ℝ) (hsv : Evolution.Tower.Crossed T' k sv) (hland : T'.ofSlow k (sv + c.D) < t₁) :
    ∃ Tf : TowerData κ Pr, T.IsStageRun flatScheme Tf k c βnext ∧ Tf.BaseOK ∧
      ∃ ε > 0, IsPartialRun T Tf k c βnext (Tf.t (k + 1) + ε) ∧
        ContDiffOn ℝ ∞ Tf.ψ (Icc (T.t k) (Tf.t (k + 1) + ε)) ∧
        ∀ s ∈ Icc (T.t k) (Tf.t (k + 1) + ε), StageRecords Cg Cε T Tf k s := by
  have hk : 1 ≤ k := hD.hk
  have hmonoS := hD.state.1.t_mono
  have hmono' : MonotoneOn T.t {i | i ≤ k} := hmonoS.monotoneOn
  have hmono : T.t (k - 1) ≤ T.t k := hmono' (by simp) (by simp) (Nat.sub_le k 1)
  have htk : 0 < T.t k := by
    have := hmonoS (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hD.state.1.t_zero] at this
  have hDpos : 0 < c.D := c.pos
  set tD := T'.ofSlow k (sv + c.D) with htD
  set Λ := Real.log (T'.growth (k + 1) tD)
  obtain ⟨Tf, hrunf, hBf, _, Emsf, Epsi0, EchildC, EvarpiS, Eslow, EofSlow, Et,
      Edsel, EΛ, Egrowth, -⟩ :=
    stageSystem_extend_aux_relabel_run T T' k c βnext t₁ tD Λ hrun hB
  have Ems : Tf.manStart (k + 1) = T'.manStart (k + 1) := by rw [Emsf]
  obtain ⟨t₀, ht₀, hcap, hsl, hnl0⟩ := hclk
  have hrecf := stageSystem_extend_aux_regen NStar Cg Cε Nrow Kexp T Tf k βnext hD c hsteer hAflat
      t₀ t₁ ht₀ hrunf hBf hcap
    (by rw [Ems, EvarpiS]; exact hsl)
    (by
      intro sv' hcr'
      have hcrT : Evolution.Tower.Crossed T' k sv' := by
        obtain ⟨h0, hb, ha⟩ := hcr'
        refine ⟨h0, fun s hs ↦ ?_, ?_⟩
        · have := hb s hs; rwa [Epsi0, EofSlow, EchildC] at this
        · rwa [Epsi0, EofSlow, EchildC] at ha
      rw [Eslow]; exact hnl0 sv' hcrT)
  have hϖnn : 0 ≤ T'.varpiS k := stageSystem_extend_aux_varpiS_nonneg T T' k c βnext t₁ hrun hsteer
  have hofSlow_ge : ∀ s, 0 ≤ s → T'.manStart (k + 1) ≤ T'.ofSlow k s := by
    intro s hs; unfold TowerData.ofSlow; have := div_nonneg hs hϖnn; linarith
  have hms_tD : T'.manStart (k + 1) ≤ tD := hofSlow_ge _ (by linarith [hsv.1])
  have hms_t₁ : T'.manStart (k + 1) < t₁ := lt_of_le_of_lt hms_tD hland
  have hlt : T.t k < T'.manStart (k + 1) := stepFacts_suppliers_aux_pr_lt hrun
  have hϖpos : 0 < Tf.varpiS k := by
    set u := (T'.manStart (k + 1) + t₁) / 2 with hu
    have hwin :=
      stepFacts_suppliers_aux_sc_window (hrecf u ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩).1
          (Tf.manStart (k + 1))
      ⟨by rw [Ems]; exact hlt.le, by rw [Ems, hu]; linarith⟩
    exact (stepFacts_suppliers_aux_clock_alg T Tf k c βnext t₁ hD.kpos hsteer hAflat hmono hrunf
        (by rw [Ems]; exact hms_t₁.le) hwin).2.2.2
  have hϖpos' : 0 < T'.varpiS k := EvarpiS ▸ hϖpos
  have hms_lt_tD : T'.manStart (k + 1) < tD := by
    rw [htD]; unfold TowerData.ofSlow
    have := div_pos (show 0 < sv + c.D by linarith [hsv.1]) hϖpos'; linarith
  set ε := (t₁ - tD) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have htDε : tD + ε < t₁ := by rw [hε]; linarith
  have hkD : T.t k ≤ tD := hlt.le.trans hms_tD
  have hdiffAt : ∀ u, T.t k ≤ u → u < t₁ → DifferentiableAt ℝ Tf.ψ u := fun u hu hut ↦
    ((stepFacts_along_aux_pr_smooth hrunf).differentiableOn (by simp)).differentiableAt
      (Icc_mem_nhds (htk.trans_le hu) hut)
  have hrunf' : IsPartialRun T Tf k c βnext (tD + ε) :=
    Evolution.Tower.isPartialRun_restrict T Tf k c βnext t₁ (tD + ε) hrunf hmono'
      ⟨by linarith, htDε.le⟩
      (hdiffAt _ (by linarith) htDε)
  have hrunfD : IsPartialRun T Tf k c βnext tD :=
    Evolution.Tower.isPartialRun_restrict T Tf k c βnext t₁ tD hrunf hmono' ⟨hkD, hland.le⟩
      (hdiffAt _ hkD hland)
  have hsvf : Evolution.Tower.Crossed Tf k sv := by
    refine ⟨hsv.1, fun s hs ↦ ?_, ?_⟩
    · rw [Epsi0, EchildC, EofSlow]; exact hsv.2.1 s hs
    · rw [Epsi0, EchildC, EofSlow]; exact hsv.2.2
  obtain ⟨ψref, h0, hder, hexc⟩ :=
    stageSystem_extend_aux_manoeuvre_of_partial T Tf k c βnext t₁ hrunf hϖpos sv hsv.1
        hsvf.2.1 hsvf.2.2
    (by rw [EofSlow]; exact hland.le)
  have EtD : Tf.ofSlow k (sv + c.D) = tD := by rw [EofSlow]
  rw [EtD] at hder hexc
  have hmsf_tD : Tf.manStart (k + 1) ≤ tD := by rw [Ems]; exact hms_tD
  have hwl := stepFacts_along_aux_pr_wlaw hrunfD
  rw [min_eq_right hmsf_tD] at hwl
  have hkin := stepFacts_suppliers_aux_pr_kin hrunfD
  have F_tD : T.t k < Tf.manStart (k + 1) ∧ Tf.manStart (k + 1) < Tf.t (k + 1) :=
    ⟨stepFacts_suppliers_aux_pr_lt hrunfD, by rw [Et, Ems]; exact hms_lt_tD⟩
  have F_dsel : Tf.Dsel k = c.D := Edsel
  have F_lam : (Tf.P (k + 1)).Λ = Real.log (Tf.growth (k + 1) (Tf.t (k + 1))) := by cas
  have F_first : 1 ≤ k → ∀ t' ∈ Ico (T.t k) (Tf.manStart (k + 1)),
      Tf.childC k t' < TowerData.entryXOf (k + 1) * Tf.psi0 (k + 1) :=
    fun hk' t' ht' ↦ stepFacts_along_aux_pr_pin_first hrunfD hk' t' ⟨ht'.1,
      ht'.2.le.trans hmsf_tD⟩ ht'.2
  have F_man : ∃ ψref : ℝ → ℝ, ψref (Tf.manStart (k + 1)) = Tf.ψ (Tf.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (Tf.manStart (k + 1)) (Tf.t (k + 1)),
        HasDerivWithinAt ψref (-(Tf.Strue k t')) (Icc (Tf.manStart (k + 1)) (Tf.t (k + 1))) t') ∧
      flatScheme.IsExcursion (Tf.psi0 (k + 1)) c.D (fun s ↦
        Tf.ψ (Tf.ofSlow k s) - ψref (Tf.ofSlow k s))
        (fun s ↦ Tf.childC k (Tf.ofSlow k s)) (Tf.slow k (Tf.t (k + 1))) := by
    rw [Et]; exact ⟨ψref, h0, hder, hexc⟩
  have F_smooth : ContDiffOn ℝ ∞ Tf.ψ (Icc 0 (Tf.t (k + 1))) := by
    rw [Et]; exact stepFacts_along_aux_pr_smooth hrunfD
  have F_ends : DifferentiableAt ℝ Tf.ψ (T.t k) ∧ DifferentiableAt ℝ Tf.ψ (Tf.t (k + 1)) ∧
      deriv Tf.ψ (T.t k) = -(Tf.Strue k (T.t k)) := by
        rw [Et]; exact stepFacts_along_aux_pr_ends hrunfD
  have F_kincont : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tf.Phi m p.1 p.2)
        (Icc (Tf.tIn m) (Tf.t (k + 1)) ×ˢ Icc (Tf.tIn m) (Tf.t (k + 1))) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Tf.Rhat m p.1 p.2)
        (Icc (Tf.tIn m) (Tf.t (k + 1)) ×ˢ Icc (Tf.tIn m) (Tf.t (k + 1))) ∧
      (∀ s ∈ Icc (Tf.tIn m) (Tf.t (k + 1)), ∀ t' ∈ Icc (Tf.tIn m) (Tf.t (k + 1)),
        IsUnit (Tf.Phi m s (Tf.tIn m)) ∧
        Tf.Phi m t' s = (Tf.Phi m t' (Tf.tIn m)).comp (Ring.inverse (Tf.Phi m s (Tf.tIn m))) ∧
        IsUnit (Tf.Rhat m s (Tf.tIn m)) ∧
        Tf.Rhat m t' s = (Tf.Rhat m t' (Tf.tIn m)).comp
          (Ring.inverse (Tf.Rhat m s (Tf.tIn m)))) := by
    rw [Et]; exact stepFacts_along_aux_pr_kincont hrunfD
  have F_kin : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ∃ R : RecipeKin κ (Tf.P m).M (Tf.bg m (Tf.t (k + 1))), Tf.IsKinOn m (Tf.t (k + 1)) R := by
    rw [Et]; exact fun m hm1 hm ↦ (hkin m hm1 hm).imp fun R h ↦ h.1
  have F_real : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ∀ R : RecipeKin κ (Tf.P m).M (Tf.bg m (Tf.t (k + 1))), Tf.IsKinOn m (Tf.t (k + 1)) R →
        ∀ t' ∈ Icc (Tf.tIn m) (Tf.t (k + 1)), ∀ x,
          Tf.θL m t' x = Layer.thetaLayer Pr (Tf.P m) R (Tf.N (m - 1)) t' x ∧
          Tf.omL m t' x = Layer.omegaLayer Pr (Tf.P m) R (Tf.N (m - 1)) t' x ∧
          Tf.uL m t' x = Layer.uLayer Pr (Tf.P m) R (Tf.N (m - 1)) t' x := by
    rw [Et]
    intro m hm1 hm R hR t' ht' x
    obtain ⟨R₀, hR₀, hreal⟩ := hkin m hm1 hm
    obtain ⟨a, b, cc⟩ := hreal t' ht' x
    obtain ⟨e1, e2, e3, -, -⟩ := layer_congr_of_isKinOn Tf m tD (Tf.N (m - 1)) R₀ R hR₀ hR t' ht' x
    exact ⟨a.trans e1, b.trans e2, cc.trans e3⟩
  have hSR : T.IsStageRun flatScheme Tf k c βnext :=
    ⟨stepFacts_suppliers_aux_pr_agrees hrunfD, F_tD, stepFacts_along_aux_pr_beta hrunfD, F_dsel,
      ⟨stepFacts_suppliers_aux_pr_steer hrunfD,
        ((stepFacts_suppliers_aux_pr_man hrunfD) hmsf_tD).1⟩, F_lam, hwl,
      stepFacts_suppliers_aux_pr_lt hrunfD, stepFacts_along_aux_pr_pin_in hrunfD, F_first,
        stepFacts_along_aux_pr_pin_out hrunfD hmsf_tD, F_man, F_smooth, F_ends, F_kincont, F_kin,
      F_real⟩
  refine ⟨Tf, hSR, hBf, ε, hεpos, by rw [Et]; exact hrunf', ?_, ?_⟩
  · rw [Et]
    have h := (stepFacts_along_aux_pr_smooth hrunf').mono (Icc_subset_Icc_left htk.le)
    exact h
  · rw [Et]; intro s hs; exact hrecf s ⟨hs.1, (lt_of_le_of_lt hs.2 htDε).le⟩

/-- Every stage starts: there is a partial run up to `t k` with its base conditions. -/
private theorem stageSystem_extend_aux_initial {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ)
    (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme) :
    ∃ T₀ : TowerData κ Pr, IsPartialRun T T₀ k c βnext (T.t k) ∧ T₀.BaseOK := by
  obtain ⟨hsteer, hAflat⟩ :=
    theoremH_bootstrap_aux_steerSched_pos NStar Cg Cε Nrow Kexp T k βnext hD
  have hk : 1 ≤ k := hD.hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have hmonoS := hD.state.1.t_mono
  have hmono : T.t (k' + 1 - 1) ≤ T.t (k' + 1) :=
    hmonoS.monotoneOn (by simp) (by simp) (Nat.sub_le _ 1)
  have hβpos : 0 < βnext := lt_of_lt_of_le (by positivity) hD.betafloor
  have hβle : βnext ≤ 1 / 80 := by
    rcases hD.beta with h | h
    · rw [h]; exact (T.P (k' + 1)).β_le
    · rw [h]; linarith [(T.P (k' + 1)).β_le, (T.P (k' + 1)).β_pos]
  let p₁ : LayerParams := ⟨βnext, 0, T.steerSched (k' + 1 + 1), 1, hβpos, hβle, one_pos⟩
  obtain ⟨c', hSR, -, ε, hε, -, hψC, hwl⟩ := hD.self
  simp only [Nat.add_sub_cancel] at hSR hwl hψC
  have hψd : DifferentiableAt ℝ T.ψ (T.t (k' + 1)) := hSR.smooth_ends.2.1
  have hψ' : deriv T.ψ (T.t (k' + 1)) = -(T.Strue (k' + 1) (T.t (k' + 1))) := by
    have h1 : HasDerivWithinAt T.ψ (deriv T.ψ (T.t (k' + 1)))
        (Icc (T.t (k' + 1)) (T.t (k' + 1) + ε)) (T.t (k' + 1)) :=
      hψd.hasDerivAt.hasDerivWithinAt
    have h2 := hwl (T.t (k' + 1)) ⟨le_rfl, by linarith⟩
    exact (uniqueDiffOn_Icc (by linarith) _ ⟨le_rfl, by linarith⟩).eq_deriv _ h1 h2
  have hxi : 1 ≤ k' + 1 → T.xiN (k' + 1) (T.t (k' + 1)) ≠ 0 := by
    intro _
    obtain ⟨R, hK, -, K, hS4, -, -⟩ := hD.state.2.kin (k' + 1) (by omega) le_rfl
    have hmem : T.t (k' + 1) ∈ Icc (T.tIn (k' + 1)) (T.t (k' + 1)) :=
      ⟨by unfold TowerData.tIn; exact hmono, le_rfl⟩
    have hst := (hS4.stretch (T.t (k' + 1)) hmem).1
    rw [TowerEstimates.TowerData.xiN_eq_recipe T (k' + 1) (by omega) (T.t (k' + 1)) R hK _ hmem]
    intro h0
    have : ‖R.xiN (T.t (k' + 1))‖ = 0 := by
      change ‖Layer.xiN R.Xt (T.t (k' + 1))‖ = 0; rw [h0, norm_zero]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith
  exact Evolution.Tower.initial_partialRun T (k' + 1) βnext c p₁ hD.base
      (fun h ↦ absurd h (by omega))
      rfl rfl hsteer hxi
    (hψC.mono (Icc_subset_Icc_right (by linarith))) hψd hψ'
    (fun m hm1 hm ↦ hSR.kin_cont m hm1 hm)
    (fun m hm1 hm ↦ by
      obtain ⟨R, hR⟩ := hSR.kin m hm1 hm
      exact ⟨R, hR, hSR.realised m hm1 hm R hR⟩)

/-- For every hump length the stage can be run to its landing and a little past it: a stage run with
its base conditions, a smooth stirrer and its records up to `t (k + 1) + ε`. -/
private theorem stageSystem_extend {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr)
    (k : ℕ) (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (c : ControlMember flatScheme) :
    ∃ T' : TowerData κ Pr, T.IsStageRun flatScheme T' k c βnext ∧ T'.BaseOK ∧
      ∃ ε > 0, IsPartialRun T T' k c βnext (T'.t (k + 1) + ε) ∧
        ContDiffOn ℝ ∞ T'.ψ (Icc (T.t k) (T'.t (k + 1) + ε)) ∧
        ∀ s ∈ Icc (T.t k) (T'.t (k + 1) + ε), StageRecords Cg Cε T T' k s := by
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hsteer, hAflat⟩ :=
    theoremH_bootstrap_aux_steerSched_pos NStar Cg Cε Nrow Kexp T k βnext hD
  have hmono : T.t (k - 1) ≤ T.t k :=
    (hD.state.1.t_mono.le_iff_le (by simp) (by simp)).mpr (Nat.sub_le k 1)
  have hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N := by
    intro m hm1 hm
    have hβ := (T.P m).β_pos
    have hC : 0 ≤ Cg (T.P m).β := by
      have h1 := hD.cg _ hβ (T.P m).β_le
      have h2 : 0 < 8 / (T.P m).β := div_pos (by norm_num) hβ
      linarith
    have hN : Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg (T.P m).β ≤ (T.P m).N := by
      have h := hD.thr m hm1 hm
      unfold TowerData.N at h
      rw [ite_eq_right (by omega)] at h
      exact (hD.ndom _ hβ).trans h
    exact (nstar_spec (thr4Of Pr Cg Kexp) Cg (T.P m).β (T.P m).N hβ hC hN).2
  obtain ⟨Γ, hΓ0⟩ := stepFacts_along Cg Cε T k hk βnext c hD.state hD.self hD.base hthr
  have hΓ : ∀ (T' : TowerData κ Pr) (t₀ : ℝ), T.t k ≤ t₀ →
      IsPartialRun T T' k c βnext t₀ → T'.BaseOK →
      (∀ s ∈ Icc (T.t k) t₀, StageRecords Cg Cε T T' k s) →
      Evolution.Tower.NotLandedBefore T' k c t₀ →
      Evolution.Tower.StepFacts T T' k βnext c t₀ Γ :=
    fun T' t₀ hkt hrun hB hrec hnl ↦ by
      have hmono' : MonotoneOn T.t {i | i ≤ k} := hD.state.1.t_mono.monotoneOn
      obtain ⟨hAeq, hA1⟩ := one_le_aflat_child_tk (Cε := Cε) hk hD.state hD.abs10
        (fun i hi ↦ hD.jetsPrefix i hi (T.t k)
          ⟨hmono' (show i ∈ {i | i ≤ k} from hi) (show k ∈ {i | i ≤ k} from le_refl k) hi, le_rfl⟩)
        (stepFacts_suppliers_aux_pr_agrees hrun)
      exact hΓ0 T' t₀ hkt hrun hB (by rw [hAeq t₀ hkt]; exact hA1)
        (fun t' ht' ↦ (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c T' t₀ hrun t' ht'
          (fun s hs ↦ (hrec s ⟨hs.1, hs.2.trans ht'.2⟩).2.2.1)).1) hrec hnl
  obtain ⟨δ, hδ, hstep⟩ := Evolution.Tower.local_step T k βnext c Γ
  obtain ⟨T₀, hrun₀, hB₀⟩ := stageSystem_extend_aux_initial NStar Cg Cε Nrow Kexp T k βnext hD c
  have hmaxpos : 0 < (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) := by
    exact mul_pos hsteer (Real.rpow_pos_of_pos (by have := hD.kpos; positivity) _)
  set η :=
    min δ (0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ))) with hη
  have hηpos : 0 < η := lt_min hδ (div_pos (by norm_num) hmaxpos)
  have hηδ : η ≤ δ := min_le_left _ _
  have hdich : ∀ (T' : TowerData κ Pr) (t : ℝ), T.t k ≤ t → IsPartialRun T T' k c βnext t →
      (∀ s ∈ Icc (T.t k) t, StageRecords Cg Cε T T' k s) →
      Evolution.Tower.StepFacts T T' k βnext c t Γ →
      ∀ t' ∈ Ico (T'.manStart (k + 1)) t, 0 < T'.varpiS k →
      (∀ s' ∈ Icc 0 (T'.slow k t'),
          overTilt (T'.psi0 (k + 1)) (flatControl s') (T'.childC k (T'.ofSlow k s')) < 1) ∨
        (∃ sv, Evolution.Tower.Crossed T' k sv ∧ T'.ofSlow k sv ≤ t') := by
    intro T' t _ hrun hrec hF t' ht' hϖ
    have hmst : T'.manStart (k + 1) ≤ t := ht'.1.trans ht'.2.le
    have hψ : 0 < T'.psi0 (k + 1) := lt_of_lt_of_le hF.boxOK.psi (hF.psi0 hmst).1
    have hψ' : T'.psi0 (k + 1) < Real.pi / 2 := by
      have h1 := (hF.psi0 hmst).2; have h2 := hF.boxOK.psiHi; have h3 := Real.pi_gt_three; linarith
    exact Evolution.Tower.cross_dichotomy T T' k hk βnext c t hrun hmono hψ hψ' hϖ t'
        ⟨ht'.1, ht'.2.le⟩
      (fun t'' ht'' ↦
        (stepFacts_suppliers_aux_sd_level
          (hrec t'' ⟨ht''.1, (lt_of_le_of_lt ht''.2 ht'.2).le⟩).2.1).ne')
  have hslow_tk : ∀ sv, Evolution.Tower.Crossed T₀ k sv → T₀.slow k (T.t k) ≤ sv + c.D := by
    intro sv hsv
    have hϖ0 : 0 ≤ T₀.varpiS k :=
      stageSystem_extend_aux_varpiS_nonneg T T₀ k c βnext (T.t k) hrun₀ hsteer
    have : T₀.slow k (T.t k) ≤ 0 := by
      have h : T₀.slow k (T.t k) = T₀.varpiS k * (T.t k - T₀.manStart (k + 1)) := by rfl
      rw [h]; exact mul_nonpos_of_nonneg_of_nonpos hϖ0
          (by linarith [stepFacts_suppliers_aux_pr_lt hrun₀])
    linarith [hsv.1, c.pos]
  let good : TowerData κ Pr × ℝ → Prop := fun p ↦ T.t k ≤ p.2 ∧
      IsPartialRun T p.1 k c βnext p.2 ∧ p.1.BaseOK ∧
    (∀ s ∈ Icc (T.t k) p.2, StageRecords Cg Cε T p.1 k s) ∧
    ∃ t₀ ∈ Icc (T.t k) p.2, p.2 - t₀ ≤
      0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) ∧
      (p.1.manStart (k + 1) ≤ t₀ → p.1.varpiS k * (t₀ - p.1.manStart (k + 1)) ≤ 3.7) ∧
      (∀ sv, Evolution.Tower.Crossed p.1 k sv → p.1.slow k t₀ ≤ sv + c.D)
  let landed : TowerData κ Pr × ℝ → Prop := fun p ↦ ∃ sv, Evolution.Tower.Crossed p.1 k sv ∧
      p.1.ofSlow k (sv + c.D) < p.2
  obtain ⟨⟨T₁, t₁⟩, ⟨_, hrun₁, hB₁, _, hclk₁⟩, ⟨sv, hsv, hl⟩⟩ :=
    stageSystem_extend_aux_iterate good landed (fun p ↦ p.2)
      (fun p ↦ ((@ite ℕ (p.1.manStart (k + 1) ≤ p.2) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed p.1 k sv ∧ p.1.ofSlow k sv ≤ p.2)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed p.1 k sv ∧ p.1.ofSlow k (sv + c.D) ≤ p.2)
          (Classical.dec _) 1 0))) η
      (1.09 / T.sigmaFlat (k - 1) +
        3.7 / (T.steerSched (k + 1) * (κ * Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ^ (1 / 6 : ℝ)))
        (T.t k) hηpos
      (fun p _ ↦ stageSystem_extend_aux_evCount_le p.1 k c p.2)
      (fun p hg hnl ↦ by
        obtain ⟨hkt, hrun, hB, hrec, -⟩ := hg
        have hnl' : Evolution.Tower.NotLandedBefore p.1 k c p.2 := fun sv hsv ↦ not_lt.mp fun h ↦
            hnl ⟨sv, hsv, h⟩
        have :=
          (stepFacts_suppliers_aux_apriori_core Cg Cε T p.1 k βnext hk hmono hD.kpos c p.2 hsteer
              hAflat hkt hrun (fun s hs ↦ hrec s ⟨hs.1, hs.2.le⟩) hnl'
          (hdich p.1 p.2 hkt hrun hrec (hΓ p.1 p.2 hkt hrun hB hrec hnl'))).1
        linarith)
      (fun p hg hnl ↦ by
        obtain ⟨hkt, hrun, hB, hrec, -⟩ := hg
        have hnl' : Evolution.Tower.NotLandedBefore p.1 k c p.2 := fun sv hsv ↦ not_lt.mp fun h ↦
            hnl ⟨sv, hsv, h⟩
        have hF := hΓ p.1 p.2 hkt hrun hB hrec hnl'
        obtain ⟨T'', δ', hδ'0, hδ'η, hrun'', hB'', hag, hsw⟩ :=
          hstep p.1 p.2 η hηpos hηδ hkt hrun hB hD.base hF (fun _ ↦ hD.self)
          (Evolution.Tower.run_solvesStagePre T p.1 k βnext c p.2 Γ hrun hB hF)
          (Evolution.Tower.run_solvesStagePost Cg Cε T p.1 k βnext c p.2 Γ hrun hB
            hF (fun _ s hs ↦
            hrec s ⟨hs.1, hs.2.le⟩)
            (fun s hs ↦
              (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c p.1 p.2 hrun s ⟨hs.1, hs.2.le⟩
              (fun u hu ↦ (hrec u ⟨hu.1, hu.2.trans hs.2.le⟩).2.2.1)).1))
        have hcap : p.2 + δ' - p.2 ≤
            0.05 / (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)) := by
          linarith [min_le_right δ (0.05 /
              (T.steerSched (k + 1) * (κ * Real.exp 0.123 * T.Aflat k) ^ (1 / 6 : ℝ)))]
        have hslow0 : T''.manStart (k + 1) ≤ p.2 →
            T''.varpiS k * (p.2 - T''.manStart (k + 1)) ≤ 3.7 := by
          intro hms''
          obtain ⟨hms_eq, -, hϖ_eq, -⟩ :=
            stageSystem_extend_aux_persist_clock T p.1 T'' k c βnext p.2 (p.2 + δ') p.2
                hmono hrun hrun''
            le_rfl (by linarith) hag (Or.inr hms'')
          have h :=
            (stepFacts_suppliers_aux_apriori_core Cg Cε T p.1 k βnext hk hmono hD.kpos c p.2 hsteer
                hAflat hkt hrun (fun s hs ↦ hrec s ⟨hs.1, hs.2.le⟩) hnl'
            (hdich p.1 p.2 hkt hrun hrec hF)).2 (hms_eq ▸ hms'')
          rw [hms_eq, hϖ_eq]; exact h
        have hnl0'' : ∀ sv, Evolution.Tower.Crossed T'' k sv → T''.slow k p.2 ≤ sv + c.D :=
          stageSystem_extend_aux_nl_transfer T p.1 T'' k c βnext p.2 (p.2 + δ') p.2 hmono hrun
            hrun'' le_rfl (by linarith) hag
            (stageSystem_extend_aux_varpiS_nonneg T T'' k c βnext (p.2 + δ') hrun'' hsteer) hnl'
        have hrec'' := stageSystem_extend_aux_regen NStar Cg Cε Nrow Kexp T T'' k βnext hD c hsteer
            hAflat p.2 (p.2 + δ') ⟨hkt, by linarith⟩
          hrun'' hB'' hcap hslow0 hnl0''
        have E := stageSystem_extend_aux_evCount_step T p.1 T'' k c βnext p.2 (p.2 + δ') p.2
            (p.2 + δ') hmono hrun hrun'' le_rfl (by linarith)
          hag (stageSystem_extend_aux_varpiS_nonneg T p.1 k c βnext p.2 hrun hsteer)
          (by linarith)
        refine ⟨⟨T'', p.2 + δ'⟩, ⟨by linarith, hrun'', hB'', hrec'', p.2, ⟨hkt, by linarith⟩,
            by linarith, hslow0, hnl0''⟩, E.1, ?_⟩
        rcases hsw with h | h
        · left; change p.2 + δ' = p.2 + η; rw [h]
        · right; exact ⟨show p.2 < p.2 + δ' by linarith, E.2 (by linarith) h⟩)
      ⟨T₀, T.t k⟩ ⟨le_rfl, hrun₀, hB₀, fun s hs ↦ by
          have hs' : s = T.t k := le_antisymm hs.2 hs.1
          rw [hs']
          exact (theoremH_chain_at NStar Cg Cε Nrow Kexp T k βnext hD c T₀ (T.t k) hrun₀ hB₀ (T.t k)
              ⟨le_rfl, le_rfl⟩
            (fun h ↦ absurd h (not_le.mpr (stepFacts_suppliers_aux_pr_lt hrun₀))) (fun sv hsv ↦ by
              linarith [hslow_tk sv hsv, c.pos])
            (fun u hu ↦ absurd hu.2 (not_lt.mpr hu.1))).1,
        T.t k, ⟨le_rfl, le_rfl⟩,
        by have := div_nonneg (show (0 : ℝ) ≤ 0.05 by norm_num) hmaxpos.le; linarith,
        fun h ↦ absurd h (not_le.mpr (stepFacts_suppliers_aux_pr_lt hrun₀)), hslow_tk⟩ le_rfl
  exact stageSystem_extend_aux_assemble NStar Cg Cε Nrow Kexp T T₁ k βnext hD c hsteer hAflat t₁
      hrun₁ hB₁ hclk₁ sv hsv hl

/-- A stage run crosses at some slow time `sv` with a slope, and ends at slow time `sv + D`. -/
private theorem landing_continuous_aux_cross {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (c : ControlMember flatScheme) (βnext : ℝ) (hrun : T.IsStageRun flatScheme T' k c βnext) :
    ∃ sv σv : ℝ, Evolution.Tower.Crossed T' k sv ∧ Evolution.Tower.CrossSlope T' k sv σv ∧
    T'.slow k (T'.t (k + 1)) = sv + c.D := by
  obtain ⟨ψref, -, -, hexc⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hlt, heq, hder, -, hSD⟩ := hexc
  exact ⟨sv, σv, ⟨hsv, hlt, heq⟩, hder, hSD⟩

/-- The slow clock and its inverse compose to the identity. -/
theorem landing_continuous_aux_clock {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ)
    (hϖ : T'.varpiS k ≠ 0) (t : ℝ) :
    T'.ofSlow k (T'.slow k t) = t := by
  unfold TowerData.ofSlow TowerData.slow TowerData.varpiS
  unfold TowerData.varpiS at hϖ
  rw [mul_div_cancel_left₀ _ hϖ]
  ring

/-- The landing function at a member is its child's `whatD` at the end of the run. -/
private theorem landing_continuous_aux_fn {κ : ℝ} {Pr : Profiles} (k : ℕ)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (c : ControlMember flatScheme) :
    TowerData.landingFn flatScheme k run c.D = (run c).whatD (k + 1) ((run c).t (k + 1)) := by
  unfold TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]

/-- `|min a b - a| ≤ |b - a|` and `|b - min a b| ≤ |b - a|`. -/
theorem landing_continuous_aux_min (a b : ℝ) : |min a b - a| ≤ |b - a| ∧
    |b - min a b| ≤ |b - a| := by
  grind

/-- The landing function of a family of stage runs is continuous on `[0.2, 1.60]`. -/
theorem landing_continuous {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext)
    (hB : ∀ c, (run c).BaseOK) :
    ContinuousOn (TowerData.landingFn flatScheme k run) (Icc flatScheme.u0 flatScheme.Dhi) := by
  have hk := hD.hk
  have hSR : T.StateRed k := hD.state.1
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]
    exact (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.zero_le _)
  obtain ⟨ΓOf, hU, hsupp, -⟩ :=
    stepFacts_suppliers Cg Cε T k hk βnext flatScheme.u0 flatScheme.Dhi le_rfl hD.state.1
    (stageSystem_local_aux_thr NStar Cg Cε Nrow Kexp T k βnext hD)
  set r := (ΓOf 0).r
  have hr : ∀ Te, (ΓOf Te).r = r := fun Te ↦ (hU.1 Te 0).1
  have hpr : ∀ c, IsPartialRun T (run c) k c βnext ((run c).t (k + 1)) := fun c ↦
    isPartialRun_of_isStageRun T (run c) k c βnext (hrun c) ht0 _
      ⟨((hrun c).tD_gt.1.trans (hrun c).tD_gt.2).le, le_rfl⟩
  have hrec : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)),
      StageRecords Cg Cε T (run c) k s := fun c ↦
    (theoremH_bootstrap NStar Cg Cε Nrow Kexp T k βnext hD c (run c) (hrun c) (hB c)).1
  have hrecI : ∀ c, ∀ s ∈ Ico (T.t k) ((run c).t (k + 1)), StageRecords Cg Cε T (run c) k s :=
    fun c s hs ↦
    hrec c s ⟨hs.1, hs.2.le⟩
  have hwf : ∀ c, ∀ s ∈ Ioo (T.t k) ((run c).t (k + 1)), ((run c).bg (k + 1) s).WellFormed :=
    fun c s hs ↦
    (wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) s ⟨hs.1, hs.2.le⟩
      fun s' hs' ↦ (hrec c s' ⟨hs'.1, hs'.2.trans hs.2.le⟩).2.2.1).1
  have hwfA : ∀ c, ((run c).bg (k + 1) ((run c).t (k + 1))).WellFormed ∧
      1 ≤ ((run c).bg (k + 1) ((run c).t (k + 1))).Aflat :=
    fun c ↦ wf_of_records NStar Cg Cε Nrow Kexp T k βnext hD c (run c) _ (hpr c) _
      ⟨(hrun c).tD_gt.1.trans (hrun c).tD_gt.2, le_rfl⟩ fun s' hs' ↦ (hrec c s' hs').2.2.1
  have hSF : ∀ c Te, (run c).t (k + 1) + r ≤ Te →
      Evolution.Tower.StepFacts T (run c) k βnext c ((run c).t (k + 1)) (ΓOf Te) :=
    fun c Te hTe ↦ hsupp c (run c) _ Te c.lo c.le
      ((hrun c).tD_gt.1.trans (hrun c).tD_gt.2) (hpr c) (hB c)
      (hwfA c).1 (hwfA c).2 (hrec c)
        (Evolution.Tower.notLandedBefore_of_isStageRun T (run c) k c βnext (hrun c))
      (by rw [hr Te]; exact hTe)
  have hman : ∀ c, (run c).manStart (k + 1) ≤ (run c).t (k + 1) := fun c ↦ (hrun c).tD_gt.2.le
  have hϖ : ∀ c, 0 < (run c).varpiS k := fun c ↦ by
    have hΓ := hSF c _ le_rfl
    exact hΓ.boxOK.varpi.trans_le (hΓ.varpi (hman c)).1
  have hland : ∀ c, ∃ sv σv : ℝ, Evolution.Tower.Crossed (run c) k sv ∧
      Evolution.Tower.CrossSlope (run c) k sv σv ∧
      (run c).t (k + 1) = (run c).ofSlow k (sv + c.D) ∧ (run c).manStart (k + 1) ≤
        (run c).ofSlow k sv ∧
      (run c).ofSlow k sv ≤ (run c).t (k + 1) := by
    intro c
    obtain ⟨sv, σv, hx, hsl, hSD⟩ := landing_continuous_aux_cross T (run c) k c βnext (hrun c)
    have ht : (run c).t (k + 1) = (run c).ofSlow k (sv + c.D) := by
      rw [← hSD, landing_continuous_aux_clock _ _ (hϖ c).ne']
    refine ⟨sv, σv, hx, hsl, ht, ?_, ?_⟩
    · unfold TowerData.ofSlow; have := div_nonneg hx.1.le (hϖ c).le; linarith
    · rw [ht]; unfold TowerData.ofSlow
      have := div_le_div_of_nonneg_right (show sv ≤ sv + c.D by linarith [c.pos])
          (hϖ c).le; linarith
  rw [Metric.continuousOn_iff]
  intro D₀ hD₀ ε hε
  set c₀ : ControlMember flatScheme := ⟨D₀, hD₀.1, hD₀.2⟩
  obtain ⟨sv, σv, hx₀, hsl₀, ht₀, hms₀, hsvt₀⟩ := hland c₀
  have stepA : ∀ c : ControlMember flatScheme, ∃ σ : ℝ,
      Evolution.Tower.Crossed (run c) k sv ∧ Evolution.Tower.CrossSlope (run c) k sv σ ∧
      Evolution.Tower.CrossSlope (run c₀) k sv σ ∧
      (run c).varpiS k = (run c₀).varpiS k ∧ (run c).psi0 (k + 1) = (run c₀).psi0 (k + 1) ∧
      (run c).manStart (k + 1) = (run c₀).manStart (k + 1) ∧
      RunsAgreeUpTo (run c₀) (run c) k ((run c₀).ofSlow k sv) ∧
      (run c).t (k + 1) = (run c₀).ofSlow k (sv + c.D) := by
    intro c
    obtain ⟨sv', σv', hx', hsl', ht', hms', hsvt'⟩ := hland c
    set Te := max ((run c₀).t (k + 1)) ((run c).t (k + 1)) + r with hTe
    have hΓ₀ :=
      hSF c₀ Te (by rw [hTe]; linarith [le_max_left ((run c₀).t (k + 1)) ((run c).t (k + 1))])
    have hΓ' :=
      hSF c Te (by rw [hTe]; linarith [le_max_right ((run c₀).t (k + 1)) ((run c).t (k + 1))])
    obtain ⟨X1, X2⟩ := Evolution.Tower.members_agree_preCrossing T (run c₀) (run c) k βnext
        c₀ c _ _ (ΓOf Te)
      (hpr c₀) (hB c₀) hΓ₀ (hpr c) (hB c) hΓ'
    obtain ⟨_, Y2⟩ := Evolution.Tower.members_agree_preCrossing T (run c) (run c₀) k βnext c
        c₀ _ _ (ΓOf Te)
      (hpr c) (hB c) hΓ' (hpr c₀) (hB c₀) hΓ₀
    have key : Evolution.Tower.Crossed (run c) k sv ∧
        ∃ σ, Evolution.Tower.CrossSlope (run c) k sv σ ∧
        Evolution.Tower.CrossSlope (run c₀) k sv σ ∧
        (run c).varpiS k = (run c₀).varpiS k ∧ (run c).psi0 (k + 1) = (run c₀).psi0 (k + 1) ∧
        (run c).manStart (k + 1) = (run c₀).manStart (k + 1) := by
      rcases le_total ((run c₀).ofSlow k sv) ((run c).ofSlow k sv') with hle | hle
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := X2 sv σv
            (le_min (hms₀.trans hsvt₀) (hms₀.trans (hle.trans hsvt')))
          hx₀ hsl₀ (le_min hsvt₀ (hle.trans hsvt'))
        exact ⟨hxc, σv, hslc, hsl₀, hϖe, hψe, hme⟩
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := Y2 sv' σv'
            (le_min (hms'.trans hsvt') (hms'.trans (hle.trans hsvt₀)))
          hx' hsl' (le_min hsvt' (hle.trans hsvt₀))
        have hss : sv' = sv := Evolution.Tower.crossed_unique (run c₀) k hxc hx₀
        subst hss
        exact ⟨hx', σv', hsl', hslc, hϖe.symm, hψe.symm, hme.symm⟩
    obtain ⟨hxc, σ, hslc, hsl0, hϖe, hψe, hme⟩ := key
    have hag : RunsAgreeUpTo (run c₀) (run c) k ((run c₀).ofSlow k sv) :=
      X1 _ (le_min hsvt₀ (by
          have hss : sv' = sv := Evolution.Tower.crossed_unique (run c) k hx' hxc
          have hofs : (run c).ofSlow k sv = (run c₀).ofSlow k sv := by
            unfold TowerData.ofSlow; rw [hϖe, hme]
          rw [← hofs, ← hss]; exact hsvt'))
        (fun sv'' hx'' ↦ by rw [Evolution.Tower.crossed_unique (run c₀) k hx'' hx₀])
    refine ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag, ?_⟩
    have hss : sv' = sv := Evolution.Tower.crossed_unique (run c) k hx' hxc
    rw [ht', hss]
    unfold TowerData.ofSlow; rw [hϖe, hme]
  set ϖ₀ := (run c₀).varpiS k
  have hϖ₀pos : 0 < ϖ₀ := hϖ c₀
  set TeS := (run c₀).t (k + 1) + (flatScheme.Dhi - flatScheme.u0) / ϖ₀ + r with hTeS
  have hTeS : ∀ c : ControlMember flatScheme, (run c).t (k + 1) + r ≤ TeS := by
    intro c
    obtain ⟨-, -, -, -, -, -, -, -, htc⟩ := stepA c
    have h1 : (run c).t (k + 1) - (run c₀).t (k + 1) = (c.D - c₀.D) / ϖ₀ := by
      rw [htc, ht₀]; exact Evolution.Tower.ofSlow_sub (run c₀) k sv c.D c₀.D
    have h2 : (c.D - c₀.D) / ϖ₀ ≤ (flatScheme.Dhi - flatScheme.u0) / ϖ₀ :=
      div_le_div_of_nonneg_right (by linarith [c.le, c₀.lo]) hϖ₀pos.le
    rw [hTeS]; linarith
  set Γ := ΓOf TeS
  obtain ⟨K, M, hK, hM, hTMC⟩ := Evolution.Tower.members_close_overTilt Cg Cε T k βnext Γ
  have hden : 0 < K + 2 * M / ϖ₀ + 1 := by positivity
  refine ⟨ε / (K + 2 * M / ϖ₀ + 1), div_pos hε hden, fun D' hD' hdist ↦ ?_⟩
  set c' : ControlMember flatScheme := ⟨D', hD'.1, hD'.2⟩ with hc'
  obtain ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag, htc⟩ := stepA c'
  have hΓ₀ := hSF c₀ TeS (hTeS c₀)
  have hΓ' := hSF c' TeS (hTeS c')
  have hofs : ∀ s, (run c').ofSlow k s = (run c₀).ofSlow k s := by
    intro s; unfold TowerData.ofSlow; rw [hϖe, hme]
  have hmono : ∀ a b, a ≤ b → (run c₀).ofSlow k a ≤ (run c₀).ofSlow k b := by
    intro a b hab; unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right hab hϖ₀pos.le; linarith
  have hag' : RunsAgreeUpTo (run c') (run c₀) k ((run c').ofSlow k sv) := by
    set Te := max ((run c').t (k + 1)) ((run c₀).t (k + 1)) + r with hTe
    have hΓa :=
      hSF c' Te (by rw [hTe]; linarith [le_max_left ((run c').t (k + 1)) ((run c₀).t (k + 1))])
    have hΓb :=
      hSF c₀ Te (by rw [hTe]; linarith [le_max_right ((run c').t (k + 1)) ((run c₀).t (k + 1))])
    refine (Evolution.Tower.members_agree_preCrossing T (run c') (run c₀) k βnext c'
        c₀ _ _ (ΓOf Te)
      (hpr c') (hB c') hΓa (hpr c₀) (hB c₀) hΓb).1 _ (le_min ?_ ?_)
      (fun sv'' hx'' ↦ by rw [Evolution.Tower.crossed_unique (run c') k hx'' hxc])
    · rw [hofs, htc]; exact hmono _ _ (by linarith [c'.pos])
    · rw [hofs, ht₀]; exact hmono _ _ (by linarith [c₀.pos])
  have hl₀ : (run c₀).ofSlow k (sv + c₀.D) ≤ (run c₀).t (k + 1) := le_of_eq ht₀.symm
  have hl' : (run c').ofSlow k (sv + c'.D) ≤ (run c').t (k + 1) := by
    rw [hofs]; exact le_of_eq htc.symm
  obtain ⟨C1, L1⟩ := hTMC (run c₀) (run c') c₀ c' _ _ sv σ (hpr c₀) (hB c₀) hΓ₀ (fun _ ↦ hrecI c₀)
      (hwf c₀) (hpr c') (hB c')
    hΓ' (fun _ ↦ hrecI c') (hwf c') hx₀ hsl0 hxc hslc hl₀ hl' hag hϖe hψe hme hϖ₀pos
  obtain ⟨-, L2⟩ := hTMC (run c') (run c₀) c' c₀ _ _ sv σ (hpr c') (hB c') hΓ' (fun _ ↦ hrecI c')
      (hwf c') (hpr c₀) (hB c₀)
    hΓ₀ (fun _ ↦ hrecI c₀) (hwf c₀) hxc hslc hx₀ hsl0 hl' hl₀ hag' hϖe.symm hψe.symm
      hme.symm (hϖ c')
  set F := Evolution.Tower.frameOf T k βnext Γ.box.Tera with hFdef
  set Z₀ := Evolution.Tower.historyOf T (run c₀) k βnext Γ.box.Tera with hZ₀
  set Z' := Evolution.Tower.historyOf T (run c') k βnext Γ.box.Tera with hZ'
  have htin : ∀ c, (run c).tIn (k + 1) = T.tIn (k + 1) := fun c ↦ by
    change (run c).t (k + 1 - 1) = T.t (k + 1 - 1)
    rw [Nat.add_sub_cancel]; exact ((hrun c).agrees.times k le_rfl).1
  have htk : ∀ c, T.tIn (k + 1) ≤ (run c).t (k + 1) := fun c ↦ by
    change T.t (k + 1 - 1) ≤ _; rw [Nat.add_sub_cancel];
        exact ((hrun c).tD_gt.1.trans (hrun c).tD_gt.2).le
  have hW₀ := Evolution.Tower.whatD_eq_coord T (run c₀) k βnext Γ.box.Tera ((run c₀).t (k + 1))
      (htk c₀) (htin c₀)
  have hW' := Evolution.Tower.whatD_eq_coord T (run c') k βnext Γ.box.Tera ((run c').t (k + 1))
      (htk c') (htin c')
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = (run c₀).t (k + 1) := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (run c').t (k + 1) := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm, tm = (run c₀).ofSlow k (sv + min c₀.D c'.D) := ⟨_, rfl⟩
  have hΔ1 : |tm - t1| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht1, ht₀, Evolution.Tower.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (landing_continuous_aux_min c₀.D c'.D).1 hϖ₀pos.le
  have hΔ2 : |t2 - tm| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht2, htc, Evolution.Tower.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (landing_continuous_aux_min c₀.D c'.D).2 hϖ₀pos.le
  have hmin0 : 0 ≤ min c₀.D c'.D := (lt_min c₀.pos c'.pos).le
  have htm_mem : tm ∈ Icc ((run c₀).ofSlow k sv) ((run c₀).ofSlow k (sv + min c₀.D c'.D)) := by
    rw [htm]; exact ⟨hmono _ _ (by linarith), le_rfl⟩
  have htm1 : tm ∈ Icc ((run c₀).ofSlow k sv) ((run c₀).ofSlow k (sv + c₀.D)) := by
    rw [htm]; exact ⟨hmono _ _ (by linarith), hmono _ _ (by linarith [min_le_left c₀.D c'.D])⟩
  have ht1mem : t1 ∈ Icc ((run c₀).ofSlow k sv) ((run c₀).ofSlow k (sv + c₀.D)) := by
    rw [ht1, ht₀]; exact ⟨hmono _ _ (by linarith [c₀.pos]), le_rfl⟩
  have htm2 : tm ∈ Icc ((run c').ofSlow k sv) ((run c').ofSlow k (sv + c'.D)) := by
    rw [hofs, hofs, htm]; exact ⟨hmono _ _ (by linarith),
        hmono _ _ (by linarith [min_le_right c₀.D c'.D])⟩
  have ht2mem : t2 ∈ Icc ((run c').ofSlow k sv) ((run c').ofSlow k (sv + c'.D)) := by
    rw [hofs, hofs, ht2, htc]; exact ⟨hmono _ _ (by linarith [c'.pos]), le_rfl⟩
  have e1 : ‖Z' t2 - Z' tm‖ ≤ M * |t2 - tm| := L2 t2 ht2mem tm htm2
  have e2 : ‖Z₀ tm - Z' tm‖ ≤ K * |c₀.D - c'.D| := C1 tm htm_mem
  have e3 : ‖Z₀ tm - Z₀ t1‖ ≤ M * |tm - t1| := L1 tm htm1 t1 ht1mem
  have hcd : |c₀.D - c'.D| = |D' - D₀| := abs_sub_comm D₀ D'
  rw [Real.dist_eq] at hdist ⊢
  rw [landing_continuous_aux_fn k run c', landing_continuous_aux_fn k run c₀,
      hW', hW₀, ← ht1, ← ht2]
  calc |(Evolution.Tower.YROf F Z' (Fin.last k) t2) (e 0) 1 -
        (Evolution.Tower.YROf F Z₀ (Fin.last k) t1) (e 0) 1|
      ≤ ‖Z' t2 - Z₀ t1‖ := Evolution.Tower.coord_sub_le F (Z' t2) (Z₀ t1) (Fin.last k)
    _ = ‖(Z' t2 - Z' tm) - (Z₀ tm - Z' tm) + (Z₀ tm - Z₀ t1)‖ := by congr 1; abel
    _ ≤ ‖Z' t2 - Z' tm‖ + ‖Z₀ tm - Z' tm‖ + ‖Z₀ tm - Z₀ t1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M * (|D' - D₀| / ϖ₀) + K * |D' - D₀| + M * (|D' - D₀| / ϖ₀) := by
        rw [← hcd] at hΔ1 hΔ2 ⊢
        exact add_le_add (add_le_add (e1.trans (mul_le_mul_of_nonneg_left hΔ2 hM)) e2)
          (e3.trans (mul_le_mul_of_nonneg_left hΔ1 hM))
    _ = (K + 2 * M / ϖ₀) * |D' - D₀| := by ring
    _ < ε := by
        have h1 : (K + 2 * M / ϖ₀) * |D' - D₀| ≤ (K + 2 * M / ϖ₀ + 1) * |D' - D₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        refine h1.trans_lt ?_
        rwa [lt_div_iff₀ hden, mul_comm] at hdist

/-- Lemma H0, the family of stage runs: one stage run for every hump length, with its base
conditions, extending past its end with its records, and a continuous landing function on
`[0.2, 1.60]`. -/
theorem lemmaH0 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) :
    ∃ run : ControlMember flatScheme → TowerData κ Pr,
      (∀ c, T.IsStageRun flatScheme (run c) k c βnext) ∧ (∀ c, (run c).BaseOK) ∧
      (∀ c, ∀ T'' : TowerData κ Pr, T.IsStageRun flatScheme T'' k c βnext → T''.BaseOK →
        ∀ t' ∈ Icc (T.t k) (min ((run c).t (k + 1)) (T''.t (k + 1))), T''.ψ t' = (run c).ψ t') ∧
      (∀ c, ∃ ε > 0, IsPartialRun T (run c) k c βnext ((run c).t (k + 1) + ε) ∧
        ContDiffOn ℝ ∞ (run c).ψ (Icc (T.t k) ((run c).t (k + 1) + ε)) ∧
        ∀ s ∈ Icc (T.t k) ((run c).t (k + 1) + ε), StageRecords Cg Cε T (run c) k s) ∧
      ContinuousOn (TowerData.landingFn flatScheme k run) (Icc flatScheme.u0 flatScheme.Dhi) := by
  classical
  have hSR : T.StateRed k := hD.state.1
  have ht0 : 0 ≤ T.t k := by
    rw [← hSR.t_zero]
    exact (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.zero_le _)
  have hex := fun c ↦ stageSystem_extend NStar Cg Cε Nrow Kexp T k βnext hD c
  refine ⟨fun c ↦ Classical.choose (hex c), fun c ↦ (Classical.choose_spec (hex c)).1,
    fun c ↦ (Classical.choose_spec (hex c)).2.1, ?_, fun c ↦
      (Classical.choose_spec (hex c)).2.2, ?_⟩
  · intro c T'' hrun'' hB'' t' ht'
    set T₁ := Classical.choose (hex c)
    have hrun₁ : T.IsStageRun flatScheme T₁ k c βnext := (Classical.choose_spec (hex c)).1
    have hB₁ : T₁.BaseOK := (Classical.choose_spec (hex c)).2.1
    have hpr₁ : IsPartialRun T T₁ k c βnext (T₁.t (k + 1)) :=
      isPartialRun_of_isStageRun T T₁ k c βnext hrun₁ ht0 _
        ⟨(hrun₁.tD_gt.1.trans hrun₁.tD_gt.2).le, le_rfl⟩
    have hpr₂ : IsPartialRun T T'' k c βnext (T''.t (k + 1)) :=
      isPartialRun_of_isStageRun T T'' k c βnext hrun'' ht0 _
        ⟨(hrun''.tD_gt.1.trans hrun''.tD_gt.2).le, le_rfl⟩
    have hrec₁ := (theoremH_bootstrap NStar Cg Cε Nrow Kexp T k βnext hD c T₁ hrun₁ hB₁).1
    have hrec₂ := (theoremH_bootstrap NStar Cg Cε Nrow Kexp T k βnext hD c T'' hrun'' hB'').1
    have hag := stageRun_unique NStar Cg Cε Nrow Kexp T T₁ T'' k βnext hD c _ _ hpr₁ hB₁ hrec₁
        hpr₂ hB'' hrec₂
      (Evolution.Tower.notLandedBefore_of_isStageRun T T₁ k c βnext hrun₁)
      (Evolution.Tower.notLandedBefore_of_isStageRun T T'' k c βnext hrun'')
    exact (hag.1 t' ht'.2).symm
  · exact landing_continuous NStar Cg Cε Nrow Kexp T k βnext hD _ (fun c ↦
        (Classical.choose_spec (hex c)).1)
      (fun c ↦ (Classical.choose_spec (hex c)).2.1)

end Tower
end BoussinesqBlowup
