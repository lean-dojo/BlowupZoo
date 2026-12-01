/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Original.StageStep.NextStage.StageHyps
import CAS.CEGA
public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates

/-!
# The inputs of Theorem R and the lever budget

The records of a run on a stretch of the stage give the inputs `RInputs` of Theorem R
(`rinputs_of_records`), and the stage conditions hold at the parking time (`stageCond_at_park`). The
module also proves the budget of the lever at the crossing (`lever_cross_budget`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Numerical bounds on exponentials used at the parking time. -/
theorem stageCond_at_park_aux_exp : Real.exp (0.008 * (1 + 1e-5) + 1e-6) ≤ Real.exp 0.123 ∧
    (0.9919 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5)) - 1e-6) ∧
    Real.exp 4e-7 * Real.exp 0.042 ≤ 1.044 := by
  cega

/-- The increment bounds `incrC`, `incrDelta` and `incrA` are nonnegative. -/
private theorem stageCond_at_park_aux_nonneg {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (Cg : ℝ → ℝ)
    (hS : T.State Cg k) :
    ∀ k', 1 ≤ k' → k' ≤ k →
      (∀ m, m + 1 ≤ k → 0 ≤ T.incrC m k' ∧ 0 ≤ T.incrDelta m k') ∧
      (∀ m, m ≤ k → 0 ≤ T.incrA m k') := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  exact TowerEstimates.TowerData.incr_nonneg_of_stateCore T k hS.1.toStateCore
      (fun k' h1 h2 ↦
        ((TowerEstimates.TowerData.schedule_sizes T k Cg hS).2.2.2.2.2.2.2.2.2.2 k' h1 h2).1)

/-- Consecutive scheduled steering angles drop at least by the cube root of the stage ratio. -/
theorem psi0Sched_succ_mul_rho_le {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hS : T.StateCore k)
    :
    ∀ n, 1 ≤ n → n + 1 ≤ k → T.psi0Sched (n + 1) * T.rho n ^ (1 / 3 : ℝ) ≤ T.psi0Sched n := by
  have hκ : 0 < κ := hS.kappa_pos
  intro n hn hnk
  obtain ⟨fA, ρ, hG, hfA, hρ, hθ⟩ := TowerEstimates.TowerData.schedule_prefix T k hS
  obtain ⟨_, -⟩ := Schedule.Lm_le_pos_aux fA ρ hG
  obtain ⟨-, hmono, -⟩ := Schedule.steer_small fA ρ hG
  have hθle : Schedule.steerR fA ρ (n + 1) ≤ Schedule.steerR fA ρ n := by
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · obtain rfl : n = 1 := by omega
      unfold Schedule.steerR; simp
    · have := hmono (n - 1) (by omega)
      rwa [show n - 1 + 2 = n + 1 by omega, Nat.sub_add_cancel hn] at this
  have hx : 0 < fA (n - 1) := hG.frakA_pos _
  have hρpos : 0 < ρ n := lt_of_lt_of_le (by norm_num) (hG.rho_floor n hn)
  unfold TowerData.psi0Sched
  rw [Nat.add_sub_cancel, ← hθ (n + 1) (by omega), ← hθ n (by omega), ← hfA n (by omega),
      ← hfA (n - 1) (by omega),
    ← hρ n hn (by omega), hG.mult n hn, Real.mul_rpow hx.le hρpos.le]
  have hcancel : ρ n ^ (-(1 / 3 : ℝ)) * ρ n ^ (1 / 3 : ℝ) = 1 := by cas
  have hx0 : 0 ≤ fA (n - 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hx.le _
  calc Schedule.steerR fA ρ (n + 1) * (fA (n - 1) ^ (-(1 / 3 : ℝ)) * ρ n ^ (-(1 / 3 : ℝ))) *
        ρ n ^ (1 / 3 : ℝ)
      = Schedule.steerR fA ρ (n + 1) * fA (n - 1) ^ (-(1 / 3 : ℝ)) *
        (ρ n ^ (-(1 / 3 : ℝ)) * ρ n ^ (1 / 3 : ℝ)) := by ring
    _ = Schedule.steerR fA ρ (n + 1) * fA (n - 1) ^ (-(1 / 3 : ℝ)) := by rw [hcancel, mul_one]
    _ ≤ Schedule.steerR fA ρ n * fA (n - 1) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hθle hx0

/-- The scheduled tilts satisfy `psi0Sched (n + 1) rho n^(1/3) ≤ psi0Sched n`. -/
private theorem stageCond_at_park_aux_ratio {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hS : T.StateRed k) :
    ∀ n, 1 ≤ n → n + 1 ≤ k → T.psi0Sched (n + 1) * T.rho n ^ (1 / 3 : ℝ) ≤ T.psi0Sched n := by
  have hκ : 0 < κ := hS.toStateCore.kappa_pos
  exact psi0Sched_succ_mul_rho_le T k hS.toStateCore

/-- At `t k` every landed layer is in its windows and its angle to its child lies in
`[0.1735, 0.3111] psi0`. -/
theorem stageCond_at_park_aux_core {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (Cg : ℝ → ℝ)
    (hS : T.State Cg k) :
    ∀ m, m + 1 ≤ k → T.WindowsBcore m (T.tIn m) (T.t k) ∧
      ∀ u ∈ Icc (T.t (m + 1)) (T.t k), 0.1735 * T.psi0 (m + 1) ≤ T.delta m u ∧
      T.delta m u ≤ 0.3111 * T.psi0 (m + 1) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  intro m hm
  have hR := hS.1
  have hsz := TowerEstimates.TowerData.schedule_sizes T k Cg hS
  have hk : 1 ≤ k := by omega
  obtain ⟨hnnC, hnnA⟩ := stageCond_at_park_aux_nonneg T k Cg hS k hk le_rfl
  obtain ⟨e123, -, -⟩ := stageCond_at_park_aux_exp
  have hψ : 0 < T.psi0 (m + 1) ∧ T.psi0 (m + 1) ≤ 0.0069 := by
    have := hsz.1 (m + 1) (by omega) hm; exact ⟨this.1, this.2.1⟩
  have hC : (1 + TowerData.ηrel) * ∑ k' ∈ Finset.Ico (m + 1) k, T.incrC m k' ≤
      0.003 * (1 + 1e-5) := by
    have h := hsz.2.2.2.2.1 m hm
    rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ k)] at h
    have := (hnnC m hm).1
    simp only [TowerData.ηrel] at h ⊢; nlinarith
  have hAt : (1 + TowerData.ηrel) * ∑ k' ∈ Finset.Ico m k, T.incrA m k' ≤ 0.008 * (1 + 1e-5) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0
      have : ∀ k', T.incrA 0 k' = 0 := fun k' ↦ by unfold TowerData.incrA; simp
      simp only [this, Finset.sum_const_zero, mul_zero]; norm_num
    · have h := hsz.2.2.2.2.2.1 m hm1 (by omega)
      rw [Finset.sum_Ico_succ_top (by omega : m ≤ k)] at h
      have := hnnA m (by omega)
      simp only [TowerData.ηrel] at h ⊢; nlinarith
  have hband : ∀ u ∈ Icc (T.t (m + 1)) (T.t k), 0.1735 * T.psi0 (m + 1) ≤ T.delta m u ∧
      T.delta m u ≤ 0.3111 * T.psi0 (m + 1) := by
    intro u hu
    have hland := hR.S3_land m (by omega)
    have hlow := hR.S3_lower m (by omega) u hu
    have hmono := hR.S3_mono m (by omega) u hu (T.t (m + 1)) ⟨le_rfl, hu.1⟩
    constructor
    · have hexp : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5))) := by cega
      have h1 : (0.175 * 0.99199 - 0.9725e-4) * T.psi0 (m + 1) ≤
          (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T.psi0 (m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hψ.1.le
      norm_num at h1
      linarith
    · nlinarith [hland.2]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hband⟩
  · intro u hu htu
    have hland := hR.S2_land m (by omega)
    obtain ⟨h0, h1⟩ := hR.S2_incr m (by omega) u ⟨htu, hu.2⟩
    constructor
    · linarith [hland.1]
    · linarith [hland.2]
  · intro u hu htu
    obtain ⟨a, b⟩ := hband u ⟨htu, hu.2⟩
    constructor <;> nlinarith [hψ.1]
  · intro u hu v hv
    exact hR.S3_mono m (by omega) u ⟨hv.1.trans hv.2, hu.2⟩ v ⟨hv.1, hv.2⟩
  · intro u hu htu
    obtain ⟨hlo, hhi⟩ := hR.S4_grad m (by omega) u ⟨htu, hu.2⟩
    refine ⟨hlo, hhi.trans ?_⟩
    refine (Real.exp_le_exp.2 ?_).trans e123
    simp only [TowerData.ηabs]; linarith
  · intro u hu htu
    exact ((hS.2.abandoned m hm).tilt u ⟨htu, hu.2⟩).2
  · intro hm1 u hu v hv _
    have h := (hS.2.L m hm1 (by omega)).deform v hv u hu
    exact h

/-- The stage conditions hold at the parking time `t k` for every partial run. -/
theorem stageCond_at_park {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) :
    StageCond T T' k (T.t k) := by
  obtain ⟨hagree, -, -, -, -, -, -⟩ :=
    TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext t₁ hrun
  have hκ := hD.kpos
  have hk := hD.hk
  have hS' : T'.State Cg k := state_transport Cg T T' k hagree hD.state
  have hR := hS'.1
  have hsz := TowerEstimates.TowerData.schedule_sizes T' k Cg hS'
  have ht : ∀ j, j ≤ k → T.t j = T'.t j := fun j hj ↦ ((hagree.times j hj).1).symm
  have hcore := stageCond_at_park_aux_core T' k Cg hS'
  have hratio := stageCond_at_park_aux_ratio T' k hR
  obtain ⟨-, -, e1044⟩ := stageCond_at_park_aux_exp
  have htmono : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  unfold StageCond
  rw [ht k le_rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hcoreM, hbandM⟩ := hcore m (by omega)
    obtain ⟨-, hbandM1⟩ := hcore (m + 1) (by omega)
    refine ⟨hcoreM, fun u hu htu ↦ ?_⟩
    have ht12 : T'.t (m + 1) ≤ T'.t (m + 2) := htmono (m + 1) (m + 2) (by omega) hm
    obtain ⟨hδlo, -⟩ := hbandM u ⟨ht12.trans htu, hu.2⟩
    obtain ⟨hδ1lo, hδ1hi⟩ := hbandM1 u ⟨htu, hu.2⟩
    have hψ1 := hsz.1 (m + 1) (by omega) (by omega)
    have hψ2 := hsz.1 (m + 2) (by omega) hm
    have hρ13 : 0 ≤ T'.rho (m + 1) ^ (1 / 3 : ℝ) := Real.rpow_nonneg
      (div_pos (hR.Aflat_pos (m + 1) (by omega)) (hR.Aflat_pos _ (by omega))).le _
    have hkey : T'.rho (m + 1) ^ (1 / 3 : ℝ) * T'.psi0 (m + 2) ≤ 1.044 * T'.psi0 (m + 1) := by
      have h1 : T'.rho (m + 1) ^ (1 / 3 : ℝ) * T'.psi0 (m + 2) ≤
          T'.rho (m + 1) ^ (1 / 3 : ℝ) * (Real.exp 4e-7 * T'.psi0Sched (m + 2)) :=
        mul_le_mul_of_nonneg_left hψ2.2.2.2 hρ13
      have h2 : T'.psi0Sched (m + 2) * T'.rho (m + 1) ^ (1 / 3 : ℝ) ≤ T'.psi0Sched (m + 1) :=
        hratio (m + 1) (by omega) hm
      have h3 : T'.psi0Sched (m + 1) ≤ Real.exp 0.042 * T'.psi0 (m + 1) := by
        have h := hψ1.2.2.1
        have hmul : Real.exp (-(0.042 : ℝ)) * Real.exp 0.042 = 1 := by rw [← Real.exp_add]; norm_num
        have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (0.042 : ℝ)).le
        calc T'.psi0Sched (m + 1) = (Real.exp (-(0.042 : ℝ)) * Real.exp 0.042) *
              T'.psi0Sched (m + 1) := by rw [hmul, one_mul]
          _ = Real.exp 0.042 * (Real.exp (-0.042) * T'.psi0Sched (m + 1)) := by ring
          _ ≤ Real.exp 0.042 * T'.psi0 (m + 1) := h'
      have h4 : Real.exp 4e-7 * (T'.psi0Sched (m + 2) * T'.rho (m + 1) ^ (1 / 3 : ℝ)) ≤
          Real.exp 4e-7 * (Real.exp 0.042 * T'.psi0 (m + 1)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
      have h5 : Real.exp 4e-7 * (Real.exp 0.042 * T'.psi0 (m + 1)) ≤ 1.044 * T'.psi0 (m + 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e1044 hψ1.1.le
      calc T'.rho (m + 1) ^ (1 / 3 : ℝ) * T'.psi0 (m + 2)
          ≤ T'.rho (m + 1) ^ (1 / 3 : ℝ) * (Real.exp 4e-7 * T'.psi0Sched (m + 2)) := h1
        _ = Real.exp 4e-7 * (T'.psi0Sched (m + 2) * T'.rho (m + 1) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ 1.044 * T'.psi0 (m + 1) := h4.trans h5
    have hδ1pos : 0 < T'.delta (m + 1) u := by nlinarith [hψ2.1]
    rw [le_div_iff₀ hδ1pos]
    nlinarith [hψ1.1, hψ2.1]
  · intro m hm
    exact (hcore m (by omega)).1
  · intro m hm1 hmk
    refine ⟨hS'.2.L m hm1 hmk, fun hm ↦ ?_⟩
    rw [ht (m + 1) hm]
    exact hS'.2.abandoned m hm
  · intro u hu
    have hu' : u = T'.t k := le_antisymm hu.2 hu.1
    rw [hu', hR.S1_sign.2]
    have : 0 ≤ T.sigmaFlat k := by unfold TowerData.sigmaFlat; positivity
    linarith
  · intro u hu
    have hu' : u = T'.t k := le_antisymm hu.2 hu.1
    rw [hu', show T'.Agrad k (T'.t k) = T'.Aflat k from rfl, div_self (hR.Aflat_pos k le_rfl).ne']
    exact ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by norm_num)⟩
  · intro u hu
    have hu' : u = T'.t k := le_antisymm hu.2 hu.1
    have h0 : (0 : ℝ) ≤ T'.t k := by rw [← hR.t_zero]; exact htmono 0 k (by omega) le_rfl
    have h := hR.S9_sup u ⟨by rw [hu']; exact h0, hu.2⟩
    refine h.trans ?_
    have hlast : 0 ≤ 2 * T'.psi0Sched (k + 1) := by
      have := (hsz.2.1 (k + 1) (by omega) le_rfl).1; linarith
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hsame : ∑ j ∈ Finset.Icc 1 k, 2 * (T'.steerSched j * T'.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
        ∑ j ∈ Finset.Icc 1 k, 2 * T'.psi0Sched j := rfl
    rw [hsame]
    linarith

/-- For a built layer, `rho n ≤ 5.7 N n^β / psi0 n`, `10 / psi0 n ≤ log N n ^ Cg β`, `N n ≥ e`, and
`psi0 n > 0`. -/
private theorem rinputs_linH2_aux_rho {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (k : ℕ)
    (hS : T.State Cg k) (n : ℕ) (hn : 1 ≤ n) (hnk : n ≤ k) :
    T.rho n ≤ 5.7 * T.N n ^ (T.P n).β / T.psi0 n ∧ 10 / T.psi0 n ≤ Real.log (T.N n) ^ Cg (T.P n).β ∧
      Real.exp 1 ≤ T.N n ∧ 0 < T.psi0 n := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hSR := hS.1
  obtain ⟨R, _, -, K, _, hG, -⟩ := hS.2.kin n hn hnk
  obtain ⟨tv, -, -, -, -, -, -, hexp⟩ := hS.2.birth n hn hnk
  set p := T.P n with hp
  have hNeq : T.N n = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hψeq : T.psi0 n = p.psi0 := rfl
  have hψpos : 0 < p.psi0 := hG.psi0_pos
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hγ : 10 / p.psi0 ≤ Real.log p.N ^ Cg p.β := by
    have := hG.gammaStar; unfold LayerParams.gammaStar LayerParams.gauge at this; exact this
  have hramp1 : T.ramp n (T.t n) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hN : 0 < T.N (n - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T _
    have h1 := hSR.ramp_end n hn hnk
    have h2 : (T.N (n - 1))⁻¹ ≤ T.t n - T.tIn n := by linarith
    have := mul_le_mul_of_nonneg_left h2 hN.le
    rwa [mul_inv_cancel₀ hN.ne'] at this
  have hden : 0 < (p.m0 : ℝ) + p.β := by have := p.β_pos; positivity
  have hNpow : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold LayerParams.N; rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  have hseedG : p.thetaSeed * T.growth n (T.t n) = p.N ^ (p.β - 1) := by
    rw [← hexp, ← hNpow]; unfold LayerParams.thetaSeed
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hAflat : T.Aflat n = p.N ^ p.β * ‖T.xiN n (T.t n)‖ := by
    change T.Agrad n (T.t n) = _
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.sgnAmp
    rw [ite_eq_right (by omega), hramp1, one_mul, norm_smul, Real.norm_eq_abs,
        hNeq, abs_of_pos hNpos]
    have habs : |(-1 : ℝ) * (p.thetaSeed * T.growth n (T.t n))| = p.N ^ (p.β - 1) := by
      rw [hseedG, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
    rw [← hp, habs, ← mul_assoc, ← Real.rpow_add_one hNpos.ne', sub_add_cancel]
  have hW := (hSR.W3_stretch n hn hnk).2
  have hAprev : 1 ≤ T.Aflat (n - 1) := by
    obtain ⟨hmono, -, -⟩ := TowerEstimates.TowerData.aflat_chain T k hSR.toStateCore
    have h0 := hmono 0 (n - 1) (by omega) (by omega)
    have hA0 : T.Aflat 0 = T.base.A0 := TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T
    have h10 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (n - 1 - 0) := one_le_pow₀ (by norm_num)
    have := T.base.A0_ge
    nlinarith [hSR.Aflat_pos 0 (by omega)]
  refine ⟨?_, by rw [hNeq]; exact hγ, by rw [hNeq]; exact hNe, hψpos⟩
  unfold Tower.TowerData.rho
  rw [hψeq, div_le_div_iff₀ (by linarith) hψpos, hAflat, hNeq]
  have hNβ : 0 ≤ p.N ^ p.β := (Real.rpow_pos_of_pos hNpos _).le
  have h1 : p.N ^ p.β * ‖T.xiN n (T.t n)‖ * T.psi0 n ≤ 5.7 * p.N ^ p.β := by nlinarith
  rw [← hψeq] at *; nlinarith

/-- The reciprocal shear rates from layer `n` on sum to a geometric multiple of the first. -/
theorem sum_inv_sigmaFlat_le {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hSR : T.StateCore k)
    (n : ℕ) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ico n k, (T.sigmaFlat i)⁻¹ ≤ (T.sigmaFlat n)⁻¹ / (1 - 1e-5) := by
  have hκ : 0 < κ := hSR.kappa_pos
  obtain ⟨hmono, -, -⟩ := TowerEstimates.TowerData.aflat_chain T k hSR
  have hσpos : ∀ i, i ≤ k → 0 < T.sigmaFlat i :=
    fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos i hi))
  have hstep : ∀ i, i + 1 ≤ k → (T.sigmaFlat (i + 1))⁻¹ ≤ 1e-5 * (T.sigmaFlat i)⁻¹ := by
    intro i hi
    have h := hmono i (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel_left, pow_one] at h
    have hσ : T.sigmaFlat i * 1e5 ≤ T.sigmaFlat (i + 1) := by
      unfold Tower.TowerData.sigmaFlat
      rw [show (1e5 : ℝ) = Real.sqrt
          1e10 by rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (mul_pos hκ (hSR.Aflat_pos i (by omega))).le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hi0 := hσpos i (by omega); have hi1 := hσpos (i + 1) hi
    rw [inv_le_comm₀ hi1 (by positivity), mul_inv, inv_inv]
    rw [show (1e-5 : ℝ)⁻¹ * T.sigmaFlat i = T.sigmaFlat i * 1e5 by norm_num; ring]; exact hσ
  set W := ∑ i ∈ Finset.Ico n k, (T.sigmaFlat i)⁻¹ with hW
  rcases Nat.lt_or_ge n k with hnk' | hnk'
  · have h1 : W = (T.sigmaFlat n)⁻¹ + ∑ i ∈ Finset.Ico (n + 1) k, (T.sigmaFlat i)⁻¹ := by
      rw [hW, Finset.sum_eq_sum_Ico_succ_bot hnk']
    have h2 : ∑ i ∈ Finset.Ico (n + 1) k, (T.sigmaFlat i)⁻¹ ≤ 1e-5 * ∑ i ∈ Finset.Ico n (k - 1),
        (T.sigmaFlat i)⁻¹ := by
      rw [Finset.mul_sum]
      have : Finset.Ico (n + 1) k = (Finset.Ico n (k - 1)).image (· + 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_image]; constructor
        · intro h; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [this, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
      exact Finset.sum_le_sum fun i hi ↦ hstep i (by have := Finset.mem_Ico.1 hi; omega)
    have h3 : ∑ i ∈ Finset.Ico n (k - 1), (T.sigmaFlat i)⁻¹ ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        (fun i hi _ ↦ inv_nonneg.2 (hσpos i (by have := Finset.mem_Ico.1 hi; omega)).le)
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  · have : W = 0 := by rw [hW, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    rw [this]; exact div_nonneg (inv_nonneg.2 (hσpos n hnk).le) (by norm_num)

/-- The reciprocal rates from `n` to `k - 1` sum to at most `sigmaFlat n⁻¹ / (1 - 1e-5)`. -/
private theorem rinputs_linH2_aux_recip {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hSR : T.StateRed k)
    (n : ℕ) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ico n k, (T.sigmaFlat i)⁻¹ ≤ (T.sigmaFlat n)⁻¹ / (1 - 1e-5) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  exact sum_inv_sigmaFlat_le T k hSR.toStateCore n hnk

/-- The numerical step of `rinputs_linH2`. -/
theorem rinputs_linH2_aux_arith (ε σ S r c : ℝ) (hε : 0 ≤ ε) (hσ : 316 ≤ σ) (hS : 0 ≤ S)
    (hσS : σ * S ≤ 1.2 * r + 1.20002) (hr : 5.29e11 ≤ r) (hc1 : 1 ≤ c) (hc2 : c ≤ 1.0023)
    (hερ : ε * r ^ 2 ≤ 0.57e-6) :
    ε * σ * (c * S) * (2 + 3 * (c * S) * (1 + 6.7 * σ)) ≤ 2e-3 := by
  set X := c * σ * S with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ 1.2031 * r := by nlinarith
  have hbr : 3 * (c * S) * (1 + 6.7 * σ) ≤ 20.11 * X := by nlinarith
  have hmain : ε * σ * (c * S) * (2 + 3 * (c * S) * (1 + 6.7 * σ)) ≤ ε * (X * (2 + 20.11 * X)) := by
    have h1 : ε * σ * (c * S) = ε * X := by rw [hX]; ring
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hX0) hε
  have hXr : X * (2 + 20.11 * X) ≤ 29.13 * r ^ 2 := by nlinarith
  calc ε * σ * (c * S) * (2 + 3 * (c * S) * (1 + 6.7 * σ)) ≤ ε * (X * (2 + 20.11 * X)) := hmain
    _ ≤ ε * (29.13 * r ^ 2) := mul_le_mul_of_nonneg_left hXr hε
    _ = 29.13 * (ε * r ^ 2) := by ring
    _ ≤ 2e-3 := by nlinarith

/-- The integrated jet error of each older layer against the time left in the tower is at most
`2e-3`, the hypothesis of the Jacobian bound for layers `m ≥ 2`. -/
private theorem rinputs_linH2 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr)
    (k : ℕ) (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (T' : TowerData κ Pr)
    (hA : T.AgreesUpTo T' k) :
    ∀ m, 2 ≤ m → m ≤ k →
      T'.epsJ Cε (m - 1) * T'.sigmaFlat (m - 1) *
          (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T'.varsigma j) *
        (2 + 3 * (Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T'.varsigma j) *
          (1 + 6.7 * T'.sigmaFlat (m - 1))) ≤ 2e-3 := by
  intro m hm hmk
  have hSt := hD.state
  have hSR := hSt.1
  have hκ := hD.kpos
  set n := m - 1
  have hn1 : 1 ≤ n := by omega
  have hnk : n ≤ k := by omega
  obtain ⟨hsc, -, hvs, _⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hA hSR.t_mono
  have hP : T'.P n = T.P n := (hsc n hnk).2.2.1
  have hN : T'.N n = T.N n := (hsc n hnk).2.2.2.1
  have hσ' : T'.sigmaFlat n = T.sigmaFlat n := (hsc n hnk).2.2.2.2.2.2.2.1
  have heps : T'.epsJ Cε n = T.epsJ Cε n := by unfold TowerData.epsJ TowerData.gaugeJ; rw [hN, hP]
  have hsum : ∑ j ∈ Finset.Ico n (k + 1), T'.varsigma j = ∑ j ∈ Finset.Ico n (k + 1),
      T.varsigma j :=
    Finset.sum_congr rfl fun j hj ↦ hvs j (by have := Finset.mem_Ico.1 hj; omega)
  rw [heps, hσ', hsum]
  obtain ⟨hρle, hγ, hNe, _⟩ := rinputs_linH2_aux_rho Cg T k hSt n hn1 hnk
  obtain ⟨_, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T k hSR.toStateCore
  obtain ⟨-, -, -, -, -, -, -, -, -, hρ23, hlast⟩ :=
    TowerEstimates.TowerData.schedule_sizes T k Cg hSt
  set σ := T.sigmaFlat n with hσdef
  have hσpos : 0 < σ := Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos n hnk))
  have hσ316 : 316 ≤ σ := by
    have h0 : 316 ≤ T.sigmaFlat 0 := by
      unfold Tower.TowerData.sigmaFlat
      rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
      have h5 := hSR.S7_base
      rw [show (316 : ℝ) = Real.sqrt (316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact h0.trans (hσmono 0 n (by omega) hnk)
  set S := ∑ j ∈ Finset.Ico n (k + 1), T.varsigma j with hSdef
  have hς0 : ∀ j, n ≤ j → j ≤ k → 0 ≤ T.varsigma j := fun j hj hjk ↦ (hlast j (by omega) hjk).1.le
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j hj ↦
      hς0 j (Finset.mem_Ico.1 hj).1 (by have := Finset.mem_Ico.1 hj; omega)
  set r := T.rho n ^ (1 / 2 : ℝ) with hrdef
  have hρpos : 0 < T.rho n := by linarith [hρ23 n hn1 hnk]
  have hr : 5.29e11 ≤ r := by
    have h1 : (2.8e23 : ℝ) ^ (1 / 2 : ℝ) ≤ r :=
      Real.rpow_le_rpow (by norm_num) (hρ23 n hn1 hnk) (by norm_num)
    have h2 : (5.29e11 : ℝ) ≤ (2.8e23 : ℝ) ^ (1 / 2 : ℝ) := by cega
    linarith
  have hr2 : r ^ 2 = T.rho n := by
    rw [hrdef, ← Real.rpow_natCast, ← Real.rpow_mul hρpos.le]; norm_num
  have hσS : σ * S ≤ 1.2 * r + 1.20002 := by
    have hsplit : S = T.varsigma n + ∑ j ∈ Finset.Ico (n + 1) (k + 1), T.varsigma j := by
      rw [hSdef, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have h1 : σ * T.varsigma n ≤ 1.2 * r := (hlast n hn1 hnk).2.2
    have h2 : ∀ j ∈ Finset.Ico (n + 1) (k + 1), T.varsigma j ≤ 1.2 * (T.sigmaFlat (j - 1))⁻¹ := by
      intro j hj
      have hj' := Finset.mem_Ico.1 hj
      have h := (hlast j (by omega) (by omega)).2.1
      have hp : 0 < T.sigmaFlat (j - 1) :=
        Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos (j - 1) (by omega)))
      rw [← div_eq_mul_inv, le_div_iff₀ hp]; linarith
    have h3 : ∑ j ∈ Finset.Ico (n + 1) (k + 1), T.varsigma j ≤ 1.2 * ∑ i ∈ Finset.Ico n k,
        (T.sigmaFlat i)⁻¹ := by
      rw [Finset.mul_sum]
      have : Finset.Ico (n + 1) (k + 1) = (Finset.Ico n k).image (· + 1) := by norm_num
      rw [this, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have := h2 (i + 1) (by have := Finset.mem_Ico.1 hi; simp only [Finset.mem_Ico]; omega)
      simpa using this
    have h4 := rinputs_linH2_aux_recip T k hSR n hnk
    have h5 : σ * ∑ i ∈ Finset.Ico n k, (T.sigmaFlat i)⁻¹ ≤ 1 / (1 - 1e-5) := by
      have := mul_le_mul_of_nonneg_left h4 hσpos.le
      rw [hσdef, mul_div_assoc', mul_inv_cancel₀ hσpos.ne'] at this
      exact this
    rw [hsplit, mul_add]
    nlinarith [h3, h5, Finset.sum_nonneg (fun i (hi : i ∈ Finset.Ico n k) ↦
      inv_nonneg.2 (Real.sqrt_nonneg (κ * T.Aflat i)))]
  set p := T.P n with hp
  have hNeq : T.N n = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hβpos := p.β_pos
  have hβle := p.β_le
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) (hNeq ▸ hNe)
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNeq ▸ hNe
  set P := Real.log p.N ^ Cε p.β with hPdef
  have hCg : 0 ≤ Cg p.β := by
    have h1 := hD.cg p.β hβpos hβle
    have h8 : (0 : ℝ) ≤ 8 / p.β := by positivity
    linarith
  have hCε : Cg p.β ≤ Cε p.β := hD.ceps p.β
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 (hCg.trans hCε)
  have hγP : 10 / T.psi0 n ≤ P := by
    rw [hNeq] at hγ
    exact hγ.trans (Real.rpow_le_rpow_of_exponent_le hlog1 hCε)
  have hthr : NStar p.β ≤ p.N := by rw [← hNeq]; exact hD.thr n hn1 hnk
  obtain ⟨-, hsmall, -⟩ := nthrAbs_spec p.β (Cε p.β) p.N ((hD.nabs p.β hβpos).trans hthr) hβpos hβle
  have hgauge : gaugeP (Cε p.β) p.N = P := rfl
  rw [hgauge] at hsmall
  have hq : p.N ^ (-(p.β / 2)) * P ^ 2 ≤ 1e-6 := by
    have hl : 1 ≤ (Real.log p.N / p.β) ^ 2 := by
      have : 1 ≤ Real.log p.N / p.β := by rw [le_div_iff₀ hβpos]; nlinarith
      nlinarith
    have h0 : 0 ≤ p.N ^ (-(p.β / 2)) * P ^ 2 := by positivity
    calc p.N ^ (-(p.β / 2)) * P ^ 2 ≤
          p.N ^ (-(p.β / 2)) * P ^ 2 * (P * (Real.log p.N / p.β) ^ 2) := by
          have : 1 ≤ P * (Real.log p.N / p.β) ^ 2 := by nlinarith
          exact le_mul_of_one_le_right h0 this
      _ = p.N ^ (-(p.β / 2)) * P ^ 3 * (Real.log p.N / p.β) ^ 2 := by ring
      _ ≤ 1e-6 := hsmall
  have hεdef : T.epsJ Cε n = p.N ^ (-(3 * p.β / 2)) * P := by
    unfold TowerData.epsJ TowerData.gaugeJ; rw [ite_eq_right (by omega), hNeq]
  have hε0 : 0 ≤ T.epsJ Cε n := by rw [hεdef]; positivity
  have hερ : T.epsJ Cε n * r ^ 2 ≤ 0.57e-6 := by
    rw [hr2, hεdef]
    have h1 : p.N ^ (-(3 * p.β / 2)) * P * T.rho n ≤
        p.N ^ (-(3 * p.β / 2)) * P * (5.7 * p.N ^ p.β / T.psi0 n) := by
      rw [hNeq] at hρle; exact mul_le_mul_of_nonneg_left hρle (by positivity)
    have h2 : p.N ^ (-(3 * p.β / 2)) * P * (5.7 * p.N ^ p.β / T.psi0 n) =
        0.57 * (p.N ^ (-(3 * p.β / 2)) * p.N ^ p.β) * P * (10 / T.psi0 n) := by ring
    have h3 : p.N ^ (-(3 * p.β / 2)) * p.N ^ p.β = p.N ^ (-(p.β / 2)) := by
      rw [← Real.rpow_add hNpos]; ring_nf
    rw [h2, h3] at h1
    have h4 : 0.57 * p.N ^ (-(p.β / 2)) * P * (10 / T.psi0 n) ≤ 0.57 * p.N ^ (-(p.β / 2)) * P * P :=
      mul_le_mul_of_nonneg_left hγP (by positivity)
    have h5 : 0.57 * p.N ^ (-(p.β / 2)) * P * P = 0.57 * (p.N ^ (-(p.β / 2)) * P ^ 2) := by ring
    linarith [h1, h4, hq, h5]
  exact rinputs_linH2_aux_arith (T.epsJ Cε n) σ S r (Real.exp 0.0022) hε0 hσ316 hS0 hσS hr
    (Real.one_le_exp (by norm_num)) (by cega) hερ

/-- Towers that agree up to stage `k` have the same layers and readings up to `t k`. -/
theorem rinputs_of_records_aux_agree {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k)
    (hmono : StrictMonoOn T.t {i | i ≤ k}) :
    ∀ i, i ≤ k → ∀ s, 0 ≤ s → s ≤ T.t k →
      T'.θL i s = T.θL i s ∧ T'.uL i s = T.uL i s ∧ T'.omL i s = T.omL i s ∧
      T'.Theta i s = T.Theta i s ∧ T'.xi i s = T.xi i s ∧ T'.Agrad i s = T.Agrad i s ∧
      T'.Omega i s = T.Omega i s ∧ T'.sigmaFlat i = T.sigmaFlat i := by
  intro i hi s hs0 hsk
  have hb : T'.base = T.base := hA.base
  have hP : ∀ j, j ≤ k → T'.P j = T.P j := fun j hj ↦ (hA.params j hj).1
  have ht : ∀ j, j ≤ k → T'.t j = T.t j := fun j hj ↦ (hA.times j hj).1
  have htle : ∀ j, j ≤ k → T.t j ≤ T.t k :=
    fun j hj ↦ hmono.monotoneOn (by simpa using hj) (by simp) hj
  have hN : ∀ j, j ≤ k → T'.N j = T.N j := fun j hj ↦ by unfold Tower.TowerData.N; rw [hb, hP j hj]
  have htIn : ∀ j, j ≤ k → T'.tIn j = T.tIn j := fun j hj ↦ by
    unfold Tower.TowerData.tIn; exact ht (j - 1) (by omega)
  have htInle : ∀ j, j ≤ k → T.tIn j ≤ T.t k := fun j hj ↦ by
    unfold Tower.TowerData.tIn; exact htle (j - 1) (by omega)
  obtain ⟨hθ, hω, hu, _⟩ := hA.fields i hi s hsk
  have hTheta : ∀ u, u ≤ T.t k → T'.Theta i u = T.Theta i u := by
    intro u hu
    unfold Tower.TowerData.Theta
    rw [hb, hP i hi]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ite_false]
      unfold Tower.TowerData.ramp Tower.TowerData.growth
      rw [hN (i - 1) (by omega), htIn i hi, (hA.kin i hi (T.tIn i) (htInle i hi) u hu).2]
  have hxiN : ∀ u, u ≤ T.t k → T'.xiN i u = T.xiN i u := by
    intro u hu
    unfold Tower.TowerData.xiN
    by_cases hi0 : i = 0
    · simp only [hi0, ite_true]; rw [hA.control u hu]
    · simp only [hi0, ite_false]; rw [(hA.fields i hi u hu).2.2.2]
  have hxi : ∀ u, u ≤ T.t k → T'.xi i u = T.xi i u := fun u hu ↦ by
    unfold Tower.TowerData.xi; rw [hN i hi, hxiN u hu]
  have hAgrad : ∀ u, u ≤ T.t k → T'.Agrad i u = T.Agrad i u := fun u hu ↦ by
    unfold Tower.TowerData.Agrad; rw [hTheta u hu, hxi u hu]
  have hAflat : T'.Aflat i = T.Aflat i := by
    unfold Tower.TowerData.Aflat; rw [ht i hi]; exact hAgrad _ (htle i hi)
  have hσ : T'.sigmaFlat i = T.sigmaFlat i := by unfold Tower.TowerData.sigmaFlat; rw [hAflat]
  have hThlt : ∀ u, u ≤ T.t k → T'.Thlt i u = T.Thlt i u := by
    intro u hu
    funext x
    unfold Tower.TowerData.Thlt
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hA.fields j (by have := Finset.mem_range.1 hj; omega) u hu).1]
  have hAflat4 : T'.Aflat4 i = T.Aflat4 i := by
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Tower.TowerData.bg Background.G
    simp only [min_self]
    rw [htIn i hi, hThlt _ (htInle i hi)]
  have hOmega : T'.Omega i s = T.Omega i s := by
    unfold Tower.TowerData.Omega
    by_cases hi0 : i = 0
    · simp only [hi0, ite_true]
      unfold Tower.TowerData.Om0
      rw [hb]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le hs0] at hτ
      simp only
      rw [hA.control τ (hτ.2.trans hsk)]
    · simp only [hi0, ite_false]
      unfold Tower.TowerData.nu Tower.TowerData.ramp Tower.TowerData.whatD
      rw [hN i hi, hAflat4, hN (i - 1) (by omega), htIn i hi, hP i hi,
        (hA.kin i hi (T.tIn i) (htInle i hi) s hsk).2]
  exact ⟨hθ, hu, hω, hTheta s hsk, hxi s hsk, hAgrad s hsk, hOmega, hσ⟩

/-- Site jet bounds pass to a tower that agrees up to stage `k`. -/
theorem rinputs_of_records_aux_jets {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k)
    (hmono : StrictMonoOn T.t {i | i ≤ k}) (eps eps' : ℕ → ℝ) (i : ℕ) (hi : i ≤ k)
    (heps : eps' i = eps i) (s : ℝ) (hs0 : 0 ≤ s) (hsk : s ≤ T.t k) (h : SiteJetBounds T eps i s) :
    SiteJetBounds T' eps' i s := by
  obtain ⟨hθ, hu, hω, hΘ, hxi, hA', hΩ, hσ⟩ :=
    rinputs_of_records_aux_agree T T' k hA hmono i hi s hs0 hsk
  obtain ⟨d1, d2, th, v, z⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ]; exact d1
  · rw [hu]; exact d2
  · rw [hθ, hΘ, hxi, hA', heps]; exact th
  · rw [hu, hΩ, hxi, hσ, heps]; exact v
  · rw [hθ, hu, hω]; exact z

/-- The records on `[t k, ts]` and the class facts give the inputs `RInputs` of Theorem R, with
propagator constants below half the gauge. -/
theorem rinputs_of_records {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (ts : ℝ)
    (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageRecords Cg Cε T T' k s)
    (hclass : TowerEstimates.TowerData.ClassFacts T' k ts) :
    ∃ C : ℕ → ℝ, TowerEstimates.TowerData.RInputs T T' k c βnext ts Cg Cε C ∧
      ∀ m, 1 ≤ m → m ≤ k → 0 < C m ∧ 2 * C m ≤ (T'.P m).gauge (Cg (T'.P m).β) := by
  have hpins := TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext t₁ hrun
  obtain ⟨hA, -, _, -, ⟨hCinf, hdk, hd1⟩, -, -⟩ := hpins
  have hmonoS := hD.state.1.t_mono
  have ht0 : T.t 0 = 0 := hD.state.1.t_zero
  have hS' : T'.State Cg k := state_transport Cg T T' k hA hD.state
  have htk : T'.t k = T.t k := (hA.times k le_rfl).1
  have htle : ∀ j, j ≤ k → T.t j ≤ T.t k :=
    fun j hj ↦ hmonoS.monotoneOn (by simpa using hj) (by simp) hj
  have htk0 : 0 < T.t k := by
    have := hmonoS (show (0 : ℕ) ∈ {i | i ≤ k} by simp) (show k ∈ {i | i ≤ k} by simp)
        (by have := hD.hk; omega)
    rwa [ht0] at this
  have hdiff : DifferentiableAt ℝ T'.ψ ts := by
    rcases eq_or_lt_of_le hts.2 with h1 | h1
    · rw [h1]; exact hd1
    · rcases eq_or_lt_of_le hts.1 with h0 | h0
      · rw [← h0]; exact hdk
      · exact (hCinf.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (htk0.trans h0) h1)
  have hrunS := Evolution.Tower.isPartialRun_restrict T T' k c βnext t₁ ts hrun
      hmonoS.monotoneOn hts hdiff
  have hH1 : ∀ m, ∃ Cm : ℝ, (1 ≤ m → m ≤ k →
      T'.H1m m Cm (T'.t m) ∧ 0 < Cm ∧ 2 * Cm ≤ (T'.P m).gauge (Cg (T'.P m).β)) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ k
    · obtain ⟨Cm, hpos, hg, hH, -⟩ := hS'.2.H1own m hm.1 hm.2
      exact ⟨Cm, fun _ _ ↦ ⟨hH, hpos, hg⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hm⟩
  choose C hC using hH1
  refine ⟨C, ⟨hD.hk, hrunS, hB', hS', fun m hm hmk ↦ (hC m hm hmk).1, ?_, ?_, ?_,
      ?_, ?_, hclass, ?_, ?_⟩,
    fun m hm hmk ↦ (hC m hm hmk).2⟩
  · intro s hs
    exact (hrec s ⟨by rw [← htk]; exact hs.1, hs.2.le⟩).2.2.1
  · intro m hm hmk
    obtain ⟨⟨R, _, -, K, hS4, hG, -⟩, -⟩ := (hrec ts ⟨hts.1, le_rfl⟩).2.2.1 m hm hmk
    exact ⟨hS4.wf, hG.Aflat.1⟩
  · intro i hi s hs
    rcases le_or_gt s (T.t k) with h1 | h1
    · have hti : T'.t i = T.t i := (hA.times i hi).1
      have hs0 : 0 ≤ s := by
        have := htle 0 (by omega); rw [ht0] at this
        have h2 : T.t 0 ≤ T.t i := hmonoS.monotoneOn (by simp) (by simpa using hi) (by omega)
        rw [ht0] at h2; linarith [hs.1, hti]
      have hP : T'.P i = T.P i := (hA.params i hi).1
      have heps : T'.epsJ Cε i = T.epsJ Cε i := by
        unfold TowerData.epsJ TowerData.gaugeJ Tower.TowerData.N; rw [hA.base, hP]
      exact rinputs_of_records_aux_jets T T' k hA hmonoS _ _ i hi heps s hs0 h1
        (hD.jetsPrefix i hi s ⟨by rw [← hti]; exact hs.1, h1⟩)
    · exact (hrec s ⟨h1.le, hs.2⟩).2.2.2.2 i hi
  · have h := abs10UpTo_of_sched T Cε (k + 1) hD.abs10
    have heps : ∀ j, j ≤ k → T'.epsJ Cε j = T.epsJ Cε j := fun j hj ↦ by
      unfold TowerData.epsJ TowerData.gaugeJ Tower.TowerData.N; rw [hA.base, (hA.params j hj).1]
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨by rw [heps 0 (by omega)]; exact h0, fun j hj ↦ by
      rw [heps j (by omega)]; exact h1 j hj, ?_⟩
    rw [Finset.sum_congr rfl (fun j hj ↦ heps j (by have := Finset.mem_range.1 hj; omega))]
    exact h2
  · exact rinputs_linH2 NStar Cg Cε Nrow Kexp T k βnext hD T' hA
  · intro s hs
    exact (hrec s ⟨by rw [← htk]; exact hs.1, hs.2.le⟩).1
  · rw [htk]
    exact stageCond_at_park NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun

/-- The new layer's jet error times its stage ratio is at most `1.2e-15`. -/
private theorem lever_cross_budget_aux_rho {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State Cg (k + 1))
    (hN : NthrAbs (T.P (k + 1)).β (Cε (T.P (k + 1)).β) ≤ T.N (k + 1))
    (hlam : (T.P (k + 1)).Λ = Real.log (T.growth (k + 1) (T.t (k + 1))))
    (hsched : (T.P (k + 1)).steer = T.steerSched (k + 1)) :
    T.epsJ Cε (k + 1) * T.rho (k + 1) ≤ 1.2e-15 := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  obtain ⟨hSR, hPDE⟩ := hS
  set p : LayerParams := T.P (k + 1) with hp
  set β : ℝ := p.β with hβdef
  set N : ℝ := p.N with hNdef
  clear_value p β N
  set m0r : ℝ := (p.m0 : ℝ) with hm0r
  clear_value m0r
  have hm0r0 : 0 ≤ m0r := by rw [hm0r]; exact Nat.cast_nonneg _
  have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
  have hβ1 : β ≤ 1 / 80 := by rw [hβdef]; exact p.β_le
  have hNk : T.N (k + 1) = N := by rw [hNdef, hp]; simp [TowerData.N]
  rw [hNk] at hN
  obtain ⟨hNe, -, hthr⟩ := nthrAbs_spec β (Cε β) N hN hβ0 hβ1
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  set L : ℝ := Real.log N with hLdef
  clear_value L
  have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hLβ : 1 ≤ L / β := by rw [le_div_iff₀ hβ0]; linarith
  set Q : ℝ := N ^ (-(β / 2)) * L ^ (Cε β) * (L / β) ^ 2 with hQ
  clear_value Q
  have hQ1 : Q ≤ 1e-6 := hthr
  have hε : T.epsJ Cε (k + 1) = N ^ (-(3 * β / 2)) * L ^ (Cε β) := by
    unfold TowerData.epsJ TowerData.gaugeJ; rw [ite_eq_right (Nat.succ_ne_zero k), hNk,
        ← hp, ← hβdef, ← hLdef]
  have hε0 : 0 ≤ T.epsJ Cε (k + 1) := by rw [hε]; positivity
  have hsplitN : N ^ (-(3 * β / 2)) = N ^ (-β) * N ^ (-(β / 2)) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hεQ : T.epsJ Cε (k + 1) * (N ^ β * (L / β) ^ 2) = Q := by
    rw [hε, hQ]
    have : N ^ (-(3 * β / 2)) * N ^ β = N ^ (-(β / 2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc N ^ (-(3 * β / 2)) * L ^ (Cε β) * (N ^ β * (L / β) ^ 2)
        = (N ^ (-(3 * β / 2)) * N ^ β) * L ^ (Cε β) * (L / β) ^ 2 := by ring
      _ = _ := by rw [this]
  have hεβ : T.epsJ Cε (k + 1) ≤ N ^ (-β) * β ^ 2 := by
    have h1 : T.epsJ Cε (k + 1) = N ^ (-β) * β ^ 2 * (Q / L ^ 2) := by
      rw [hε, hsplitN, hQ]; field_simp
    rw [h1]
    have h2 : Q / L ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ N ^ (-β) * β ^ 2 := by positivity
    nlinarith
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hA0 : T.Aflat 0 = T.base.A0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.base.A0_ge),
      div_mul_cancel₀ _ T.base.N0_pos.ne']
  have hAind : ∀ i, i ≤ k + 1 → (1e10 : ℝ) ^ i * T.base.A0 ≤ T.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.Aflat (i + 1) = T.rho (i + 1) * T.Aflat i := by
        unfold TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hAk : (1e10 : ℝ) ≤ T.Aflat k := by
    have h1 := hAind k (by omega)
    have h2 : (1e10 : ℝ) ^ 1 ≤ (1e10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith [T.base.A0_ge, pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) k]
  have hAkpos : 0 < T.Aflat k := by linarith
  have hfrakA : ∀ i, i ≤ k + 1 → (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ T.frakA i := by
    intro i hi
    unfold TowerData.frakA
    have h1 := hAind i hi
    have h2 : (1e5 : ℝ) ≤ κ * T.base.A0 := hSR.S7_base
    calc (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ (κ * T.base.A0) * (1e10 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) i)
      _ = κ * ((1e10 : ℝ) ^ i * T.base.A0) := by ring
      _ ≤ κ * T.Aflat i := mul_le_mul_of_nonneg_left h1 hκ.le
  have hfrakA1 : ∀ i, i ≤ k + 1 → (1 : ℝ) ≤ T.frakA i := fun i hi ↦
    le_trans
      (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (Nat.zero_le i);
           simp at this; nlinarith)
      (hfrakA i hi)
  have hfrakApos : ∀ i, i ≤ k + 1 → 0 < T.frakA i :=
    fun i hi ↦ lt_of_lt_of_le one_pos (hfrakA1 i hi)
  have hρkpos : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk (by omega))
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ (β - 1) := by
    unfold LayerParams.thetaSeed
    rw [← hNdef, ← hm0r, show Real.exp p.Λ = N ^ (m0r + β) by
      rw [hNdef]; unfold LayerParams.N; rw [← Real.exp_mul, ← hβdef, ← hm0r]; congr 1; field_simp,
          ← Real.rpow_add hNpos]
    congr 1; ring
  have hramp : T.ramp (k + 1) (T.t (k + 1)) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    have hre := hSR.ramp_end (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hre
    have hNk0 : 0 < T.N k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp [TowerData.N, T.base.N0_pos]
      · simp only [TowerData.N, h0.ne', ↓reduceIte]; unfold LayerParams.N; exact Real.exp_pos _
    rw [Nat.add_sub_cancel]
    have : (T.N k)⁻¹ ≤ T.t (k + 1) - T.tIn (k + 1) := by linarith
    calc (1 : ℝ) = T.N k * (T.N k)⁻¹ := by field_simp
      _ ≤ T.N k * (T.t (k + 1) - T.tIn (k + 1)) := mul_le_mul_of_nonneg_left this hNk0.le
  have hTheta : |T.Theta (k + 1) (T.t (k + 1))| ≤ N ^ (β - 1) := by
    unfold TowerData.Theta
    have hseedpos : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
          (by unfold LayerParams.N; exact Real.exp_pos _) _
    rw [ite_eq_right (Nat.succ_ne_zero k), hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg,
        abs_one, one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, ← hexpΛ]
    refine mul_le_mul_of_nonneg_left ?_ hseedpos.le
    rcases eq_or_ne (T.growth (k + 1) (T.t (k + 1))) 0 with hz | hz
    · rw [hz, abs_zero]; exact (Real.exp_pos _).le
    · rw [hlam, Real.exp_log_eq_abs hz]
  have hψ₀pos : 0 < p.psi0 := by
    unfold LayerParams.psi0
    have : 0 < p.steer := by
      rw [hsched]; unfold TowerData.steerSched Schedule.steerR
      split_ifs
      · positivity
      · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
          (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num)
            (hSR.S7_rho _ (by omega) (by omega))) _)
    exact mul_pos this (Real.rpow_pos_of_pos p.aPrev_pos _)
  have hxiN : ‖T.xiN (k + 1) (T.t (k + 1))‖ ≤ 5.7 / p.psi0 := by
    have hW := (hSR.W3_stretch (k + 1) (by omega) le_rfl).2
    rw [le_div_iff₀ hψ₀pos]; unfold TowerData.psi0 at hW; rw [← hp] at hW; linarith
  have hAnew : T.Aflat (k + 1) ≤ 5.7 * N ^ β / p.psi0 := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
    calc |T.Theta (k + 1) (T.t (k + 1))| * (N * ‖T.xiN (k + 1) (T.t (k + 1))‖)
        ≤ N ^ (β - 1) * (N * (5.7 / p.psi0)) :=
          mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity)
            (Real.rpow_nonneg hNpos.le _)
      _ = 5.7 * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
      _ = 5.7 * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
  have haPrev : p.aPrev ≤ 8 * T.frakA k := by
    rw [hp, (hSR.sched (k + 1) (by omega) le_rfl).2, Nat.add_sub_cancel]
    unfold TowerData.frakA
    have hman := hSR.man_mem (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hman
    have hAw := (hPDE.L k hk (by omega)).A_window (T.manStart (k + 1))
      ⟨(show T.tIn k ≤ T.t k from by
          unfold TowerData.tIn
          exact (hSR.t_mono.le_iff_le (by simp only [Set.mem_ofPred_eq]; omega)
            (by simp only [Set.mem_ofPred_eq]; omega)).2 (Nat.sub_le k 1)).trans hman.1.le,
        hman.2.le⟩ hman.1.le
    calc κ * T.Agrad k (T.manStart (k + 1)) ≤
          κ * (8 * T.Aflat k) := mul_le_mul_of_nonneg_left hAw.2 hκ.le
      _ = 8 * (κ * T.Aflat k) := by ring
  have hst : 0 < p.steer := by
    rw [hsched]; unfold TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (hfrakApos _ (by omega)) _))
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) (hSR.S7_rho _ (by omega) (by omega))) _)
  have hFk := hfrakApos k (by omega)
  have h8 : (8 * T.frakA k) ^ (-(1 / 3 : ℝ)) = T.frakA k ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [Real.mul_rpow (by norm_num) hFk.le,
      show (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)];
            norm_num [Real.rpow_neg_one]]
    ring
  have hψlow : p.steer * T.frakA k ^ (-(1 / 3 : ℝ)) / 2 ≤ p.psi0 := by
    unfold LayerParams.psi0
    rw [mul_div_assoc, ← h8]
    exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos p.aPrev_pos haPrev (by norm_num)) hst.le
  have hcancel : T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by
    rw [← Real.rpow_add hFk]; norm_num
  have hinvψ : 1 / p.psi0 ≤ 2 * T.frakA k ^ (1 / 3 : ℝ) / p.steer := by
    rw [div_le_div_iff₀ hψ₀pos hst]
    calc 1 * p.steer = 2 * T.frakA k ^ (1 / 3 : ℝ) *
          (p.steer * T.frakA k ^ (-(1 / 3 : ℝ)) / 2) := by
          grind
      _ ≤ 2 * T.frakA k ^ (1 / 3 : ℝ) * p.psi0 := mul_le_mul_of_nonneg_left hψlow (by positivity)
  have hθ : T.frakA k ^ (1 / 3 : ℝ) / p.steer ≤ (L / β) ^ 2 := by
    rw [hsched]
    unfold TowerData.steerSched Schedule.steerR
    split_ifs with hk2
    · have hk1 : k = 1 := by omega
      have hN2 : T.N (1 + 1) = N := by rw [← hNk, hk1]
      have hP2 : T.P (1 + 1) = p := by rw [hp, hk1]
      have hx0 : 0 < L / (5 * β) := by positivity
      have hx1 : 1 ≤ L / (5 * β) := by rw [le_div_iff₀ (by positivity)]; linarith only [hβ1, hL1]
      have e1 : Real.log (T.N (1 + 1)) = L := by rw [hN2, hLdef]
      have e2 : (T.P (1 + 1)).β = β := by rw [hP2, hβdef]
      have hx1' : 1 ≤ Real.log (T.N (1 + 1)) / (5 * (T.P (1 + 1)).β) := by rw [e1, e2]; exact hx1
      have hg3' : T.frakA 1 ≤ (L / (5 * β)) ^ (6 : ℕ) := by
        obtain ⟨-, -, hg3, -⟩ := hSR.S7_gauge 1 le_rfl (by omega)
        have h6 :=
          hg3.trans (Real.rpow_le_rpow_of_exponent_le hx1' (show (3.1 : ℝ) ≤ 6 by norm_num))
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, e1, e2] at h6
        exact h6
      have hsq : Real.sqrt 2 ≤ 3 / 2 := by
        rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hst2 : (3 / 10 : ℝ) ≤ 0.45 / Real.sqrt 2 := by
        rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; linarith only [hsq]
      have hF13 : T.frakA 1 ^ (1 / 3 : ℝ) ≤ (L / (5 * β)) ^ 2 := by
        calc T.frakA 1 ^ (1 / 3 : ℝ) ≤ ((L / (5 * β)) ^ (6 : ℕ)) ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (hfrakApos 1 (by omega)).le hg3' (by norm_num)
          _ = (L / (5 * β)) ^ ((6 : ℝ) * (1 / 3)) := by
              rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hx0.le]; norm_num
          _ = (L / (5 * β)) ^ 2 := by norm_num
      have h25 : (L / (5 * β)) ^ 2 = (L / β) ^ 2 / 25 := by ring
      rw [hk1, div_le_iff₀ (by positivity)]
      have hLβ0 : 0 ≤ (L / β) ^ 2 := by positivity
      have hprod := mul_le_mul_of_nonneg_left hst2 hLβ0
      linarith only [hprod, hF13, h25, hLβ0]
    · rw [Nat.add_sub_cancel]
      have hρk : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk (by omega))
      have hρhalf : 0 < T.rho k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρk _
      have heq : T.frakA k ^ (1 / 3 : ℝ) /
          (55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ))) =
          T.rho k ^ (1 / 2 : ℝ) / 55.2 := by
        rw [Real.rpow_neg hρk.le]
        field_simp
      rw [heq, div_le_iff₀ (by norm_num)]
      have hg1 := (hSR.S7_gauge k hk le_rfl).1
      rw [hNk, ← hp, ← hβdef, ← hLdef] at hg1
      have h1 : T.rho k ^ (1 / 2 : ℝ) ≤ L / β := by
        rw [le_div_iff₀ hβ0]; nlinarith only [hg1, mul_pos hβ0 hρhalf]
      have h3 : L / β ≤ (L / β) ^ 2 := le_self_pow₀ hLβ two_ne_zero
      nlinarith only [h1, h3, sq_nonneg (L / β), hρhalf]
  have hAnew' : T.Aflat (k + 1) ≤ 11.4 * (N ^ β * (L / β) ^ 2) := by
    calc T.Aflat (k + 1) ≤ 5.7 * N ^ β / p.psi0 := hAnew
      _ = 5.7 * N ^ β * (1 / p.psi0) := by ring
      _ ≤ 5.7 * N ^ β * (2 * T.frakA k ^ (1 / 3 : ℝ) / p.steer) :=
        mul_le_mul_of_nonneg_left hinvψ (by positivity)
      _ = 11.4 * N ^ β * (T.frakA k ^ (1 / 3 : ℝ) / p.steer) := by ring
      _ ≤ 11.4 * N ^ β * (L / β) ^ 2 := mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = 11.4 * (N ^ β * (L / β) ^ 2) := by ring
  have hρnew : T.rho (k + 1) ≤ 1.14e-9 * (N ^ β * (L / β) ^ 2) := by
    unfold TowerData.rho
    rw [Nat.add_sub_cancel, div_le_iff₀ hAkpos]
    have hX0 : 0 ≤ 1.14e-9 * (N ^ β * (L / β) ^ 2) := by positivity
    have hprod := mul_le_mul_of_nonneg_left hAk hX0
    linarith only [hprod, hAnew']
  have hερ : T.epsJ Cε (k + 1) * T.rho (k + 1) ≤ 1.2e-15 := by
    calc T.epsJ Cε (k + 1) * T.rho (k + 1) ≤
          T.epsJ Cε (k + 1) * (1.14e-9 * (N ^ β * (L / β) ^ 2)) :=
          mul_le_mul_of_nonneg_left hρnew hε0
      _ = 1.14e-9 * Q := by rw [← hεQ]; ring
      _ ≤ 1.14e-9 * 1e-6 := mul_le_mul_of_nonneg_left hQ1 (by norm_num)
      _ ≤ 1.2e-15 := by norm_num
  exact hερ

/-- The lever budget: `epsJ k sigmaFlat k varsigma k ≤ 1e-3 e^(-0.05) psi0Sched (k + 1)`. -/
theorem lever_cross_budget {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) :
    T.epsJ Cε k * T.sigmaFlat k * T.varsigma k ≤
      1e-3 * (Real.exp (-0.05) * T.psi0Sched (k + 1)) := by
  have hκ := hD.kpos
  have hk := hD.hk
  obtain ⟨hSR, hPDE⟩ := hD.state
  have hN' : NthrAbs (T.P k).β (Cε (T.P k).β) ≤ T.N k :=
    (hD.nabs _ (T.P k).β_pos).trans (hD.thr k hk le_rfl)
  have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by cega
  have hframe : ∀ a : ℝ, ‖frameE2 a‖ = 1 := fun a ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hc : frameE2 a 0 = -Real.sin a ∧ frameE2 a 1 = Real.cos a := by
      constructor <;> simp [frameE2, e]
    rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
        Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hAg0 : ∀ t', T.Agrad 0 t' = T.base.A0 := by
    intro t'
    unfold TowerData.Agrad TowerData.Theta TowerData.xi TowerData.N TowerData.xiN
    simp only [ite_true, norm_smul, hframe, mul_one, Real.norm_eq_abs, BaseParams.Theta0]
    rw [abs_neg, abs_div, abs_of_pos T.base.N0_pos,
        abs_of_pos (lt_of_lt_of_le one_pos T.base.A0_ge),
      div_mul_cancel₀ _ T.base.N0_pos.ne']
  have hA0 : T.Aflat 0 = T.base.A0 := hAg0 _
  have hAind : ∀ i, i ≤ k → (1e10 : ℝ) ^ i * T.base.A0 ≤ T.Aflat i := by
    intro i
    induction i with
    | zero => intro _; rw [hA0]; simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hpos : 0 < T.Aflat i := hSR.Aflat_pos i (by omega)
      have hrho : (1e10 : ℝ) ≤ T.rho (i + 1) := hSR.S7_rho (i + 1) (by omega) hi
      have heq : T.Aflat (i + 1) = T.rho (i + 1) * T.Aflat i := by
        unfold TowerData.rho; rw [Nat.add_sub_cancel, div_mul_cancel₀ _ hpos.ne']
      rw [heq, pow_succ]
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) i]
  have hfrakA : ∀ i, i ≤ k → (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ T.frakA i := by
    intro i hi
    unfold TowerData.frakA
    have h1 := hAind i hi
    have h2 : (1e5 : ℝ) ≤ κ * T.base.A0 := hSR.S7_base
    calc (1e5 : ℝ) * (1e10 : ℝ) ^ i ≤ (κ * T.base.A0) * (1e10 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) i)
      _ = κ * ((1e10 : ℝ) ^ i * T.base.A0) := by ring
      _ ≤ κ * T.Aflat i := mul_le_mul_of_nonneg_left h1 hκ.le
  have hfrakA1 : ∀ i, i ≤ k → (1 : ℝ) ≤ T.frakA i := fun i hi ↦
    le_trans
      (by have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (Nat.zero_le i);
           simp at this; nlinarith)
      (hfrakA i hi)
  have hfrakApos : ∀ i, i ≤ k → 0 < T.frakA i := fun i hi ↦ lt_of_lt_of_le one_pos (hfrakA1 i hi)
  rcases Nat.lt_or_ge k 2 with hlt | hk2
  · obtain rfl : k = 1 := by omega
    set p : LayerParams := T.P 1 with hp
    set β : ℝ := p.β with hβdef
    set N : ℝ := p.N with hNdef
    clear_value p β N
    set m0r : ℝ := (p.m0 : ℝ) with hm0r
    clear_value m0r
    have hm0r0 : 0 ≤ m0r := by rw [hm0r]; exact Nat.cast_nonneg _
    have hβ0 : 0 < β := by rw [hβdef]; exact p.β_pos
    have hβ1 : β ≤ 1 / 80 := by rw [hβdef]; exact p.β_le
    have hNk : T.N 1 = N := by rw [hNdef, hp]; simp [TowerData.N]
    rw [hNk] at hN'
    have hN1 : NthrAbs β (Cε β) ≤ N := hN'
    obtain ⟨hNe, hthr3, -⟩ := nthrAbs_spec β (Cε β) N hN1 hβ0 hβ1
    have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
    set L : ℝ := Real.log N with hLdef
    clear_value L
    have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
    have hL0 : 0 < L := by linarith
    have hC1 : 1 ≤ Cε β := by
      have h1 := hD.cg β hβ0 hβ1
      have h2 := hD.ceps β
      have h3 : 0 ≤ 8 / β := by positivity
      linarith
    have hroom : N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4 ≤ 1e-6 := by
      refine le_trans ?_ hthr3
      unfold gaugeP
      rw [← hLdef]
      have hLC : L ≤ L ^ (Cε β) := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 hC1; rwa [Real.rpow_one] at this
      have hLC0 : 0 ≤ L ^ (Cε β) := by positivity
      have hLβ2 : L ^ 2 ≤ (L / β) ^ 2 := by
        have : L ≤ L / β := by rw [le_div_iff₀ hβ0]; nlinarith
        exact pow_le_pow_left₀ hL0.le this 2
      have hN0 : 0 ≤ N ^ (-(β / 2)) := Real.rpow_nonneg hNpos.le _
      have e1 : L ^ (Cε β) * L ^ 4 ≤ (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 := by
        rw [show (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 =
            L ^ (Cε β) * (L ^ (Cε β) * L ^ (Cε β) * (L / β) ^ 2) by ring,
          show L ^ (Cε β) * L ^ 4 = L ^ (Cε β) * (L * L * L ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul hLC hLC hL0.le hLC0) hLβ2 (by positivity) (by positivity)) hLC0
      calc N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4 = N ^ (-(β / 2)) * (L ^ (Cε β) * L ^ 4) := by ring
        _ ≤ N ^ (-(β / 2)) * ((L ^ (Cε β)) ^ 3 * (L / β) ^ 2) := mul_le_mul_of_nonneg_left e1 hN0
        _ = N ^ (-(β / 2)) * (L ^ (Cε β)) ^ 3 * (L / β) ^ 2 := by ring
    have hε : T.epsJ Cε 1 = N ^ (-(3 * β / 2)) * L ^ (Cε β) := by
      unfold TowerData.epsJ TowerData.gaugeJ; rw [ite_eq_right one_ne_zero, hNk,
          ← hp, ← hβdef, ← hLdef]
    have hε0 : 0 ≤ T.epsJ Cε 1 := by rw [hε]; positivity
    have hF0eq : T.frakA 0 = κ * T.base.A0 := by unfold TowerData.frakA; rw [hA0]
    have hF0ge : (1e5 : ℝ) ≤ T.frakA 0 := by rw [hF0eq]; exact hSR.S7_base
    have hF0pos : 0 < T.frakA 0 := by linarith
    have hsq : Real.sqrt (κ * T.base.A0) ≤ L := by
      have h := hD.basesmall.2.2; rwa [hNk, ← hLdef] at h
    have hF0L : T.frakA 0 ≤ L ^ 2 := by
      rw [hF0eq]
      have h0 : 0 ≤ κ * T.base.A0 := by nlinarith [T.base.A0_ge]
      calc κ * T.base.A0 = Real.sqrt (κ * T.base.A0) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ L ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    have hκL : κ ≤ L ^ 2 := by
      have h1 : κ ≤ κ * T.base.A0 := le_mul_of_one_le_right hκ.le T.base.A0_ge
      rw [← hF0eq] at h1
      exact h1.trans hF0L
    set θ : ℝ := 0.45 / Real.sqrt 2 with hθ
    have hθlo : (0.318 : ℝ) ≤ θ := by
      have hs : Real.sqrt 2 ≤ 1.4143 := by
        rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      rw [hθ, le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; nlinarith
    have hθpos : 0 < θ := by linarith
    have hst1 : T.steerSched 1 = θ := by rfl
    have hsched := hSR.sched 1 le_rfl le_rfl
    have haPrev : p.aPrev = T.frakA 0 := by grind
    have hsteer : p.steer = θ := by rw [hp, hsched.1, hst1]
    have hψ : p.psi0 = θ * T.frakA 0 ^ (-(1 / 3 : ℝ)) := by
      unfold LayerParams.psi0; rw [hsteer, haPrev]
    have hψ₀pos : 0 < p.psi0 := by rw [hψ]; exact mul_pos hθpos (Real.rpow_pos_of_pos hF0pos _)
    have hinvψ : 1 / p.psi0 ≤ L ^ 2 / θ := by
      rw [hψ, div_le_div_iff₀ (mul_pos hθpos (Real.rpow_pos_of_pos hF0pos _)) hθpos]
      have h13 : T.frakA 0 ^ (1 / 3 : ℝ) ≤ L ^ 2 := by
        calc T.frakA 0 ^ (1 / 3 : ℝ) ≤ T.frakA 0 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = T.frakA 0 := Real.rpow_one _
          _ ≤ L ^ 2 := hF0L
      have hcancel : T.frakA 0 ^ (-(1 / 3 : ℝ)) * T.frakA 0 ^ (1 / 3 : ℝ) = 1 := by cas
      calc 1 * θ =
            θ * (T.frakA 0 ^ (-(1 / 3 : ℝ)) * T.frakA 0 ^ (1 / 3 : ℝ)) := by rw [hcancel]; ring
        _ = T.frakA 0 ^ (1 / 3 : ℝ) * (θ * T.frakA 0 ^ (-(1 / 3 : ℝ))) := by ring
        _ ≤ L ^ 2 * (θ * T.frakA 0 ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_right h13 (mul_pos hθpos (Real.rpow_pos_of_pos hF0pos _)).le
    obtain ⟨c, hsr, -⟩ := hD.self
    have hlam : p.Λ = Real.log (T.growth 1 (T.t 1)) := by
      have h := hsr.lam; rw [show (1 : ℕ) - 1 + 1 = 1 from rfl, ← hp] at h; exact h
    have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ (β - 1) := by
      unfold LayerParams.thetaSeed
      rw [← hNdef, ← hm0r, show Real.exp p.Λ = N ^ (m0r + β) by
        rw [hNdef]; unfold LayerParams.N; rw [← Real.exp_mul, ← hβdef, ← hm0r]; congr 1; field_simp,
            ← Real.rpow_add hNpos]
      congr 1; ring
    have hramp : T.ramp 1 (T.t 1) = 1 := by
      unfold TowerData.ramp
      apply Pr.hw.one
      have hre := hSR.ramp_end 1 le_rfl le_rfl
      rw [Nat.sub_self] at hre ⊢
      have hNk0 : 0 < T.N 0 := by simp [TowerData.N, T.base.N0_pos]
      have : (T.N 0)⁻¹ ≤ T.t 1 - T.tIn 1 := by linarith
      calc (1 : ℝ) = T.N 0 * (T.N 0)⁻¹ := by field_simp
        _ ≤ T.N 0 * (T.t 1 - T.tIn 1) := mul_le_mul_of_nonneg_left this hNk0.le
    have hTheta : |T.Theta 1 (T.t 1)| ≤ N ^ (β - 1) := by
      unfold TowerData.Theta
      have hseedpos : 0 < p.thetaSeed := by
        unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos
            (by unfold LayerParams.N; exact Real.exp_pos _) _
      rw [ite_eq_right one_ne_zero, hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg, abs_one,
          one_mul, abs_mul, ← hp,
        abs_of_pos hseedpos, ← hexpΛ]
      refine mul_le_mul_of_nonneg_left ?_ hseedpos.le
      rcases eq_or_ne (T.growth 1 (T.t 1)) 0 with hz | hz
      · rw [hz, abs_zero]; exact (Real.exp_pos _).le
      · rw [hlam, Real.exp_log_eq_abs hz]
    have hxiN : ‖T.xiN 1 (T.t 1)‖ ≤ 5.7 / p.psi0 := by
      have hW := (hSR.W3_stretch 1 le_rfl le_rfl).2
      rw [le_div_iff₀ hψ₀pos]; unfold TowerData.psi0 at hW; rw [← hp] at hW; linarith
    have hAnew : T.Aflat 1 ≤ 5.7 * N ^ β / p.psi0 := by
      unfold TowerData.Aflat TowerData.Agrad TowerData.xi
      rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos]
      calc |T.Theta 1 (T.t 1)| * (N * ‖T.xiN 1 (T.t 1)‖)
          ≤ N ^ (β - 1) * (N * (5.7 / p.psi0)) :=
            mul_le_mul hTheta (mul_le_mul_of_nonneg_left hxiN hNpos.le) (by positivity)
              (Real.rpow_nonneg hNpos.le _)
        _ = 5.7 * (N ^ (β - 1) * N ^ (1 : ℝ)) / p.psi0 := by rw [Real.rpow_one]; ring
        _ = 5.7 * N ^ β / p.psi0 := by rw [← Real.rpow_add hNpos, show β - 1 + 1 = β by ring]
    have hF1 : T.frakA 1 ≤ 5.7 / θ * N ^ β * L ^ 4 := by
      unfold TowerData.frakA
      have h1 : T.Aflat 1 ≤ 5.7 * N ^ β * (L ^ 2 / θ) := by
        calc T.Aflat 1 ≤ 5.7 * N ^ β / p.psi0 := hAnew
          _ = 5.7 * N ^ β * (1 / p.psi0) := by ring
          _ ≤ 5.7 * N ^ β * (L ^ 2 / θ) := mul_le_mul_of_nonneg_left hinvψ (by positivity)
      calc κ * T.Aflat 1 ≤ L ^ 2 * (5.7 * N ^ β * (L ^ 2 / θ)) :=
            mul_le_mul hκL h1 (hSR.Aflat_pos 1 le_rfl).le (by positivity)
        _ = 5.7 / θ * N ^ β * L ^ 4 := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
    have hFpos : 0 < T.frakA 1 := hfrakApos 1 le_rfl
    have hFge1 : 1 ≤ T.frakA 1 := hfrakA1 1 le_rfl
    have hσ : T.sigmaFlat 1 = T.frakA 1 ^ (1 / 2 : ℝ) := by
      unfold TowerData.sigmaFlat TowerData.frakA; rw [Real.sqrt_eq_rpow]
    have hς : T.varsigma 1 = 1.09 * T.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.frakA 1 ^
        (-(1 / 6 : ℝ)) := by
      rfl
    have hψS : T.psi0Sched (1 + 1) = θ * T.frakA 1 ^ (-(1 / 3 : ℝ)) := by rfl
    rw [hσ, hς, hψS]
    have hF3pos : 0 < T.frakA 1 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hFpos _
    rw [Real.rpow_neg hFpos.le (1 / 3 : ℝ),
        show 1e-3 * (Real.exp (-0.05) * (θ * (T.frakA 1 ^ (1 / 3 : ℝ))⁻¹)) =
      1e-3 * Real.exp (-0.05) * θ / T.frakA 1 ^ (1 / 3 : ℝ) by rw [div_eq_mul_inv]; ring,
        le_div_iff₀ hF3pos]
    have h56 : T.frakA 1 ^ (1 / 2 : ℝ) * T.frakA 1 ^ (1 / 3 : ℝ) ≤ T.frakA 1 := by
      rw [← Real.rpow_add hFpos]
      calc T.frakA 1 ^ (1 / 2 + 1 / 3 : ℝ) ≤ T.frakA 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hFge1 (by norm_num)
        _ = T.frakA 1 := Real.rpow_one _
    have hF0m : T.frakA 0 ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hF1m : T.frakA 1 ^ (-(1 / 6 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hFge1 (by norm_num)
    have hθinv : θ⁻¹ ≤ 1 / 0.318 := by rw [one_div]; exact inv_anti₀ (by norm_num) hθlo
    have hbr : 1.09 * T.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.frakA 1 ^
        (-(1 / 6 : ℝ)) ≤ 13.04 := by
      have h1 : 1.09 * T.frakA 0 ^ (-(1 / 2 : ℝ)) ≤ 1.09 :=
        mul_le_of_le_one_right (by norm_num) hF0m
      have h2 : 3.8 * θ⁻¹ * T.frakA 1 ^ (-(1 / 6 : ℝ)) ≤ 3.8 * (1 / 0.318) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hθinv (by norm_num)) hF1m
          (Real.rpow_nonneg hFpos.le _) (by positivity)
      norm_num at h2; linarith
    have hbr0 : 0 ≤ 1.09 * T.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.frakA 1 ^ (-(1 / 6 : ℝ)) := by
      positivity
    have hεF : T.epsJ Cε 1 * T.frakA 1 ≤ 5.7 / θ * 1e-6 := by
      calc T.epsJ Cε 1 * T.frakA 1 ≤
            T.epsJ Cε 1 * (5.7 / θ * N ^ β * L ^ 4) := mul_le_mul_of_nonneg_left hF1 hε0
        _ = 5.7 / θ * ((N ^ (-(3 * β / 2)) * N ^ β) * L ^ (Cε β) * L ^ 4) := by rw [hε]; ring
        _ = 5.7 / θ * (N ^ (-(β / 2)) * L ^ (Cε β) * L ^ 4) := by
            rw [← Real.rpow_add hNpos]; congr 2; congr 2; ring
        _ ≤ 5.7 / θ * 1e-6 := mul_le_mul_of_nonneg_left hroom (by positivity)
    have hcθ : 5.7 / θ ≤ 5.7 / 0.318 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hθlo
    calc T.epsJ Cε 1 * T.frakA 1 ^ (1 / 2 : ℝ) *
          (1.09 * T.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.frakA 1 ^ (-(1 / 6 : ℝ))) *
            T.frakA 1 ^ (1 / 3 : ℝ)
        = T.epsJ Cε 1 * (T.frakA 1 ^ (1 / 2 : ℝ) * T.frakA 1 ^ (1 / 3 : ℝ)) *
          (1.09 * T.frakA 0 ^ (-(1 / 2 : ℝ)) + 3.8 * θ⁻¹ * T.frakA 1 ^ (-(1 / 6 : ℝ))) := by ring
      _ ≤ T.epsJ Cε 1 * T.frakA 1 * 13.04 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h56 hε0) hbr hbr0 (by positivity)
      _ ≤ 5.7 / 0.318 * 1e-6 * 13.04 :=
          mul_le_mul_of_nonneg_right
            (hεF.trans (mul_le_mul_of_nonneg_right hcθ (by norm_num))) (by norm_num)
      _ ≤ 1e-3 * 0.95 * 0.318 := by norm_num
      _ ≤ 1e-3 * Real.exp (-0.05) * θ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hθlo (by norm_num) (by positivity)
  · obtain ⟨c, hsr, -⟩ := hD.self
    have hερ : T.epsJ Cε k * T.rho k ≤ 1.2e-15 := by
      have hS' : T.State Cg (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]; exact ⟨hSR, hPDE⟩
      have hN1 : NthrAbs (T.P (k - 1 + 1)).β (Cε (T.P (k - 1 + 1)).β) ≤ T.N (k - 1 + 1) := by grind
      have hsched : (T.P (k - 1 + 1)).steer = T.steerSched (k - 1 + 1) := by
        rw [Nat.sub_add_cancel hk]; exact (hSR.sched k hk le_rfl).1
      have h := lever_cross_budget_aux_rho Cg Cε T (k - 1) (by omega) hS' hN1 hsr.lam hsched
      rwa [Nat.sub_add_cancel hk] at h
    have hF : 0 < T.frakA k := hfrakApos k le_rfl
    have hF' : 0 < T.frakA (k - 1) := hfrakApos (k - 1) (by omega)
    have hρ : 0 < T.rho k := lt_of_lt_of_le (by norm_num) (hSR.S7_rho k hk le_rfl)
    set r : ℝ := T.rho k ^ (1 / 2 : ℝ) with hr
    have hr0 : 0 < r := Real.rpow_pos_of_pos hρ _
    have hrne : r ≠ 0 := hr0.ne'
    have hr2 : r ^ 2 = T.rho k := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; norm_num
    have hrinv : T.rho k ^ (-(1 / 2 : ℝ)) = r⁻¹ := by rw [hr, Real.rpow_neg hρ.le]
    have hρF : T.rho k = T.frakA k / T.frakA (k - 1) := by
      unfold TowerData.rho TowerData.frakA
      rw [mul_div_mul_left _ _ hκ.ne']
    have hrF : T.frakA k ^ (1 / 2 : ℝ) * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) = r := by
      rw [hr, hρF, Real.div_rpow hF.le hF'.le, Real.rpow_neg hF'.le, ← div_eq_mul_inv]
    have hF13 : T.frakA k ^ (1 / 2 : ℝ) * T.frakA k ^ (-(1 / 6 : ℝ)) = T.frakA k ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hF]; norm_num
    have hF0 : T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by cas
    have hF3ne : T.frakA k ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hF _).ne'
    have hσ : T.sigmaFlat k = T.frakA k ^ (1 / 2 : ℝ) := by
      unfold TowerData.sigmaFlat TowerData.frakA; rw [Real.sqrt_eq_rpow]
    have hθ : T.steerSched (k + 1) = 55.2 * T.frakA k ^ (1 / 3 : ℝ) * r⁻¹ := by
      unfold TowerData.steerSched Schedule.steerR
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hrinv]
    have hψS : T.psi0Sched (k + 1) = 55.2 * r⁻¹ := by
      unfold TowerData.psi0Sched; rw [hθ, Nat.add_sub_cancel]
      calc 55.2 * T.frakA k ^ (1 / 3 : ℝ) * r⁻¹ * T.frakA k ^ (-(1 / 3 : ℝ))
          = 55.2 * r⁻¹ * (T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (-(1 / 3 : ℝ))) := by ring
        _ = 55.2 * r⁻¹ := by rw [hF0, mul_one]
    have hθinv : (55.2 * T.frakA k ^ (1 / 3 : ℝ) * r⁻¹)⁻¹ * T.frakA k ^ (1 / 3 : ℝ) = r / 55.2 := by
      grind
    have hLHS : T.epsJ Cε k * T.sigmaFlat k * T.varsigma k =
        T.epsJ Cε k * r * (1.09 + 3.8 / 55.2) := by
      unfold TowerData.varsigma
      rw [hσ, hθ]
      calc T.epsJ Cε k * T.frakA k ^ (1 / 2 : ℝ) *
            (1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
              3.8 * (55.2 * T.frakA k ^ (1 / 3 : ℝ) * r⁻¹)⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ)))
          = T.epsJ Cε k * (1.09 * (T.frakA k ^ (1 / 2 : ℝ) * T.frakA (k - 1) ^ (-(1 / 2 : ℝ))) +
              3.8 * ((55.2 * T.frakA k ^ (1 / 3 : ℝ) * r⁻¹)⁻¹ *
                (T.frakA k ^ (1 / 2 : ℝ) * T.frakA k ^ (-(1 / 6 : ℝ))))) := by
            ring
        _ = T.epsJ Cε k * (1.09 * r + 3.8 * (r / 55.2)) := by rw [hrF, hF13, hθinv]
        _ = T.epsJ Cε k * r * (1.09 + 3.8 / 55.2) := by ring
    rw [hLHS, hψS, show 1e-3 * (Real.exp (-0.05) * (55.2 * r⁻¹)) =
        1e-3 * Real.exp (-0.05) * 55.2 / r by
      rw [div_eq_mul_inv]; ring, le_div_iff₀ hr0]
    have e3 : T.epsJ Cε k * r * (1.09 + 3.8 / 55.2) * r =
        T.epsJ Cε k * T.rho k * (1.09 + 3.8 / 55.2) := by
      grind
    rw [e3]
    have h1 : T.epsJ Cε k * T.rho k * (1.09 + 3.8 / 55.2) ≤ 1.2e-15 * (1.09 + 3.8 / 55.2) :=
      mul_le_mul_of_nonneg_right hερ (by norm_num)
    nlinarith [hexp, h1]

end Tower
end BoussinesqBlowup
