/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.StageStep.NextStage.Bootstrap
import BoussinesqBlowup.StageStep.NextStage.LeverBudget
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.StageStep.NextStage.ChainStep
import CAS.CEGA

/-!
# The bootstrap over the ring stage

`theoremHR_bootstrap` runs the chain step by continuity induction from the parking time of the
parent to the end of the run, so that the records and the carried facts hold on the whole stage. The
induction starts from the carried facts at `t k` (`stageCarried_at_park_ring`,
`classFactsRing_at_park`) and the node bounds of the child at its insertion
(`lnodeGrow_at_insertion`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- In a reduced ring state, `ψ₀Sched(n + 1) ρ_n^(1/3) ≤ ψ₀Sched(n)`. -/
private theorem stageCarried_at_park_ring_aux_ratio {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ)
    (hS : T.StateRed Cg k) :
    ∀ n, 1 ≤ n → n + 1 ≤ k → T.pl.psi0Sched (n + 1) * T.pl.rho n ^ (1 / 3 : ℝ) ≤ T.pl.psi0Sched n :=
  Tower.psi0Sched_succ_mul_rho_le T.pl k hS.toStateCore

/-- In a ring state the planar increments of clock, gap and gradient are nonnegative. -/
private theorem stageCarried_at_park_ring_aux_nonneg {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr) (T : TowerData g κc Pr)
    (Cg : ℝ → ℝ) (k : ℕ) (hS : T.State pde Cg k) :
    ∀ k', 1 ≤ k' → k' ≤ k →
      (∀ m, m + 1 ≤ k → 0 ≤ T.pl.incrC m k' ∧ 0 ≤ T.pl.incrDelta m k') ∧
      (∀ m, m ≤ k → 0 ≤ T.pl.incrA m k') :=
  TowerEstimates.TowerData.incr_nonneg_of_stateCore T.pl k hS.1.toStateCore
    (fun k' h1 h2 ↦ ((schedule_sizes_ring pde T Cg k hS).2.2.2.2.2.2.2.2.2.2 k' h1 h2).1)

/-- In a ring state the finished layers have the core window bounds and gaps in
`[0.1734 ψ₀, 0.3111 ψ₀]` up to `t_k`. -/
private theorem stageCarried_at_park_ring_aux_core {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr) (T : TowerData g κc Pr)
    (Cg : ℝ → ℝ) (k : ℕ) (hS : T.State pde Cg k) :
    ∀ m, m + 1 ≤ k → T.pl.WindowsBcore m (T.pl.tIn m) (T.pl.t k) ∧
      ∀ u ∈ Icc (T.pl.t (m + 1)) (T.pl.t k), 0.1734 * T.pl.psi0 (m + 1) ≤ T.pl.delta m u ∧
        T.pl.delta m u ≤ 0.3111 * T.pl.psi0 (m + 1) := by
  intro m hm
  have hR := hS.1
  have hsz := schedule_sizes_ring pde T Cg k hS
  have hk : 1 ≤ k := by omega
  obtain ⟨hnnC, hnnA⟩ := stageCarried_at_park_ring_aux_nonneg pde T Cg k hS k hk le_rfl
  obtain ⟨_, -, -⟩ := Tower.stageCond_at_park_aux_exp
  have hψ : 0 < T.pl.psi0 (m + 1) ∧ T.pl.psi0 (m + 1) ≤ 0.0069 := by
    have := hsz.1 (m + 1) (by omega) hm; exact ⟨this.1, this.2.1⟩
  have hC : (1 + TowerData.ηrelR) * ∑ k' ∈ Finset.Ico (m + 1) k, T.pl.incrC m k' ≤
      0.003 * (1 + 1.1e-5) := by
    have h := hsz.2.2.2.2.1 m hm
    rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ k)] at h
    have := (hnnC m hm).1
    simp only [TowerData.ηrelR] at h ⊢; nlinarith
  have hAt : (1 + TowerData.ηrelR) * ∑ k' ∈ Finset.Ico m k, T.pl.incrA m k' ≤
      0.008 * (1 + 1.1e-5) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0
      have : ∀ k', T.pl.incrA 0 k' = 0 := fun k' ↦ by unfold Tower.TowerData.incrA; simp
      simp only [this, Finset.sum_const_zero, mul_zero]; norm_num
    · have h := hsz.2.2.2.2.2.1 m hm1 (by omega)
      rw [Finset.sum_Ico_succ_top (by omega : m ≤ k)] at h
      have := hnnA m (by omega)
      simp only [TowerData.ηrelR] at h ⊢; nlinarith
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) := by cega
  have hband : ∀ u ∈ Icc (T.pl.t (m + 1)) (T.pl.t k), 0.1734 * T.pl.psi0 (m + 1) ≤ T.pl.delta m u ∧
      T.pl.delta m u ≤ 0.3111 * T.pl.psi0 (m + 1) := by
    intro u hu
    have hland := hR.S3_land m (by omega)
    have hlow := hR.S3_lower m (by omega) u hu
    have hmono := hR.S3_mono m (by omega) u hu (T.pl.t (m + 1)) ⟨le_rfl, hu.1⟩
    constructor
    · have h1 : (0.175 * 0.99199 - 1e-4) * T.pl.psi0 (m + 1) ≤
          (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) - 1e-4) * T.pl.psi0 (m + 1) :=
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
    obtain ⟨a, b'⟩ := hband u ⟨htu, hu.2⟩
    constructor <;> nlinarith [hψ.1]
  · intro u hu v hv
    exact hR.S3_mono m (by omega) u ⟨hv.1.trans hv.2, hu.2⟩ v ⟨hv.1, hv.2⟩
  · intro u hu htu
    obtain ⟨hlo, hhi⟩ := hR.S4_grad m (by omega) u ⟨htu, hu.2⟩
    refine ⟨hlo, hhi.trans (Real.exp_le_exp.2 ?_)⟩
    have h' := hAt
    simp only [Tower.TowerData.ηabs, TowerData.ηrelR] at h' ⊢; linarith
  · intro u hu htu
    exact ((hS.2.abandoned m hm).tilt u ⟨htu, hu.2⟩).2
  · intro hm1 u hu v hv _
    exact (hS.2.L m hm1 (by omega)).deform v hv u hu

/-- At the parking time `t_k` the planar stage conditions hold for any tower that agrees with a ring
state through stage `k`. -/
private theorem stageCarried_at_park_ring_aux_cond {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr) (hloc : pde.IsLocal)
    (T T' : TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State pde Cg k) (hA : T.AgreesUpTo T' k) :
    Tower.StageCond T.pl T'.pl k (T.pl.t k) := by
  have hagree : T.pl.AgreesUpTo T'.pl k := hA.pl
  have hS' : T'.State pde Cg k := stateR_transport pde hloc Cg T T' k hA hS
  have hR := hS'.1
  have hsz := schedule_sizes_ring pde T' Cg k hS'
  have ht : ∀ j, j ≤ k → T.pl.t j = T'.pl.t j := fun j hj ↦ ((hagree.times j hj).1).symm
  have hcore := stageCarried_at_park_ring_aux_core pde T' Cg k hS'
  have hratio := stageCarried_at_park_ring_aux_ratio T' Cg k hR
  obtain ⟨-, -, e1044⟩ := Tower.stageCond_at_park_aux_exp
  have htmono : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  unfold Tower.StageCond
  rw [ht k le_rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨hcoreM, hbandM⟩ := hcore m (by omega)
    obtain ⟨-, hbandM1⟩ := hcore (m + 1) (by omega)
    refine ⟨hcoreM, fun u hu htu ↦ ?_⟩
    have ht12 : T'.pl.t (m + 1) ≤ T'.pl.t (m + 2) := htmono (m + 1) (m + 2) (by omega) hm
    obtain ⟨hδlo, -⟩ := hbandM u ⟨ht12.trans htu, hu.2⟩
    obtain ⟨hδ1lo, hδ1hi⟩ := hbandM1 u ⟨htu, hu.2⟩
    have hψ1 := hsz.1 (m + 1) (by omega) (by omega)
    have hψ2 := hsz.1 (m + 2) (by omega) hm
    have hρ13 : 0 ≤ T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) := Real.rpow_nonneg
      (div_pos (hR.Aflat_pos (m + 1) (by omega)) (hR.Aflat_pos _ (by omega))).le _
    have hkey : T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T'.pl.psi0 (m + 2) ≤
        1.044 * T'.pl.psi0 (m + 1) := by
      have h1 : T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T'.pl.psi0 (m + 2) ≤
          T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) * (Real.exp 4e-7 * T'.pl.psi0Sched (m + 2)) :=
        mul_le_mul_of_nonneg_left hψ2.2.2.2 hρ13
      have h2 : T'.pl.psi0Sched (m + 2) * T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) ≤
          T'.pl.psi0Sched (m + 1) :=
        hratio (m + 1) (by omega) hm
      have h3 : T'.pl.psi0Sched (m + 1) ≤ Real.exp 0.042 * T'.pl.psi0 (m + 1) := by
        have h := hψ1.2.2.1
        have hmul : Real.exp (-(0.042 : ℝ)) * Real.exp 0.042 = 1 := by rw [← Real.exp_add]; norm_num
        have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (0.042 : ℝ)).le
        calc T'.pl.psi0Sched (m + 1) = (Real.exp (-(0.042 : ℝ)) * Real.exp 0.042) *
              T'.pl.psi0Sched (m + 1) := by
              cas
          _ = Real.exp 0.042 * (Real.exp (-0.042) * T'.pl.psi0Sched (m + 1)) := by ring
          _ ≤ Real.exp 0.042 * T'.pl.psi0 (m + 1) := h'
      have h4 : Real.exp 4e-7 * (T'.pl.psi0Sched (m + 2) * T'.pl.rho (m + 1) ^ (1 / 3 : ℝ)) ≤
          Real.exp 4e-7 * (Real.exp 0.042 * T'.pl.psi0 (m + 1)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
      have h5 : Real.exp 4e-7 * (Real.exp 0.042 * T'.pl.psi0 (m + 1)) ≤
          1.044 * T'.pl.psi0 (m + 1) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right e1044 hψ1.1.le
      calc T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T'.pl.psi0 (m + 2)
          ≤ T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) * (Real.exp 4e-7 * T'.pl.psi0Sched (m + 2)) := h1
        _ = Real.exp 4e-7 * (T'.pl.psi0Sched (m + 2) * T'.pl.rho (m + 1) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ 1.044 * T'.pl.psi0 (m + 1) := h4.trans h5
    have hδ1pos : 0 < T'.pl.delta (m + 1) u := by nlinarith [hψ2.1]
    rw [le_div_iff₀ hδ1pos]
    nlinarith [hψ1.1, hψ2.1]
  · intro m hm
    exact (hcore m (by omega)).1
  · intro m hm1 hmk
    refine ⟨hS'.2.L m hm1 hmk, fun hm ↦ ?_⟩
    rw [ht (m + 1) hm]
    exact hS'.2.abandoned m hm
  · intro u hu
    have hu' : u = T'.pl.t k := le_antisymm hu.2 hu.1
    rw [hu', hR.S1_sign.2]
    have : 0 ≤ T.pl.sigmaFlat k := by unfold Tower.TowerData.sigmaFlat; positivity
    linarith
  · intro u hu
    have hu' : u = T'.pl.t k := le_antisymm hu.2 hu.1
    rw [hu', show T'.pl.Agrad k (T'.pl.t k) = T'.pl.Aflat k from rfl,
        div_self (hR.Aflat_pos k le_rfl).ne']
    exact ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by norm_num)⟩
  · intro u hu
    have hu' : u = T'.pl.t k := le_antisymm hu.2 hu.1
    have h0 : (0 : ℝ) ≤ T'.pl.t k := by rw [← hR.t_zero]; exact htmono 0 k (by omega) le_rfl
    have h := hR.S9_sup u ⟨by rw [hu']; exact h0, hu.2⟩
    refine h.trans ?_
    have hlast : 0 ≤ 2 * T'.pl.psi0Sched (k + 1) := by
      have := (hsz.2.1 (k + 1) (by omega) le_rfl).1; linarith
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hsame : ∑ j ∈ Finset.Icc 1 k,
        2 * (T'.pl.steerSched j * T'.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
        ∑ j ∈ Finset.Icc 1 k, 2 * T'.pl.psi0Sched j := rfl
    rw [hsame]
    linarith

/-- At the parking time `t_k` the carried bounds and the planar stage conditions hold for the
run. -/
theorem stageCarried_at_park_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hhalfExc : T'.gaugeL (excLetter En) 1 ≤ T'.gaugeL Cn 1 / 2)
    (hNe : Real.exp 1 ≤ (T'.pl.P (k + 1)).N) :
    StageCarried Cn T T' k (T.pl.t k) ∧ Tower.StageCond T.pl T'.pl k (T.pl.t k) := by
  have hk := hD.hk
  have hκ := hD.kpos
  have hloc := PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b
  obtain ⟨hA, -, -, hkt₁, ht0D, -, -, -, -, -, -, -, -, hdiffs, hkinR, -, -, -, hNK, -⟩ := hrun
  have hS := hD.state
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ hloc Cn T T' k hA hS
  have hSR := hS'.1
  obtain ⟨hsc, hsched, _, _, _, hsite, _, _, hkin, _, _, _⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hA.pl hk hS.1.t_zero hS.1.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have htIn : ∀ i, i ≤ k + 1 → T'.pl.tIn i = T.pl.tIn i := fun i hi ↦ (hsched i hi).2
  have hmonoT : ∀ a b', a ≤ b' → b' ≤ k → T.pl.t a ≤ T.pl.t b' := fun a b' hab hbk ↦
    (hS.1.t_mono.le_iff_le (by change a ≤ k; omega) (by change b' ≤ k; exact hbk)).2 hab
  have htk0 : 0 ≤ T.pl.t k := by have h := hmonoT 0 k (Nat.zero_le _) le_rfl; rwa [hS.1.t_zero] at h
  have htkpos : 0 < T.pl.t k := by
    have h := hS.1.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by change 0 ≤ k; omega) (show k ∈
        {i | i ≤ k} by change k ≤ k; exact le_rfl)
      (by omega : 0 < k)
    rwa [hS.1.t_zero] at h
  have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
    unfold Tower.TowerData.tIn; rw [Nat.add_sub_cancel, htk]
  have htInle : ∀ i, i ≤ k + 1 → T.pl.tIn i ≤ T.pl.t k := fun i hi ↦ by
    unfold Tower.TowerData.tIn; exact hmonoT (i - 1) k (by omega) le_rfl
  have hcond := stageCarried_at_park_ring_aux_cond _ hloc T T' Cn k hk hS hA
  have hsteer : |deriv T'.pl.ψ (T.pl.t k)| ≤ 1 := by
    have hd : DifferentiableAt ℝ T'.pl.ψ (T.pl.t k) := hdiffs.1
    have hmem : T.pl.t k ∈ Icc 0 (T'.pl.t k) := ⟨htkpos.le, by rw [htk]⟩
    have h := hSR.S9_vel (T.pl.t k) hmem
    rwa [hd.derivWithin (uniqueDiffOn_Icc (by rw [htk]; exact htkpos) _ hmem)] at h
  have hRid : ∀ m, 1 ≤ m → m ≤ k → T'.pl.Rhat m (T'.pl.tIn m) (T'.pl.tIn m) = 1 := by
    intro m hm hmk
    have hmem : T'.pl.tIn m ∈ Icc (T'.pl.tIn m) t₁ :=
      ⟨le_rfl, by rw [htIn m (by omega)]; exact (htInle m (by omega)).trans hkt₁⟩
    obtain ⟨-, -, hK⟩ := hkinR m hm (by omega)
    have h4 := hK _ hmem _ hmem
    rw [h4.2.2.2]; exact Ring.mul_inverse_cancel _ h4.2.2.1
  have hg1 : ∀ m, 1 ≤ m → m ≤ k → T'.pl.growth m (T'.pl.tIn m) = 1 := by
    intro m hm hmk
    unfold Tower.TowerData.growth; rw [hRid m hm hmk]; simp [e]
  have hamp : ∀ m, 1 ≤ m → m ≤ k → ∀ u ∈ Icc (T'.pl.tIn m) (T.pl.t k), 0 ≤ T'.pl.growth m u := by
    intro m hm hmk u hu
    obtain ⟨C, hC0, -, -, hH105⟩ := hS'.2.H1own m hm hmk
    have htin : T'.pl.tIn m ≤ T'.pl.t k := by rw [htIn m (by omega), htk]; exact htInle m (by omega)
    have h := hH105 (T'.pl.tIn m) ⟨le_rfl, htin⟩ u ⟨hu.1, by rw [htk]; exact hu.2⟩
    rw [hg1 m hm hmk, mul_one] at h
    have hn := norm_nonneg (T'.pl.Rhat m u (T'.pl.tIn m))
    nlinarith
  have hcarPl : BoussinesqBlowup.Tower.StageCarried Cn T.pl T'.pl k (T.pl.t k) := by
    refine ⟨hcond, hsteer, ?_, ?_, ?_, ?_⟩
    · intro m hm hmk C' hC0 _ _ hH105 s hs u hu
      have hsT : s ∈ Icc (T.pl.tIn m) (T.pl.t k) := by rw [← htIn m (by omega)]; exact hs
      have h := hH105 s hsT u hu
      rw [← (hkin m hmk s hs.2 u hu.2).2, ← (hsite m hmk s hs.2).2.2.2.2.2.2.2.2.1,
          ← (hsite m hmk u hu.2).2.2.2.2.2.2.2.2.1] at h
      have hg0 : 0 ≤ T'.pl.growth m u := hamp m hm hmk u ⟨hs.1.trans hu.1, hu.2⟩
      calc ‖T'.pl.Rhat m u s‖ * T'.pl.growth m s ≤ 1.05 * C' * T'.pl.growth m u := h
        _ ≤ 1.1 * C' * T'.pl.growth m u := by nlinarith only [hg0, hC0]
    · intro m hm hmk
      obtain ⟨hdef, hstr⟩ := hD.h2Park m hm hmk
      have hNm : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
      have hψm : T'.pl.psi0 m = T.pl.psi0 m := (hsc m hmk).2.2.2.2.2.2.2.2.1
      refine ⟨fun s hs u hu ↦ ?_, fun u hu ↦ ?_⟩
      · rw [htIn m (by omega)] at hs hu
        rw [(hkin m hmk s hs.2 u hu.2).1, hψm]
        exact hdef s hs u hu
      · rw [htIn m (by omega)] at hu
        rw [(hsite m hmk u hu.2).2.1, hNm, hψm]
        exact hstr u hu
    · intro m hm hmk u hu
      obtain rfl : u = T.pl.t k := le_antisymm hu.2 hu.1
      have htm : T.pl.t m ≤ T.pl.t k := hmonoT m k hmk le_rfl
      have ht' : T'.pl.t m = T.pl.t m := (hsc m hmk).1
      obtain ⟨h1, h2⟩ := hSR.S5_amp m hmk (T.pl.t k) ⟨by rw [ht']; exact htm, by rw [htk]⟩
      rw [ite_eq_right (by omega : m ≠ 0)] at h1 h2
      have hwb : ∀ x, 0 ≤ Pr.wb x := fun x ↦ by
        have hmono := monotone_of_deriv_nonneg (Pr.hw.smooth.differentiable (by simp)) (fun y ↦
            (Pr.hw.deriv_range y).1)
        have h := hmono (min_le_left x 0)
        rw [Pr.hw.zero _ (min_le_right x 0)] at h; exact h
      have hin : T'.pl.tIn m ≤ T'.pl.t m := by
        rw [htIn m (by omega), ht']; unfold Tower.TowerData.tIn; exact hmonoT _ _ (by omega) hmk
      have hgk :=
        hamp m hm hmk (T.pl.t k) ⟨by rw [htIn m (by omega)]; exact htInle m (by omega), le_rfl⟩
      have hgm := hamp m hm hmk (T'.pl.t m) ⟨hin, by rw [ht']; exact htm⟩
      have ee : ∀ w, T'.pl.Theta m w = (Tower.TowerData.sgnAmp * (T'.pl.P m).thetaSeed) *
          (T'.pl.ramp m w * T'.pl.growth m w) :=
        fun w ↦ by simp only [Tower.TowerData.Theta, ite_eq_right (show m ≠ 0 by omega)]; ring
      have hnonneg : 0 ≤ T'.pl.Theta m (T.pl.t k) / T'.pl.Theta m (T'.pl.t m) := by
        rw [ee, ee]
        rcases eq_or_ne (Tower.TowerData.sgnAmp * (T'.pl.P m).thetaSeed) 0 with h0 | h0
        · rw [h0, zero_mul, zero_div]
        · rw [mul_div_mul_left _ _ h0]
          exact div_nonneg (mul_nonneg (by unfold Tower.TowerData.ramp; exact hwb _) hgk)
            (mul_nonneg (by unfold Tower.TowerData.ramp; exact hwb _) hgm)
      have habs : |T'.pl.Theta m (T.pl.t k)| / |T'.pl.Theta m (T'.pl.t m)| =
          T'.pl.Theta m (T.pl.t k) / T'.pl.Theta m (T'.pl.t m) := by
        rw [← abs_div, abs_of_nonneg hnonneg]
      rw [habs] at h1 h2
      have hθ : T'.pl.N m ^ (-(1 : ℝ)) * T'.gaugeL Cn m ≤ 1e-9 := by
        have hP : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
        have hNm : T'.pl.N m = T.pl.N m := (hsc m hmk).2.2.2.1
        have hgg : T'.gaugeL Cn m = T.pl.gaugeJ Cn m := by
          unfold TowerData.gaugeL Tower.TowerData.gaugeJ Layer.LayerParams.gauge
          rw [hP, show (T.pl.P m).N = T.pl.N m by simp [Tower.TowerData.N, show m ≠ 0 by omega]]
        rw [hNm, hgg]; exact hD.absTheta m hm hmk
      have he1 : Real.exp (-2e-8) ≤
          Real.exp (-(1e-8 * (1 + 1.1e-5) + T'.pl.N m ^ (-(1 : ℝ)) * T'.gaugeL Cn m)) :=
        Real.exp_le_exp.2 (by linarith)
      have he2 : Real.exp (1e-8 * (1 + 1.1e-5) + T'.pl.N m ^ (-(1 : ℝ)) * T'.gaugeL Cn m) ≤
          Real.exp 2e-8 :=
        Real.exp_le_exp.2 (by linarith)
      exact ⟨he1.trans h1, h2.trans he2⟩
    · constructor
      · rw [min_eq_left ht0D.le, sub_self]
        exact div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      · intro h; exact absurd h (not_le.2 ht0D)
  refine ⟨⟨hcarPl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h ↦ absurd h (lt_irrefl _), fun h ↦
      absurd h (lt_irrefl _),
    fun h ↦ absurd h (lt_irrefl _)⟩, hcond⟩
  · intro m hm hmk
    have h := hS'.2.Lnode m hm hmk
    rwa [htk] at h
  · intro u hu
    rw [htIn1] at hu
    obtain rfl : u = T.pl.t k := le_antisymm hu.2 hu.1
    have hins := hNK.insert (k + 1) (by omega) le_rfl (by rw [htIn1]; exact hkt₁)
    rw [htIn1] at hins
    have h0 : T'.nodeRel (k + 1) (T.pl.t k) = 0 := by unfold TowerData.nodeRel; rw [hins, sub_self]
    rw [h0, norm_zero]
    have hN1 : 1 ≤ (T'.pl.P (k + 1)).N :=
      le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hNpos : 0 < T'.pl.N (k + 1) := lt_of_lt_of_le one_pos hN1
    have hg : 0 ≤ T'.gaugeL Cn (k + 1) := by
      unfold TowerData.gaugeL Layer.LayerParams.gauge
      exact Real.rpow_nonneg (Real.log_nonneg hN1) _
    exact mul_nonneg (Real.rpow_nonneg hNpos.le _) hg
  · intro m hm hmk1 hguard
    by_cases hmk : m ≤ k
    · have h := hS'.2.Ljets m hm hmk
      rwa [htk] at h
    · exfalso
      have hm' : m = k + 1 := by omega
      subst hm'
      rcases hguard with h | h
      · exact hmk h
      · rw [htIn1] at h; exact lt_irrefl _ h
  · have h := hS'.2.Lnode0
    rwa [htk] at h
  · intro u hu j hj
    have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
    rw [hP1] at hj
    obtain ⟨h1, h2, h3⟩ := hD.ljetsBase0 u hu j hj
    have hg1 : T'.gaugeL Cn 1 = T.gaugeL Cn 1 := by unfold TowerData.gaugeL; rw [hP1]
    have hxc : T'.xc u = T.xc u := hA.site _ hu.2
    have hxd : T'.xcDot u = T.xcDot u := by
      rcases lt_or_eq_of_le hu.2 with hlt | heq
      · unfold TowerData.xcDot nodeVel
        have hev : T'.xc =ᶠ[nhds u] T.xc :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun v hv ↦ hA.site v (le_of_lt hv)
        exact (hev.filter_mono nhdsWithin_le_nhds).derivWithin_eq hxc
      · rw [heq]; exact hA.site_deriv
    have hW : T'.Wlt 0 u = T.Wlt 0 u := by
      funext x
      simp only [TowerData.Wlt, Finset.range_zero, Finset.sum_empty, add_zero, TowerData.omStS, hxc,
        (hA.steer _ hu.2).2]
    have hG : T'.GamFlat 0 u = T.GamFlat 0 u := by
      funext x
      simp only [TowerData.GamFlat, Finset.range_zero, Finset.sum_empty, add_zero,
        TowerData.GamBarS, hxc, hA.gamBar]
    have hV : T'.Vtil 0 u = T.Vtil 0 u := by
      funext x
      simp only [TowerData.Vtil, TowerData.Vlt, Finset.range_zero, Finset.sum_empty, add_zero,
          TowerData.vStS, hxc,
        (hA.steer _ hu.2).1, hxd]
    rw [hg1, hW, hG, hV]
    exact ⟨h1, h2, h3⟩
  · have h := hSR.S7_dtot
    rwa [htk] at h
  · intro u hu
    rw [htk] at hu
    obtain rfl : u = T.pl.t k := le_antisymm hu.2 hu.1
    have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
    have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
    have hβ1 : T'.betaL 1 = T.betaL 1 := by unfold TowerData.betaL; rw [hP1]
    have hg1 : T'.gaugeL Cn 1 = T.gaugeL Cn 1 := by unfold TowerData.gaugeL; rw [hP1]
    have hxd : T'.xcDot (T.pl.t k) = T.xcDot (T.pl.t k) := hA.site_deriv
    have hgC1 : 0 < T'.gaugeL Cn 1 := by
      obtain ⟨C, hC0, hC2, -⟩ := hS'.2.H1own 1 le_rfl hk
      unfold TowerData.gaugeL; linarith
    have hNpos1 : 0 < T.pl.N 1 := by
      obtain ⟨R', -, -, Kc', hRH, -⟩ := (hS'.2.recipes 1 le_rfl hk).1
      have hNe1 : Real.exp 1 ≤ (T'.pl.P 1).N := hRH.gauge.N_ge
      rw [hP1] at hNe1
      rw [show T.pl.N 1 = (T.pl.P 1).N by simp [Tower.TowerData.N]]
      linarith [Real.exp_pos 1]
    have hgE1x : T'.gaugeL (excLetter En) 1 = T.gaugeL (excLetter En) 1 := by
      unfold TowerData.gaugeL; rw [hP1]
    have hlog1 : 1 ≤ Real.log (T.pl.P 1).N := by
      obtain ⟨R', -, -, Kc', hRH, -⟩ := (hS'.2.recipes 1 le_rfl hk).1
      have hNe1 : Real.exp 1 ≤ (T'.pl.P 1).N := hRH.gauge.N_ge
      rw [hP1] at hNe1
      rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hNe1)]; exact hNe1
    have hEn0 : 0 ≤ En (T.pl.P 1).β := by
      have hβ : 0 < (T.pl.P 1).β ∧ (T.pl.P 1).β ≤ 1 / 80 := ⟨(T.pl.P 1).β_pos, (T.pl.P 1).β_le⟩
      have h8 := hD.cg _ hβ.1 hβ.2
      have hcd := hD.cd _ hβ.1 hβ.2
      have : 0 < 8 / (T.pl.P 1).β := div_pos (by norm_num) hβ.1
      linarith [hcd.1, hcd.2]
    have hspE : T.gaugeL (speedLetter En) 1 ≤ T.gaugeL (excLetter En) 1 := by
      change (T.pl.P 1).gauge (speedLetter En (T.pl.P 1).β) ≤
          (T.pl.P 1).gauge (excLetter En (T.pl.P 1).β)
      unfold LayerParams.gauge speedLetter excLetter
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hsp0 : 0 ≤ T.gaugeL (speedLetter En) 1 := by
      change 0 ≤ (T.pl.P 1).gauge (speedLetter En (T.pl.P 1).β)
      unfold LayerParams.gauge; exact Real.rpow_nonneg (by linarith) _
    have hEC' : T.gaugeL (excLetter En) 1 ≤ T.gaugeL Cn 1 := by linarith
    have hsq : T.gaugeL (speedLetter En) 1 ^ 2 ≤ T.gaugeL Cn 1 ^ 2 :=
      pow_le_pow_left₀ hsp0 (hspE.trans hEC') 2
    rw [hxd, hN1, hβ1, hg1]
    have h := hD.siteSpeed (T.pl.t k) ⟨htk0, le_rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

/-- At the parking time `t_k` the class facts of the planar tower hold for a partial run from a ring
state. -/
theorem classFactsRing_at_park {g : RingGeom} {κc : ℝ} {Pr : Profiles} (pde : PDEIface g κc Pr)
    (hloc : pde.IsLocal) (Kop : KOp)
    (Cn : ℝ → ℝ) (T T' : TowerData g κc Pr) (k : ℕ) (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hk : 1 ≤ k) (hS : T.State pde Cn k)
    (hrun : T.IsPartialRun pde Kop T' k c βnext Λnext aPrevNext t₁) :
    TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) := by
  obtain ⟨hA, -, -, _, ht0D, -, -, -, -, -, -, -, -, hdiffs, -⟩ := hrun
  have hS' : T'.State pde Cn k := stateR_transport pde hloc Cn T T' k hA hS
  have hSR := hS'.1
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k
      hA.pl hS.1.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have htkpos : 0 < T.pl.t k := by
    have h := hS.1.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by change 0 ≤ k; omega) (show k ∈
        {i | i ≤ k} by change k ≤ k; exact le_rfl)
      (by omega : 0 < k)
    rwa [hS.1.t_zero] at h
  have hv0 : T'.pl.xiN k (T.pl.t k) ≠ 0 := by
    intro h0
    have h := (hSR.W3_stretch k hk le_rfl).1
    rw [htk, h0, norm_zero, mul_zero] at h; linarith
  obtain ⟨-, -, htilt0⟩ := TowerEstimates.tilt_geometry (T'.pl.xiN k (T.pl.t k)) hv0
  have hφ : Complex.arg (⟨T'.pl.xiN k (T.pl.t k) 0, T'.pl.xiN k (T.pl.t k) 1⟩ : ℂ) =
      Real.pi / 2 := by
    have h := hSR.S1_vertical
    unfold Tower.TowerData.phiAng Tower.TowerData.zc at h
    rw [htk] at h
    exact h
  have hτ0 : T'.pl.tauTilt k (T.pl.t k) = 0 := by
    unfold Tower.TowerData.tauTilt Tower.TowerData.zc
    rw [htilt0 (by rw [hφ]; linarith [Real.pi_pos]), hφ]; ring
  have hΩk : T'.pl.Omega k (T.pl.t k) = 0 := by have h := hSR.S1_sign.2; rwa [htk] at h
  have hsteer1 : |deriv T'.pl.ψ (T.pl.t k)| ≤ 1 := by
    have hd : DifferentiableAt ℝ T'.pl.ψ (T.pl.t k) := hdiffs.1
    have hmem : T.pl.t k ∈ Icc 0 (T'.pl.t k) := ⟨htkpos.le, by rw [htk]⟩
    have h := hSR.S9_vel (T.pl.t k) hmem
    rwa [hd.derivWithin (uniqueDiffOn_Icc (by rw [htk]; exact htkpos) _ hmem)] at h
  have hσ0 : ∀ i, 0 ≤ T'.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  refine ⟨fun t' ht' ↦ ?_, ⟨htk.le, fun h ↦ absurd h (not_le.2 ht0D)⟩, ?_, fun t' ht' ↦
      ?_, fun t' ht' ↦ ?_, ?_⟩
  · have ht'' : t' = T.pl.t k := le_antisymm ht'.2 (htk ▸ ht'.1)
    exact ⟨fun _ ↦ by rw [ht'']; exact hτ0, fun h ↦ absurd (h.trans ht'.2) (not_le.2 ht0D)⟩
  · rw [min_eq_left ht0D.le, htk, sub_self]; exact div_nonneg (by norm_num) (hσ0 _)
  · have ht'' : t' = T.pl.t k := le_antisymm ht'.2 (htk ▸ ht'.1)
    rw [ht'', hΩk]; exact ⟨le_rfl, by have := hσ0 k; positivity⟩
  · have ht'' : t' = T.pl.t k := le_antisymm ht'.2 (htk ▸ ht'.1)
    rw [ht'']; exact hsteer1
  · exact ⟨by rw [htk]; exact hdiffs.1, hdiffs.1⟩

/-- At its insertion time `tk`, which is before its landing time, the child layer satisfies
`LnodeGrow` on `[tk, tk]`: its node is the centre, and the clauses after landing are vacuous. -/
theorem lnodeGrow_at_insertion {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr)
    (Cx : ℝ → ℝ) (k : ℕ) (tk : ℝ)
    (htIn : T'.pl.tIn (k + 1) = tk) (hnext : tk < T'.pl.t (k + 1))
    (hins : T'.node (k + 1) tk = T'.xc tk)
    (hN1 : 1 ≤ (T'.pl.P (k + 1)).N) :
    T'.LnodeGrow Cx (k + 1) (T'.pl.tIn (k + 1)) tk := by
  have h0 : T'.nodeRel (k + 1) tk = 0 := by unfold TowerData.nodeRel; rw [hins, sub_self]
  refine ⟨fun _ h ↦ absurd h (not_le.2 hnext), fun _ h ↦ absurd h (not_le.2 hnext), fun _ h ↦
      absurd h (not_le.2 hnext), fun u hu ↦ ?_,
    fun h ↦ absurd h (not_le.2 hnext)⟩
  rw [htIn] at hu
  obtain rfl : u = tk := le_antisymm hu.2 hu.1
  rw [h0, norm_zero]
  have hNpos : 0 < T'.pl.N (k + 1) := lt_of_lt_of_le one_pos hN1
  have hg : 0 ≤ T'.gaugeL Cx (k + 1) := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg (Real.log_nonneg hN1) _
  exact mul_nonneg (Real.rpow_nonneg hNpos.le _) hg

/-- Clock arithmetic: `θ (κ A)^(-1/3) (κ A_f)^(1/2) ≤ e^(5·10⁻⁷) θ (κ A)^(1/6)` when
`A/A_f ≥ e^(-10⁻⁶)`. -/
private theorem theoremHR_bootstrap_aux_clock {κ θ A Af : ℝ} (hκ : 0 < κ)
    (hθ : 0 < θ) (hAf : 0 < Af)
    (hw1 : Real.exp (-(1e-6 : ℝ)) ≤ A / Af) :
    θ * (κ * A) ^ (-(1 / 3 : ℝ)) * (κ * Af) ^ (1 / 2 : ℝ) ≤
      Real.exp (5e-7) * (θ * (κ * A) ^ (1 / 6 : ℝ)) := by
  have hApos : 0 < A := by
    by_contra h; push Not at h
    have : A / Af ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hAf.le
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  have hκA : 0 < κ * A := mul_pos hκ hApos
  have hκAf : 0 < κ * Af := mul_pos hκ hAf
  have w1 : κ * Af ≤ Real.exp (1e-6) * (κ * A) := by
    have h := hw1
    rw [le_div_iff₀ hAf] at h
    have he : Real.exp (1e-6) * Real.exp (-(1e-6 : ℝ)) = 1 := by rw [← Real.exp_add]; norm_num
    have : Af ≤ Real.exp (1e-6) * A :=
      calc Af = Real.exp (1e-6) * (Real.exp (-(1e-6 : ℝ)) * Af) := by rw [← mul_assoc, he, one_mul]
        _ ≤ Real.exp (1e-6) * A := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    calc κ * Af ≤ κ * (Real.exp (1e-6) * A) := mul_le_mul_of_nonneg_left this hκ.le
      _ = Real.exp (1e-6) * (κ * A) := by ring
  have h1 : (κ * Af) ^ (1 / 2 : ℝ) ≤ (Real.exp (1e-6) * (κ * A)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hκAf.le w1 (by norm_num)
  have h2 : (Real.exp (1e-6) * (κ * A)) ^ (1 / 2 : ℝ) =
      Real.exp (5e-7) * (κ * A) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hκA.le, ← Real.exp_mul]; norm_num
  have h3 : (κ * A) ^ (-(1 / 3 : ℝ)) * (κ * A) ^ (1 / 2 : ℝ) = (κ * A) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hκA]; norm_num
  have hp : 0 ≤ θ * (κ * A) ^ (-(1 / 3 : ℝ)) := mul_nonneg hθ.le (Real.rpow_nonneg hκA.le _)
  calc θ * (κ * A) ^ (-(1 / 3 : ℝ)) * (κ * Af) ^ (1 / 2 : ℝ)
      ≤ θ * (κ * A) ^ (-(1 / 3 : ℝ)) * (Real.exp (5e-7) * (κ * A) ^ (1 / 2 : ℝ)) := by nlinarith
    _ = Real.exp (5e-7) * (θ * (κ * A) ^ (1 / 6 : ℝ)) := by rw [← h3]; ring

/-- The bootstrap over the ring stage: by continuity induction from the parking time `t_k`, the
stage records, carried bounds, stage window, buoyancy bound and gain clause hold on the whole run,
and the jet schedule `Abs10UpTo` holds. -/
theorem theoremHR_bootstrap (c : Tower.ControlMember Tower.flatScheme)
    (T' : TowerData g κc Pr) (ρ LO LI μB : ℝ)
    (hchain : ChainAtHyps K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc b T k βnext
      Λnext aPrevNext c T' (T'.pl.t (k + 1)) ρ LO LI μB)
    (htime : ChainAtTimeHyps Cn Cε k T' (T'.pl.t (k + 1)))
    (hrun : T.IsStageRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext) :
    (∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)),
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) ∧
      (∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), StageCarried Cn T T' k s) ∧
      (∀ s ∈ Icc (T.pl.t k) (T'.pl.t (k + 1)), T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
        TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
        (∃ (Cring : ℕ → ℝ) (εring : ℝ), RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b
          Kc k c βnext Λnext aPrevNext s Cn Cε Cring εring ∧
          ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
        StageExitRing T k T' s ∧
        (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
        (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s (T'.pl.t (k + 1))) ∧
        (T'.pl.manStart (k + 1) ≤ s →
          ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧ |T'.pl.realEps2 k s'| ≤
            0.0015 ∧ |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
            |T'.pl.realEta k s'| ≤ 1e-10) ∧
        (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
        (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
          0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
            T'.pl.growth (k + 1) u) ∧
        (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λnext) ∧
          StageWindowRing T k T' s ∧
          (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
            |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
            |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
        GwClause T T' k Λnext s) ∧
      Tower.Abs10UpTo (k + 1) (T'.pl.epsJ Cε) (fun j ↦ T'.pl.psi0 j) := by
  obtain ⟨hD, -, hprun, hB', hreg, hlam, -, -, -, -, -, -, -, -, -, hhalf, hhalfExc, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -,
    -⟩ := id hchain
  obtain ⟨hthrM, hlinH2R, hoffH2, hoffAng⟩ := id htime
  have hκ : 0 < κc := hD.kpos
  have hk1 : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  set t₁ := T'.pl.t (k + 1) with ht₁
  have hkms : T.pl.t k < T'.pl.manStart (k + 1) := hrun.tD_gt.1
  have hmst : T'.pl.manStart (k + 1) < t₁ := hrun.tD_gt.2
  have htk1 : T.pl.t k ≤ t₁ := (hkms.trans hmst).le
  have hpr := hprun
  have hAp := hpr.1.pl
  obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAp hSR.t_mono
  have htk' : T'.pl.t k = T.pl.t k := (hsc1 k le_rfl).1
  have ht00 : T.pl.t 0 = 0 := hSR.t_zero
  have hleT : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦
    hSR.t_mono.monotoneOn (by simp; omega) (by simpa using hj) hij
  have ht0 : 0 ≤ T.pl.t k := by rw [← ht00]; exact hleT 0 k (Nat.zero_le _) le_rfl
  have hAflat : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAf' : T'.pl.Aflat k = T.pl.Aflat k := (hsc1 k le_rfl).2.2.2.2.1
  have hσf' : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := (hsc1 k le_rfl).2.2.2.2.2.2.2.1
  have hsteerS : 0 < T.pl.steerSched (k + 1) := by
    have hA : ∀ m, m ≤ k → 0 < T.pl.Aflat m := hSR.Aflat_pos
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    split_ifs with h
    · positivity
    · have h1 : 0 < T.pl.frakA (k + 1 - 1) := by
        unfold Tower.TowerData.frakA; simp only [add_tsub_cancel_right]; exact mul_pos
            hκ (hA k le_rfl)
      have h2 : 0 < T.pl.rho (k + 1 - 1) := by
        unfold Tower.TowerData.rho; simp only [add_tsub_cancel_right]; exact div_pos (hA k le_rfl)
            (hA (k - 1) (Nat.sub_le k 1))
      exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h1 _)) (Real.rpow_pos_of_pos h2 _)
  obtain ⟨ψref, hinit, hψref, hexcur⟩ := hrun.manoeuvre
  have hϖne : T'.pl.varpiS k ≠ 0 :=
    Tower.isPartialRun_of_isStageRun_aux_varpi T'.pl k c.D ψref hinit hexcur
  have hψ0pos : 0 < T'.pl.psi0 (k + 1) := by
    change 0 < (T'.pl.P (k + 1)).psi0
    unfold LayerParams.psi0
    rw [hrun.sched.1]
    exact mul_pos hsteerS (Real.rpow_pos_of_pos (T'.pl.P (k + 1)).aPrev_pos _)
  have hϖpos : 0 < T'.pl.varpiS k := by
    have h0 : 0 ≤ T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; exact mul_nonneg hψ0pos.le (Real.sqrt_nonneg _)
    exact lt_of_le_of_ne h0 (Ne.symm hϖne)
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - T'.pl.manStart (k + 1)) := fun u ↦ by
    rfl
  obtain ⟨sv₀, σv₀, hsv, hβlt, heqx, -, -, hSD⟩ := hexcur
  have hx₀ : Evolution.Tower.Crossed T'.pl k sv₀ := ⟨hsv, hβlt, heqx⟩
  have hovAt : ∀ ts, ts ≤ t₁ → ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv →
      T'.pl.slow k ts ≤ sv + c.D + 1 / 20 := by
    intro ts hts sv hx
    rw [Evolution.Tower.crossed_unique T'.pl k hx hx₀]
    have h3 : T'.pl.slow k ts ≤ T'.pl.slow k t₁ := by cas
    rw [hSD] at h3; linarith
  have hE37 : ∀ ts ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Ico (T.pl.t k) ts,
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
      T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤
      Real.exp (5e-7) * 3.7 := by
    intro ts hts hrec hms
    rcases hms.lt_or_eq with hlt | heq
    swap
    · rw [heq, sub_self, zero_mul]; positivity
    set u := (T'.pl.manStart (k + 1) + ts) / 2 with hu
    have hu1 : T'.pl.manStart (k + 1) < u := by rw [hu]; linarith
    have hu2 : u < ts := by rw [hu]; linarith
    have hwin := Tower.stepFacts_suppliers_aux_sc_window (hrec u ⟨by linarith, hu2⟩).1
        (T'.pl.manStart (k + 1)) ⟨hkms.le, hu1.le⟩
    have hcl : T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k ≤ Real.exp (5e-7) * T'.pl.varpiS k := by
      have hA' := hwin.1
      rw [hAf'] at hA'
      have hApos : 0 < T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
        by_contra h; push Not at h
        have : T'.pl.Agrad k (T'.pl.manStart (k + 1)) / T.pl.Aflat k ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h hAflat.le
        linarith [Real.exp_pos (-(1e-6 : ℝ))]
      have hκA : 0 < κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := mul_pos hκ hApos
      have haP : (T'.pl.P (k + 1)).aPrev = κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
        rw [hrun.sched.2, hrun.aman]; rfl
      have hpsi : T'.pl.psi0 (k + 1) =
          T.pl.steerSched (k + 1) * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ^
          (-(1 / 3 : ℝ)) := by
        change (T'.pl.P (k + 1)).psi0 = _
        unfold LayerParams.psi0; rw [hrun.sched.1, haP]
      have hvarpi : T'.pl.varpiS k =
          T.pl.steerSched (k + 1) * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ^
          (1 / 6 : ℝ) := by
        unfold Tower.TowerData.varpiS
        rw [hpsi, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hκA]
        norm_num
      have hσ : T'.pl.sigmaFlat k = (κc * T.pl.Aflat k) ^ (1 / 2 : ℝ) := by
        rw [hσf']; unfold Tower.TowerData.sigmaFlat; rw [Real.sqrt_eq_rpow]
      rw [hpsi, hvarpi, hσ]
      exact theoremHR_bootstrap_aux_clock hκ hsteerS hAflat hA'
    have hD16 : c.D ≤ 1.60 := by have h := c.le; rw [Tower.flatScheme.Dhi_eq] at h; exact h
    have hslow_mono : ∀ a b', a ≤ b' → T'.pl.slow k a ≤ T'.pl.slow k b' := fun a b' hab ↦ by cas
    have hslow_smono : ∀ a b', a < b' → T'.pl.slow k a < T'.pl.slow k b' := fun a b' hab ↦ by cas
    have hcross : ∀ s, T'.pl.manStart (k + 1) ≤ s → s < ts → T'.pl.slow k s < sv₀ →
        T'.pl.slow k s ≤ 2.1 := by
      intro s hms' hs hsl
      have hdrv := (hrec s ⟨hkms.le.trans hms', hs⟩).2.1
      exact hdrv.2.1 hms' fun s' hs' ↦ hβlt s' ⟨hs'.1, hs'.2.trans_lt hsl⟩
    have hbud : T'.pl.slow k ts ≤ 3.7 := by
      by_cases hc : T'.pl.slow k ts ≤ sv₀
      · have h21 : T'.pl.slow k ts ≤ 2.1 :=
          Tower.theoremH_bootstrap_aux_slow_le T'.pl k hϖpos hlt fun s hms' hs ↦
            hcross s hms' hs ((hslow_smono _ _ hs).trans_le hc)
        linarith
      · push Not at hc
        set tx := T'.pl.ofSlow k sv₀ with htx
        have hslow_tx : T'.pl.slow k tx = sv₀ := by
          rw [hslow_eq, htx]; unfold Tower.TowerData.ofSlow
          rw [add_sub_cancel_left, mul_div_assoc', mul_div_cancel_left₀ _ hϖpos.ne']
        have hmtx : T'.pl.manStart (k + 1) < tx := by
          rw [htx]; unfold Tower.TowerData.ofSlow; have := div_pos hsv hϖpos; linarith
        have htxts : tx < ts := by
          by_contra hge; push Not at hge
          have := hslow_mono _ _ hge; rw [hslow_tx] at this; linarith
        have hsv21 : sv₀ ≤ 2.1 := by
          rw [← hslow_tx]
          refine Tower.theoremH_bootstrap_aux_slow_le T'.pl k hϖpos hmtx fun s hms' hs ↦
              hcross s hms' (hs.trans htxts) ?_
          rw [← hslow_tx]; exact hslow_smono _ _ hs
        have h1 : T'.pl.slow k ts ≤ T'.pl.slow k t₁ := hslow_mono _ _ hts.2
        rw [hSD] at h1
        linarith
    have hslow : T'.pl.slow k ts = T'.pl.varpiS k * (ts - T'.pl.manStart (k + 1)) := hslow_eq ts
    calc (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k)
        ≤ (ts - T'.pl.manStart (k + 1)) * (Real.exp (5e-7) * T'.pl.varpiS k) :=
          mul_le_mul_of_nonneg_left hcl (by linarith)
      _ = Real.exp (5e-7) * T'.pl.slow k ts := by rw [hslow]; ring
      _ ≤ Real.exp (5e-7) * 3.7 := mul_le_mul_of_nonneg_left hbud (Real.exp_pos _).le
  have hE38 : ∀ ts ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Ico (T.pl.t k) ts,
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s) →
      T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8 :=
    fun ts hts hrec hms ↦ (hE37 ts hts hrec hms).trans
      (by linarith [Tower.theoremH_bootstrap_aux_exp_small])
  have hpark0 := stageCarried_at_park_ring (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hpr)
      (hhalfExc := hhalfExc) (hNe := hlam.2.2.2.1)
  have hclassP : TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) :=
    classFactsRing_at_park _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) K Cn T T' k c βnext
      Λnext aPrevNext t₁ hk1 hD.state hpr
  have hLg : ∀ Cx : ℝ → ℝ, T'.LnodeGrow Cx (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) := fun Cx ↦ by
    refine lnodeGrow_at_insertion T' Cx k (T.pl.t k)
        (by change T'.pl.t (k + 1 - 1) = _; simpa using htk') ?_ ?_ ?_
    · exact hkms.trans hmst
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnk, -⟩ := id hpr
      have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by
        change T'.pl.t (k + 1 - 1) = _; simpa using htk'
      have := hnk.insert (k + 1) (by omega) le_rfl (by rw [htIn]; exact htk1)
      rwa [htIn] at this
    · have := hlam.2.2.2.1; have h1 := Real.add_one_le_exp (1 : ℝ); linarith
  have hpark : Tower.StageCond T.pl T'.pl k (T.pl.t k) ∧ StageCarried Cn T T' k (T.pl.t k) ∧
      TowerEstimates.TowerData.ClassFacts T'.pl k (T.pl.t k) ∧
      T'.LnodeGrow En (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) ∧
      T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) (T.pl.t k) :=
    ⟨hpark0.2, hpark0.1, hclassP, hLg En, hLg Cd⟩
  have hgpos : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 < T'.gaugeL Cn j := by
    intro j h1 hj
    have hNj : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
    have hNst : NStar (T'.pl.P j).β ≤ (T'.pl.P j).N := by
      rcases Nat.lt_or_ge j (k + 1) with hlt | hge
      · have hPe : T'.pl.P j = T.pl.P j := (hsc1 j (by omega)).2.2.1
        have hNjT : T.pl.N j = (T.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
        have := hD.thr j h1 (by omega)
        rw [hPe]; rwa [hNjT] at this
      · have hjk : j = k + 1 := by omega
        subst hjk; rw [hrun.beta]; exact hlam.1
    have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 := ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
    have he : Real.exp 1 ≤ (T'.pl.P j).N :=
      (Tower.nthrAbs_spec _ _ _ ((hD.nabs _ hβ.1).trans hNst) hβ.1 hβ.2).1
    have hlog : 0 < Real.log (T'.pl.P j).N := by
      have : 1 ≤ Real.log (T'.pl.P j).N := by
        rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he)]; exact he
      linarith
    change 0 < (T'.pl.P j).gauge (Cn (T'.pl.P j).β)
    unfold LayerParams.gauge; exact Real.rpow_pos_of_pos hlog _
  have hlinS : ∀ ts ∈ Icc (T.pl.t k) t₁,
      (1 ≤ k →
        ((ts - T'.pl.tIn 1) * (T'.epsJRing Cε 0 * T'.pl.sigmaFlat 0 +
            T'.gaugeL Cn 1 * (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) * T'.gaugeL Cn 1)) +
              DmuR Cn T' 1 ts) *
          (2 + 3 * ((ts - T'.pl.tIn 1) *
            (1 + 6.7 * T'.pl.sigmaFlat 0 + T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^
              (-2 + 2 * (T'.pl.P 1).β)) + 1e-7)) ≤ 2e-3) ∧
      ∀ m, 2 ≤ m → m ≤ k →
      ((ts - T'.pl.tIn m) * (T'.epsJRing Cε (m - 1) * T'.pl.sigmaFlat (m - 1) +
          (max (T'.gaugeL Cn (m - 1)) 0 *
            (T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) * max (T'.gaugeL Cn (m - 1)) 0) +
            T'.gaugeL Cn m * (T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) * T'.gaugeL Cn m))) +
              DmuR Cn T' m ts) *
        (2 + 3 * ((ts - T'.pl.tIn m) * (1 + 6.7 * T'.pl.sigmaFlat (m - 1) +
          T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β)) + 1e-7)) ≤ 2e-3 := by
    have hmonoL : ∀ ts ∈ Icc (T.pl.t k) t₁, ∀ m, 1 ≤ m → m ≤ k → ∀ A C : ℝ, 0 ≤ A → 0 ≤ C →
        ((t₁ - T'.pl.tIn m) * A + DmuR Cn T' m t₁) *
          (2 + 3 * ((t₁ - T'.pl.tIn m) * C + 1e-7)) ≤ 2e-3 →
        ((ts - T'.pl.tIn m) * A + DmuR Cn T' m ts) * (2 + 3 * ((ts - T'.pl.tIn m) * C + 1e-7)) ≤
          2e-3 := by
      intro ts hts m h1 hm A C hA hC h
      have hDe : DmuR Cn T' m ts = DmuR Cn T' m t₁ := rfl
      have hDmu : 0 ≤ DmuR Cn T' m ts := by
        have hr0 := g.r₀_pos
        have hN1 := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl 1
        have hNm := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (m - 1)
        unfold DmuR
        split_ifs with hm1
        · have := sq_nonneg (T'.gaugeL Cn 1); have := sq_nonneg (Real.log (T'.pl.N 1))
          have := (Real.rpow_pos_of_pos hN1 (-2 + 2 * T'.betaL 1)).le
          positivity
        · have hg := (hgpos (m - 1) (by omega) (by omega)).le
          have hs1 : 0 ≤ T'.pl.sigmaFlat (m - 1) := Real.sqrt_nonneg _
          have hs2 : 0 ≤ T'.pl.sigmaFlat (m - 2) := Real.sqrt_nonneg _
          have := (Real.rpow_pos_of_pos hNm (-2 + 2 * T'.betaL (m - 1))).le
          have : 0 ≤ 2.4 / T'.pl.sigmaFlat (m - 2) := div_nonneg (by norm_num) hs2
          positivity
      have hx0 : 0 ≤ ts - T'.pl.tIn m := by
        have : T'.pl.tIn m ≤ T.pl.t k := by
          change T'.pl.t (m - 1) ≤ T.pl.t k
          rw [(hsc1 (m - 1) (by omega)).1]
          exact hleT (m - 1) k (by omega) le_rfl
        linarith [hts.1]
      have hxx : ts - T'.pl.tIn m ≤ t₁ - T'.pl.tIn m := by linarith [hts.2]
      have m1 : (ts - T'.pl.tIn m) * A + DmuR Cn T' m ts ≤ (t₁ - T'.pl.tIn m) * A +
          DmuR Cn T' m t₁ := by
        rw [hDe]; have := mul_le_mul_of_nonneg_right hxx hA; linarith
      have m2 : 2 + 3 * ((ts - T'.pl.tIn m) * C + 1e-7) ≤
          2 + 3 * ((t₁ - T'.pl.tIn m) * C + 1e-7) := by
        have := mul_le_mul_of_nonneg_right hxx hC; linarith
      have p1 : 0 ≤ (ts - T'.pl.tIn m) * A + DmuR Cn T' m ts := by
        have := mul_nonneg hx0 hA; linarith
      exact (mul_le_mul m1 m2 (by have := mul_nonneg hx0 hC; linarith) (p1.trans m1)).trans h
    have hletters : ∀ m, 1 ≤ m → m ≤ k → 0 ≤ T'.epsJRing Cε (m - 1) ∧ 0 ≤ T'.gaugeL Cn m ∧
        0 ≤ T'.pl.N (m - 1) ^ (-2 + 2 * T'.betaL (m - 1)) ∧
        0 ≤ T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) := by
      intro m h1 hm
      have hP : 0 ≤ T'.gaugeL Cn m := (hgpos m h1 (by omega)).le
      have hε : 0 ≤ T'.epsJRing Cε (m - 1) := by
        have hgC : ∀ j, 1 ≤ j → j ≤ k + 1 → 0 ≤ T'.gaugeL Cε j := fun j hj1 hj ↦ by
          have hNj : T'.pl.N j = (T'.pl.P j).N := by simp [Tower.TowerData.N, show j ≠ 0 by omega]
          have hNst : NStar (T'.pl.P j).β ≤ (T'.pl.P j).N := by
            rcases Nat.lt_or_ge j (k + 1) with hlt | hge
            · have hPe : T'.pl.P j = T.pl.P j := (hsc1 j (by omega)).2.2.1
              have hNjT : T.pl.N j = (T.pl.P j).N := by
                simp [Tower.TowerData.N, show j ≠ 0 by omega]
              have := hD.thr j hj1 (by omega)
              rw [hPe]; rwa [hNjT] at this
            · have hjk : j = k + 1 := by omega
              subst hjk; rw [hrun.beta]; exact hlam.1
          have hβ : 0 < (T'.pl.P j).β ∧ (T'.pl.P j).β ≤ 1 / 80 :=
            ⟨(T'.pl.P j).β_pos, (T'.pl.P j).β_le⟩
          have he : Real.exp 1 ≤ (T'.pl.P j).N :=
            (Tower.nthrAbs_spec _ _ _ ((hD.nabs _ hβ.1).trans hNst) hβ.1 hβ.2).1
          have hlog : 0 < Real.log (T'.pl.P j).N := by
            have : 1 ≤ Real.log (T'.pl.P j).N := by
              rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) he)]; exact he
            linarith
          change 0 ≤ (T'.pl.P j).gauge (Cε (T'.pl.P j).β)
          unfold LayerParams.gauge; exact (Real.rpow_pos_of_pos hlog _).le
        unfold Tower.TowerData.epsJRing
        split_ifs with h0
        · exact mul_nonneg (Real.rpow_pos_of_pos
              (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl 1) _).le
              (hgC 1 le_rfl (by omega))
        · exact mul_nonneg (Real.rpow_pos_of_pos
              (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (m - 1)) _).le
              (hgC (m - 1) (by omega) (by omega))
      exact ⟨hε, hP,
          (Real.rpow_pos_of_pos (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl (m - 1)) _).le,
        (Real.rpow_pos_of_pos (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m) _).le⟩
    intro ts hts
    refine ⟨fun hk ↦ ?_, fun m h2 hm ↦ ?_⟩
    · obtain ⟨hε', hP, -, hN2⟩ := hletters 1 le_rfl hk
      have hε : 0 ≤ T'.epsJRing Cε 0 := by simpa using hε'
      have hσ0 : 0 ≤ T'.pl.sigmaFlat 0 := Real.sqrt_nonneg _
      refine hmonoL ts hts 1 le_rfl hk _ _ ?_ ?_ (hlinH2R.1 hk)
      · have := mul_nonneg hε hσ0; have := mul_nonneg hP (mul_nonneg hN2 hP); linarith
      · have := mul_nonneg (sq_nonneg (T'.gaugeL Cn 1)) hN2; linarith
    · obtain ⟨hε, hP, hN1, hN2⟩ := hletters m (by omega) hm
      have hσ0 : 0 ≤ T'.pl.sigmaFlat (m - 1) := Real.sqrt_nonneg _
      have hM : 0 ≤ max (T'.gaugeL Cn (m - 1)) 0 := le_max_right _ _
      refine hmonoL ts hts m (by omega) hm _ _ ?_ ?_ (hlinH2R.2 m h2 hm)
      · have := mul_nonneg hε hσ0; have := mul_nonneg hM (mul_nonneg hN1 hM); have :=
          mul_nonneg hP (mul_nonneg hN2 hP); linarith
      · have := mul_nonneg (sq_nonneg (T'.gaugeL Cn m)) hN2; linarith
  have hoffS : ∀ t ∈ Icc (T.pl.t k) t₁,
      (∀ m, 1 ≤ m → m ≤ k → T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) *
        (t - T'.pl.tIn m) ≤ 1e-5) ∧
      ((1 ≤ k → T'.gaugeL Cn 1 ^ 2 * T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) *
        (t - T'.pl.t 1) ≤ 5e-8 * T'.pl.psi0 1) ∧
        ∀ m, 1 ≤ m → m + 1 ≤ k → (T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) +
          T'.gaugeL Cn (m + 1) ^ 2 * T'.pl.N (m + 1) ^ (-2 + 2 * (T'.pl.P (m + 1)).β)) * (t -
            T'.pl.t (m + 1)) ≤ 5e-8 * T'.pl.psi0 (m + 1)) := by
    intro t ht
    have hNn : ∀ m, 0 ≤ T'.gaugeL Cn m ^ 2 * T'.pl.N m ^ (-2 + 2 * (T'.pl.P m).β) := fun m ↦
      mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos
        (TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m) _).le
    refine ⟨fun m h1 hm ↦ le_trans ?_ (hoffH2 m h1 hm), fun hk ↦ le_trans ?_ (hoffAng.1 hk),
        fun m h1 hm ↦ le_trans ?_ (hoffAng.2 m h1 hm)⟩
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (hNn m)
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (hNn 1)
    · exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (add_nonneg (hNn m) (hNn (m + 1)))
  set X := T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k with hX
  have both : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      (StageCarried Cn T T' k s ∧ GwClause T T' k Λnext s) := by
    refine Tower.theoremH_bootstrap_aux_induction (T.pl.t k) t₁
      (fun s ↦ StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        (StageCarried Cn T T' k s ∧ GwClause T T' k Λnext s)) ?_ ?_
    · intro t ht hw
      have h := theoremHR_chain_at (hchain := hchain)
        (htime := ⟨fun h ↦ hthrM (h.trans ht.2), hlinS t ht, fun m h1 hm ↦
          (hoffS t ht).1 m h1 hm, (hoffS t ht).2⟩)
        (c := c) (T' := T') (t₁ := t₁) (ts := t) (hts := ht)
          (helapsed := hE38 t ht (fun s hs ↦ (hw s hs).1)) (hov := hovAt t ht.2)
        (haman := fun _ ↦ hrun.aman) (hpark := hpark) (ρ := ρ) (LO := LO) (LI := LI) (μB := μB)
          (hweak := fun s hs ↦ (hw s hs).2)
      exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · intro t ht hw
      have htI : t ∈ Icc (T.pl.t k) t₁ := ⟨ht.1, ht.2.le⟩
      have hwI : ∀ s ∈ Ico (T.pl.t k) t,
          StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s :=
        fun s hs ↦ (hw s ⟨hs.1, hs.2.le⟩).1
      obtain ⟨ε, hε, hsc⟩ := (theoremHR_chain_at (hchain := hchain)
        (htime := ⟨fun h ↦ hthrM (h.trans htI.2), hlinS t htI, fun m h1 hm ↦
          (hoffS t htI).1 m h1 hm, (hoffS t htI).2⟩)
        (c := c) (T' := T') (t₁ := t₁) (ts := t) (hts := htI) (helapsed := hE38 t htI hwI)
          (hov := hovAt t htI.2) (haman := fun _ ↦ hrun.aman) (hpark := hpark)
        (ρ := ρ) (LO := LO) (LI := LI) (μB := μB)
          (hweak := fun s hs ↦ (hw s ⟨hs.1, hs.2.le⟩).2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      refine ⟨min ε (0.09 / (|X| + 1)),
          lt_min hε (div_pos (by norm_num) (by linarith [abs_nonneg X])), fun s hs hst₁ ↦ ?_⟩
      have hsε : s < t + ε := hs.2.trans_le (by linarith [min_le_left ε (0.09 / (|X| + 1))])
      have hsδ : s - t ≤ 0.09 / (|X| + 1) := by linarith [hs.2, min_le_right ε (0.09 / (|X| + 1))]
      have hsI : s ∈ Icc (T.pl.t k) t₁ := ⟨ht.1.trans hs.1, hst₁⟩
      have hel : T'.pl.manStart (k + 1) ≤ s → (s - T'.pl.manStart (k + 1)) * X ≤ 3.8 := by
        intro hms
        have h3 : (s - t) * |X| ≤ 0.09 := by
          have hX0 : 0 ≤ |X| := abs_nonneg X
          have hX1 : 0 < |X| + 1 := by linarith
          have h2' : (s - t) * |X| ≤ 0.09 / (|X| + 1) * |X| := mul_le_mul_of_nonneg_right hsδ hX0
          have h3' : 0.09 / (|X| + 1) * |X| ≤ 0.09 / (|X| + 1) * (|X| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos (by norm_num) hX1).le
          have h4 : 0.09 / (|X| + 1) * (|X| + 1) = 0.09 := div_mul_cancel₀ _ hX1.ne'
          linarith
        by_cases hmt : T'.pl.manStart (k + 1) ≤ t
        · have h := hE37 t htI hwI hmt
          have h1 : (s - t) * X ≤ (s - t) * |X| :=
            mul_le_mul_of_nonneg_left (le_abs_self X) (by linarith [hs.1])
          have : (s - T'.pl.manStart (k + 1)) * X = (t - T'.pl.manStart (k + 1)) * X +
              (s - t) * X := by ring
          rw [this]; linarith [Tower.theoremH_bootstrap_aux_exp_small]
        · push Not at hmt
          have h1 : (s - T'.pl.manStart (k + 1)) * X ≤ (s - T'.pl.manStart (k + 1)) * |X| :=
            mul_le_mul_of_nonneg_left (le_abs_self X) (by linarith)
          have h2 : (s - T'.pl.manStart (k + 1)) * |X| ≤ (s - t) * |X| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg X)
          linarith
      have hweak' : ∀ u ∈ Ico (T.pl.t k) s, StageCarried Cn T T' k u ∧ GwClause T T' k Λnext u := by
        intro u hu
        rcases le_or_gt u t with hut | hut
        · exact (hw u ⟨hu.1, hut⟩).2
        · exact hsc u ⟨hut.le, hu.2.trans hsε⟩ (hu.2.le.trans hst₁)
      have h := theoremHR_chain_at (hchain := hchain)
        (htime := ⟨fun h ↦ hthrM (h.trans hsI.2), hlinS s hsI, fun m h1 hm ↦
          (hoffS s hsI).1 m h1 hm, (hoffS s hsI).2⟩)
        (c := c) (T' := T') (t₁ := t₁) (ts := s) (hts := hsI) (helapsed := hel)
          (hov := hovAt s hsI.2) (haman := fun _ ↦ hrun.aman) (hpark := hpark) (ρ := ρ)
        (LO := LO) (LI := LI) (μB := μB) (hweak := hweak')
      exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have extras : ∀ s (hs : s ∈ Icc (T.pl.t k) t₁), T'.LnodeGrow Cd (k + 1) (T'.pl.tIn (k + 1)) s ∧
      TowerEstimates.TowerData.ClassFacts T'.pl k s ∧
      (∃ (Cring : ℕ → ℝ) (εring : ℝ), RInputsRing (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T T' b
        Kc k c βnext Λnext aPrevNext s Cn Cε Cring εring ∧
        ∀ m, 1 ≤ m → m ≤ k → 0 < Cring m ∧ 2 * Cring m ≤ (T'.pl.P m).gauge (Cn (T'.pl.P m).β)) ∧
      StageExitRing T k T' s ∧
      (∀ m, 1 ≤ m → m ≤ k → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).sizes T' Cn m s) ∧
      (T'.pl.manStart (k + 1) ≤ s → DressedManoeuvreRing T' k s t₁) ∧
      (T'.pl.manStart (k + 1) ≤ s → ∀ s' ∈ Icc 0 (T'.pl.slow k s), |T'.pl.realEps1 k s'| ≤ 0.0015 ∧
        |T'.pl.realEps2 k s'| ≤ 0.0015 ∧
        |T'.pl.realEps3 k s'| ≤ 0.0015 ∧ |T'.pl.realLam k s'| ≤ 3.2e-4 ∧
            |T'.pl.realEta k s'| ≤ 1e-10) ∧
      (T.pl.t k < s → (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cn k s) ∧
      (T'.pl.manStart (k + 1) ≤ s → ∀ u ∈ Icc (T'.pl.manStart (k + 1)) s,
        0 < T'.pl.growth (k + 1) u ∧ (1 - 0.47) * T'.pl.growth (k + 1) (T'.pl.manStart (k + 1)) ≤
            T'.pl.growth (k + 1) u) ∧
      (∀ u ∈ Icc (T.pl.t k) s, T'.pl.growth (k + 1) u ≤ Real.exp (1 / 2) * Real.exp Λnext) ∧
      StageWindowRing T k T' s ∧
      (T.pl.t k < s → ∀ t ∈ Icc (T.pl.t k) s,
            |(T'.nbg (k + 1) s).kappaC t / (κc * T'.conjFactor (k + 1) t) - 1| ≤ 1e-6 ∧
            |(T'.nbg (k + 1) s).kappaC t| ≤ 2 * κc) ∧
      GwClause T T' k Λnext s := by
    intro t ht
    have h := theoremHR_chain_at (hchain := hchain)
        (htime := ⟨fun h ↦ hthrM (h.trans ht.2), hlinS t ht, fun m h1 hm ↦
          (hoffS t ht).1 m h1 hm, (hoffS t ht).2⟩)
        (c := c) (T' := T') (t₁ := t₁) (ts := t) (hts := ht)
        (helapsed := hE38 t ht (fun s hs ↦ (both s ⟨hs.1, hs.2.le.trans ht.2⟩).1))
        (hov := hovAt t ht.2)
        (haman := fun _ ↦ hrun.aman) (hpark := hpark) (ρ := ρ) (LO := LO) (LI := LI) (μB := μB)
        (hweak := fun s hs ↦ (both s ⟨hs.1, hs.2.le.trans ht.2⟩).2)
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  refine ⟨fun s hs ↦ (both s hs).1, fun s hs ↦ (both s hs).2.1, extras, ?_⟩
  obtain ⟨-, hsc2, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hAp hSR.t_mono
  have hepsJ : ∀ j, j ≤ k → T'.pl.epsJ Cε j = T.pl.epsJ Cε j := by
    intro j hj
    obtain ⟨-, -, hP, hN, -⟩ := hsc1 j hj
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ
    rw [hP, hN]
  have hstate' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hpr.1 hD.state
  obtain ⟨hsz1, hsz2, -, hsz4, -⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T' Cn k hstate'
  have hcond := (both t₁ ⟨htk1, le_rfl⟩).1.1
  have hpin : ∀ j, j + 1 ≤ k + 1 → Real.exp (-0.05) * T.pl.psi0Sched (j + 1) ≤ T'.pl.psi0 (j + 1) ∧
      0 ≤ Real.exp (-0.05) * T.pl.psi0Sched (j + 1) := by
    intro j hj
    have hSched : T'.pl.psi0Sched (j + 1) = T.pl.psi0Sched (j + 1) := (hsc2 (j + 1) hj).2
    have hS0 : 0 ≤ T.pl.psi0Sched (j + 1) := by
      rw [← hSched]; exact (hsz2 (j + 1) (by omega) hj).1.le
    have hexp : Real.exp (-0.05) ≤ Real.exp (-0.042) := Real.exp_le_exp.2 (by norm_num)
    refine ⟨?_, mul_nonneg (Real.exp_pos _).le hS0⟩
    have hlow : Real.exp (-0.042) * T'.pl.psi0Sched (j + 1) ≤ T'.pl.psi0 (j + 1) := by
      rcases Nat.lt_or_ge (j + 1) (k + 1) with hlt | hge
      · exact (hsz1 (j + 1) (by omega) (by omega)).2.2.1
      · have hjk : j = k := by omega
        subst hjk
        have hwin := Tower.stepFacts_suppliers_aux_sc_window hcond (T'.pl.manStart (j + 1))
            ⟨hkms.le, hmst.le⟩
        have hAf : 0 < T'.pl.Aflat j := by rw [hAf']; exact hAflat
        have hst : (T'.pl.P (j + 1)).steer = T'.pl.steerSched (j + 1) := by
          rw [(hsc2 (j + 1) le_rfl).1]; exact hrun.sched.1
        have haP : (T'.pl.P (j + 1)).aPrev = T'.pl.frakAman j := by
          rw [hrun.sched.2]; exact hrun.aman
        have h1 : Real.exp (-(1e-6 : ℝ)) * T'.pl.frakA j ≤ T'.pl.frakAman j := by
          unfold Tower.TowerData.frakA Tower.TowerData.frakAman
          have := mul_le_mul_of_nonneg_left ((le_div_iff₀ hAf).1 hwin.1) hκ.le
          linarith
        have h2 : T'.pl.frakAman j ≤ Real.exp 0.123 * T'.pl.frakA j := by
          unfold Tower.TowerData.frakA Tower.TowerData.frakAman
          have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hAf).1 hwin.2) hκ.le
          linarith
        exact (hsz4 hst haP h1 h2).2.1
    rw [hSched] at hlow
    exact (mul_le_mul_of_nonneg_right hexp hS0).trans hlow
  obtain ⟨h0, h1, h2⟩ := Tower.abs10UpTo_of_sched T.pl Cε (k + 1) hD.abs10
  refine ⟨by rw [hepsJ 0 (Nat.zero_le _)]; exact h0, fun j hj ↦ ?_, ?_⟩
  · rw [hepsJ j (by omega)]
    obtain ⟨ha, hb⟩ := h1 j hj
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
    exact pow_le_pow_left₀ (hpin j hj).2 (hpin j hj).1 2
  · rw [Finset.sum_congr rfl fun j hj ↦ hepsJ j (by simp at hj; omega)]
    exact h2

end Chain
end Tower
end EulerBlowup.Ring
