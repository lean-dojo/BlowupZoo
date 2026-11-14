/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.TowerEstimates.TheoremR.Angles
import BoussinesqBlowup.Original.TowerEstimates.TheoremR.HypothesisH1
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.TheoremH.ChildGauge
import BoussinesqBlowup.Original.StageStep.TheoremH.LeverBudget
import CAS.CEGA

/-!
# The reduced state of the next stage

Assembles the reduced state `StateRed` of the next stage from its fields (`red_S1`, `red_S7`,
`red_S9`, `stateRed`), with the rows of the partial differential equation and the jet history it
needs (`statePDE`, `jetsHist`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The inputs of Theorem R at the landing time of the selected run. -/
private theorem StateNextInputs.rinputs {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ}
    {Kexp : ℕ} {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    ∃ C : ℕ → ℝ, TowerEstimates.TowerData.RInputs T T' k c βnext (T'.t (k + 1)) Cg Cε C := by
  have hmem : T'.t (k + 1) ∈ Icc (T.t k) (T'.t (k + 1) + ε) :=
    ⟨(H.run.tD_gt.1.trans H.run.tD_gt.2).le, le_add_of_nonneg_right H.ε_pos.le⟩
  obtain ⟨C, HR, -⟩ := rinputs_of_records NStar Cg Cε Nrow Kexp T k βnext H.hD c T'
      (T'.t (k + 1) + ε) H.overrun H.baseOK
    (T'.t (k + 1)) hmem (fun s hs ↦ H.records s ⟨hs.1, hs.2.trans hmem.2⟩) H.clsAt
  exact ⟨C, HR⟩

/-- The fields of `StateCore` at stage `k + 1` that come from the old state and the base: times,
manoeuvre starts, the base normalisation, the first ratio and the stirrer at rest. -/
private theorem StateNextInputs.red_core {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ}
    {Kexp : ℕ} {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    (1 ≤ k + 1) ∧
    (T'.t 0 = 0) ∧
    (StrictMonoOn T'.t {i | i ≤ (k + 1)}) ∧
    (∀ m, 1 ≤ m → m ≤ (k + 1) → T'.manStart m ∈ Ioo (T'.t (m - 1)) (T'.t m)) ∧
    (∀ m, m ≤ (k + 1) → 0 < T'.Aflat m) ∧
    (∀ m, m ≤ (k + 1) → T'.Theta m (T'.t m) ≠ 0) ∧
    (∀ m, 1 ≤ m → m ≤ (k + 1) → (T'.P m).steer = T'.steerSched m ∧
      (T'.P m).aPrev = κ * T'.Agrad (m - 1) (T'.manStart m)) ∧
    (∀ m, 1 ≤ m → m ≤ (k + 1) → T'.tIn m + (T'.N (m - 1))⁻¹ ≤ T'.t m) ∧
    (∀ j, 1 ≤ j → j + 1 ≤ (k + 1) → T'.t (j + 1) - T'.t j ≤ Real.exp 0.0022 * T'.varsigma j) ∧
    (T'.t 1 - T'.manStart 1 ≤ 3.8 / (T'.psi0 1 * Real.sqrt (κ * T'.base.A0))) ∧
    (∀ m, 1 ≤ m → m + 1 ≤ (k + 1) → T'.t (m + 1) - T'.manStart (m + 1) ≤
      3.8 / (T'.psi0 (m + 1) * T'.sigmaFlat m)) ∧
    (∀ i j, 1 ≤ i → i ≤ j → j ≤ (k + 1) →
      0 < (T'.P i).β ∧ (T'.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.P i).β = 2 ^ h * (T'.P j).β) ∧
    ((1e5 : ℝ) ≤ κ * T'.base.A0) ∧
    ((2.8e23 : ℝ) * (κ * T'.base.A0 / 1e5) ^ 2 ≤ T'.rho 1) ∧
    (T'.ψ 0 = 0 ∧ derivWithin T'.ψ (Icc 0 (T'.t (k + 1))) 0 = 0) := by
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have htimes : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (H.run.agrees.times i hi).1
  have htk : T'.t k = T.t k := htimes k le_rfl
  obtain ⟨hms1, hms2⟩ := H.run.tD_gt
  have hlt : T'.t k < T'.t (k + 1) := by rw [htk]; exact hms1.trans hms2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  obtain ⟨hW0, hW1, hW2, hW3, -, hW5, hW6, hW6'⟩ := H.W
  have hκ : 0 < κ := H.hD.kpos
  have hramp_end := H.ramp_next
  have hramp1 : T'.ramp (k + 1) (T'.t (k + 1)) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hN : 0 < T'.N (k + 1 - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T' _
    rw [Nat.add_sub_cancel] at hN ⊢
    have h1 : (T'.N k)⁻¹ ≤ T'.t (k + 1) - T'.tIn (k + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h1 hN.le
    rw [mul_inv_cancel₀ hN.ne'] at this
    exact this
  have hseed : 0 < (T'.P (k + 1)).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hΘ1 : T'.Theta (k + 1) (T'.t (k + 1)) ≠ 0 := by
    unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp
    rw [ite_eq_right (by omega), hramp1, one_mul]
    have := mul_pos hseed H.gain.1
    intro h0; linarith
  have hxi1 : T'.xi (k + 1) (T'.t (k + 1)) ≠ 0 := by
    have hN : 0 < T'.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T' _
    have hx : T'.xiN (k + 1) (T'.t (k + 1)) ≠ 0 := by
      intro h0; rw [h0, norm_zero, mul_zero] at hW3; linarith [hW3.1]
    unfold Tower.TowerData.xi; exact smul_ne_zero hN.ne' hx
  have hAf1 : 0 < T'.Aflat (k + 1) := by
    change 0 < T'.Agrad (k + 1) (T'.t (k + 1))
    unfold Tower.TowerData.Agrad
    exact mul_pos (abs_pos.2 hΘ1) (norm_pos_iff.2 hxi1)
  obtain ⟨-, hsteerS', hvarsig', -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees H.hD.state.1.t_mono
  have hsteerS : ∀ i, i ≤ k + 1 → T'.steerSched i = T.steerSched i := fun i hi ↦ (hsteerS' i hi).1
  have hvarsig : T'.varsigma k = T.varsigma k := hvarsig' k le_rfl
  have hsteer1 : 0 < T'.steerSched (k + 1) := by
    obtain ⟨fA, ρ', hG, -, -, hst⟩ :=
      TowerEstimates.TowerData.schedule_prefix T' k hSR.toStateCore
    rw [← hst (k + 1) le_rfl]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 _
  have hψ1 : 0 < T'.psi0 (k + 1) := by
    change 0 < (T'.P (k + 1)).psi0
    unfold LayerParams.psi0
    rw [H.run.sched.1, ← hsteerS (k + 1) le_rfl]
    exact mul_pos hsteer1 (Real.rpow_pos_of_pos (T'.P (k + 1)).aPrev_pos _)
  refine ⟨by omega, hSR.t_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSR.dur1, ?_, ?_,
      hSR.S7_base, hSR.S7_rho1, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_ofPred_eq] at ha hb
    rcases Nat.lt_or_ge b (k + 1) with hb' | hb'
    · exact hSR.t_mono (by simpa using (show a ≤ k by omega))
          (by simpa using (show b ≤ k by omega)) hab
    · have hb1 : b = k + 1 := by omega
      subst hb1
      exact lt_of_le_of_lt (hle a k (by omega) le_rfl) hlt
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.man_mem m hm (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1
      rw [Nat.add_sub_cancel, htk]
      exact ⟨hms1, hms2⟩
  · intro m hm
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.Aflat_pos m (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1; exact hAf1
  · intro m hm
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.Theta_ne m (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1; exact hΘ1
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.sched m hm (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1
      refine ⟨by rw [H.run.sched.1, hsteerS (k + 1) le_rfl], ?_⟩
      rw [H.run.sched.2]; unfold TowerData.frakAman; simp
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.ramp_end m hm (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1
      simpa using hramp_end
  · intro j hj hjk
    rcases Nat.lt_or_ge (j + 1) (k + 1) with hjk' | hjk'
    · exact hSR.lengths j hj (by omega)
    · have hj1 : j = k := by omega
      subst hj1
      have h5 := hW5
      rw [← hvarsig, ← htk] at h5
      have hc : (1 : ℝ) ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
      nlinarith
  · intro m hm hmk
    rcases Nat.lt_or_ge (m + 1) (k + 1) with hmk' | hmk'
    · exact hSR.man_dur m hm (by omega)
    · have hm1 : m = k := by omega
      subst hm1
      have h := H.clsAt.elapsed.2 hms2.le
      have hσ : 0 < T'.sigmaFlat m := Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos m le_rfl))
      rw [le_div_iff₀ (mul_pos hψ1 hσ)]
      linarith
  · intro i j hi hij hjk
    rcases Nat.lt_or_ge j (k + 1) with hjk' | hjk'
    · exact hSR.beta_dyadic i j hi hij (by omega)
    · have hj1 : j = k + 1 := by omega
      subst hj1
      have hβ1 : (T'.P (k + 1)).β = βnext := H.run.beta
      rcases Nat.lt_or_ge i (k + 1) with hik | hik
      · obtain ⟨hpos, hle80, h, hh⟩ := hSR.beta_dyadic i k hi (by omega) le_rfl
        refine ⟨hpos, hle80, ?_⟩
        have hPk : T'.P k = T.P k := (H.run.agrees.params k le_rfl).1
        rcases H.hD.beta with hb | hb
        · exact ⟨h, by rw [hh, hβ1, hb, hPk]⟩
        · refine ⟨h + 1, ?_⟩
          rw [hh, hβ1, hb, hPk, pow_succ]; ring
      · have hi1 : i = k + 1 := by omega
        subst hi1
        exact ⟨(T'.P (k + 1)).β_pos, (T'.P (k + 1)).β_le, 0, by simp⟩
  · refine ⟨hSR.S9_rest.1, ?_⟩
    have h0 := hSR.S9_rest.2
    have hpos : 0 < T'.t k := by
      have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
          (show k ∈ {i | i ≤ k} by simp) (by omega)
      rwa [hSR.t_zero] at this
    have hset : (Icc 0 (T'.t (k + 1)) : Set ℝ) =ᶠ[nhds (0 : ℝ)] (Icc 0 (T'.t k) : Set ℝ) := by
      have hm : Iio (T'.t k) ∈ nhds (0 : ℝ) := Iio_mem_nhds hpos
      filter_upwards [hm] with x hx
      simp only [Set.mem_Iio] at hx
      apply propext
      constructor
      · intro h; exact ⟨h.1, hx.le⟩
      · intro h; exact ⟨h.1, h.2.trans hlt.le⟩
    rw [derivWithin_congr_set hset]; exact h0

/-- The landed windows at stage `k + 1`: clocks in `[2.12, 2.42]`, the angles to the children, the
tilts, the stirrer angle and the base vorticity bounds. -/
private theorem StateNextInputs.red_windows {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ}
    {Kexp : ℕ} {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    (∀ m, m < (k + 1) → T'.clock m (T'.t (m + 1)) ∈ Icc (2.12 : ℝ) 2.42) ∧
    (∀ m, m < (k + 1) → ∀ t' ∈ Icc (T'.t (m + 1)) (T'.t (k + 1)),
      0 ≤ T'.clock m t' - T'.clock m (T'.t (m + 1)) ∧
      T'.clock m t' - T'.clock m (T'.t (m + 1)) ≤
      (1 + TowerData.ηrel) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T'.incrC m k') ∧
    (∀ m, m < (k + 1) →
      T'.delta m (T'.t (m + 1)) ∈ Icc (0.175 * T'.psi0 (m + 1)) (0.311 * T'.psi0 (m + 1))) ∧
    (∀ m, m < (k + 1) → ∀ t' ∈ Icc (T'.t (m + 1)) (T'.t (k + 1)),
      (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T'.psi0 (m + 1) ≤ T'.delta m t') ∧
    (∀ m, m < (k + 1) → ∀ t' ∈ Icc (T'.t (m + 1)) (T'.t (k + 1)), ∀ t'' ∈ Icc (T'.t (m + 1)) t',
      T'.delta m t' ≤ T'.delta m t'' + 1e-4 * T'.psi0 (m + 1)) ∧
    (∀ m, m ≤ (k + 1) → ∀ t' ∈ Icc (T'.t m) (T'.t (k + 1)),
      Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad m t' / T'.Aflat m ∧
      T'.Agrad m t' / T'.Aflat m ≤
        Real.exp ((1 + TowerData.ηrel) *
          (∑ k' ∈ Finset.Ico m (k + 1), T'.incrA m k') + TowerData.ηabs)) ∧
    (∀ m, m ≤ (k + 1) → ∀ t' ∈ Icc (T'.t m) (T'.t (k + 1)),
      Real.exp (-(1e-8 * (1 + 1e-5))) ≤ |T'.Theta m t'| / |T'.Theta m (T'.t m)| ∧
      |T'.Theta m t'| / |T'.Theta m (T'.t m)| ≤ Real.exp (1e-8 * (1 + 1e-5))) ∧
    (∀ m, 1 ≤ m → m ≤ (k + 1) →
      T'.strain m (T'.tIn m) (T'.t (k + 1)) ≤
      2.2 + 5.7 / T'.psi0 m + (1 + TowerData.ηrel) * ∑ k' ∈ Finset.Ico m (k + 1),
          T'.incrLambda m k') ∧
    (∀ m, 1 ≤ m → m ≤ (k + 1) → T'.psi0 m * ‖T'.xiN m (T'.t m)‖ ∈ Icc (3.2 : ℝ) 5.7) ∧
    (∀ m, 1 ≤ m → m ≤ (k + 1) → ∀ s ∈ Icc (T'.t m) (T'.t (k + 1)), ∀ u ∈ Icc s (T'.t (k + 1)),
      ‖T'.xi m s‖ ≤ Real.exp 1e-6 * ‖T'.xi m u‖) ∧
    (∀ m, m + 1 ≤ (k + 1) → ∀ t' ∈ Icc (T'.t m) (T'.t (m + 1)),
      (t' ≤ T'.manStart (m + 1) → T'.tauTilt m t' = 0) ∧
          (T'.manStart (m + 1) ≤ t' → |T'.tauTilt m t'| ≤ 1.35 * T'.psi0 (m + 1))) ∧
    (∀ t' ∈ Icc 0 (T'.t (k + 1)), |T'.ψ t'| ≤ 1 / 4 + ∑ j ∈ Finset.Icc 1 (k + 1),
          2 * (T'.steerSched j * T'.frakA (j - 1) ^ (-(1 / 3 : ℝ)))) ∧
    (∀ t' ∈ Icc 0 (T'.t (k + 1)), |T'.Om0 t'| ≤ 3.3 * Real.sqrt (κ * T'.base.A0)) := by
  obtain ⟨C, HR⟩ := H.rinputs
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have htimes : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (H.run.agrees.times i hi).1
  have htk : T'.t k = T.t k := htimes k le_rfl
  have hlt : T'.t k < T'.t (k + 1) := by rw [htk]; exact H.run.tD_gt.1.trans H.run.tD_gt.2
  have hle : ∀ i j, i ≤ j → j ≤ k → T'.t i ≤ T'.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (by simpa using hij.trans hjk) (by simpa using hjk) hij
  have hleK : ∀ i, i ≤ k → T'.t i ≤ T'.t (k + 1) := fun i hi ↦ (hle i k hi le_rfl).trans hlt.le
  have hη1 : (0 : ℝ) ≤ 1 + TowerData.ηrel := by unfold TowerData.ηrel; norm_num
  obtain ⟨hW0, hW1, hW2, hW3, -, -, hW6, hW6'⟩ := H.W
  have hψ1 : 0 ≤ T'.psi0 (k + 1) := by nlinarith [hW2.1, hW2.2]
  have hincrC : ∀ m, m + 1 ≤ k → 0 ≤ (1 + TowerData.ηrel) * T'.incrC m k := by
    intro m hm
    have h := (HR.torque m hm (T'.t k) ⟨le_rfl, hlt.le⟩).2.1
    simp only [sub_self] at h; exact h
  obtain ⟨-, -, -, -, hAfpos, hΘne, -, -, -, -, -, -, -, -, -⟩ := H.red_core
  have hAf1 : 0 < T'.Aflat (k + 1) := hAfpos (k + 1) le_rfl
  have hratio1 : T'.Agrad (k + 1) (T'.t (k + 1)) / T'.Aflat (k + 1) = 1 := div_self hAf1.ne'
  have hΘ1 := hΘne (k + 1) le_rfl
  have hψ0 : ∀ m, 1 ≤ m → m ≤ k → 0 < T'.psi0 m := fun m hm hmk ↦ (HR.prelim.1 m hm hmk).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rcases Nat.lt_or_ge m k with hmk | hmk
    · exact hSR.S2_land m hmk
    · have : m = k := by omega
      subst this; exact hW1
  · intro m hm t' ht'
    rcases Nat.lt_or_ge m k with hmk | hmk
    · rcases le_or_gt t' (T'.t k) with h1 | h1
      · obtain ⟨hlo, hhi⟩ := hSR.S2_incr m hmk t' ⟨ht'.1, h1⟩
        refine ⟨hlo, hhi.trans ?_⟩
        rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ k), mul_add]
        linarith [hincrC m (by omega)]
      · obtain ⟨-, hΔ, hland, -, -⟩ := HR.torque m (by omega) t' ⟨h1.le, ht'.2⟩
        obtain ⟨_, hhi0⟩ := hSR.S2_incr m hmk (T'.t k) ⟨hle (m + 1) k (by omega) le_rfl, le_rfl⟩
        refine ⟨by linarith, ?_⟩
        rw [Finset.sum_Ico_succ_top (by omega : m + 1 ≤ k), mul_add]
        linarith
    · have hm' : m = k := by omega
      subst hm'
      have ht1 : t' = T'.t (m + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      simp
  · intro m hm
    rcases Nat.lt_or_ge m k with hmk | hmk
    · exact hSR.S3_land m hmk
    · have : m = k := by omega
      subst this; exact hW2
  · intro m hm t' ht'
    rcases Nat.lt_or_ge m k with hmk | hmk
    · rcases le_or_gt t' (T'.t k) with h1 | h1
      · exact hSR.S3_lower m hmk t' ⟨ht'.1, h1⟩
      · exact (HR.angles.1 m (by omega) t' ⟨h1.le, ht'.2⟩).1
    · have hm' : m = k := by omega
      subst hm'
      have ht1 : t' = T'.t (m + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      have he : Real.exp (-(0.008 * (1 + 1e-5))) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      nlinarith [hW2.1, Real.exp_pos (-(0.008 * (1 + 1e-5)))]
  · intro m hm t' ht' t'' ht''
    rcases Nat.lt_or_ge m k with hmk | hmk
    · rcases le_or_gt t' (T'.t k) with h1 | h1
      · exact hSR.S3_mono m hmk t' ⟨ht'.1, h1⟩ t'' ht''
      · exact (HR.angles.1 m (by omega) t' ⟨h1.le, ht'.2⟩).2.2.2.1 t'' ht''
    · have hm' : m = k := by omega
      subst hm'
      have ht1 : t' = T'.t (m + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      have ht2 : t'' = T'.t (m + 1) := le_antisymm ht''.2 ht''.1
      subst ht2
      nlinarith
  · intro m hm t' ht'
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · have hmk' : m ≤ k := by omega
      rcases le_or_gt t' (T'.t k) with h1 | h1
      · obtain ⟨hlo, hhi⟩ := hSR.S4_grad m hmk' t' ⟨ht'.1, h1⟩
        refine ⟨hlo, hhi.trans (Real.exp_le_exp.2 ?_)⟩
        have hnn : 0 ≤ T'.incrA m k := by
          unfold Tower.TowerData.incrA
          split_ifs with h0
          · exact le_rfl
          · have hκ := HR.prelim_aux_kpos
            obtain ⟨fA, ρ', hG, -, -, hst⟩ :=
              TowerEstimates.TowerData.schedule_prefix T' k hSR.toStateCore
            have hsteer : 0 < T'.steer m := by
              change 0 < (T'.P m).steer
              rw [(hSR.sched m (by omega) hmk').1, ← hst m (by omega)]
              exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 m
            obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ :=
              TowerEstimates.TowerData.schedule_sizes T' k Cg hS'
            have hς := (hlast k hk le_rfl).1
            have hfr : 0 ≤ T'.frakA (m - 1) ^ (1 / 6 : ℝ) :=
              Real.rpow_nonneg (mul_pos hκ (hSR.Aflat_pos (m - 1) (by omega))).le _
            positivity
        rw [Finset.sum_Ico_succ_top hmk', mul_add]
        nlinarith
      · obtain ⟨hlo, -, hlog⟩ := (HR.orr m hmk').1 t' ⟨h1.le, ht'.2⟩
        have hpos : 0 < T'.Agrad m t' / T'.Aflat m := lt_of_lt_of_le (Real.exp_pos _) hlo
        refine ⟨le_trans (Real.exp_le_exp.2 (by norm_num)) hlo, ?_⟩
        rw [← Real.exp_log hpos]
        apply Real.exp_le_exp.2
        refine hlog.trans ?_
        unfold TowerData.ηabs; linarith
    · have hm' : m = k + 1 := by omega
      subst hm'
      have ht1 : t' = T'.t (k + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      rw [hratio1]
      refine ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp ?_⟩
      simp only [Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty, mul_zero, zero_add];
          unfold TowerData.ηabs; norm_num
  · intro m hm t' ht'
    rcases Nat.lt_or_ge m (k + 1) with hmk | hmk
    · exact (HR.feed m (by omega) t' ht').2
    · have hm' : m = k + 1 := by omega
      subst hm'
      have ht1 : t' = T'.t (k + 1) := le_antisymm ht'.2 ht'.1
      subst ht1
      rw [div_self (abs_ne_zero.2 hΘ1)]
      exact ⟨Real.exp_le_one_iff.2 (by norm_num), Real.one_le_exp (by norm_num)⟩
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · have hmk2 : m ≤ k := by omega
      obtain ⟨hcont, _, hstage, -⟩ := HR.strainH2_aux_strain m hm hmk2
      have hprefix := hSR.S6_strain m hm hmk2
      have htin : T'.tIn m ≤ T'.t k := hle (m - 1) k (by omega) (by omega)
      have hadd : T'.strain m (T'.tIn m) (T'.t (k + 1)) = T'.strain m (T'.tIn m) (T'.t k) +
          T'.strain m (T'.t k) (T'.t (k + 1)) := by
        unfold Tower.TowerData.strain
        rw [intervalIntegral.integral_add_adjacent_intervals]
        · exact (hcont.mono (Icc_subset_Icc_right hlt.le)).intervalIntegrable_of_Icc htin
        · exact (hcont.mono (Icc_subset_Icc_left htin)).intervalIntegrable_of_Icc hlt.le
      rw [hadd, Finset.sum_Ico_succ_top hmk2, mul_add]
      linarith
    · have hm' : m = k + 1 := by omega
      subst hm'
      have htin : T'.tIn (k + 1) = T.t k := by unfold Tower.TowerData.tIn; simpa using htk
      rw [htin]; simp only [Std.le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty,
          mul_zero, add_zero, ge_iff_le]
      exact H.strainOwn
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSR.W3_stretch m hm (by omega)
    · have hm' : m = k + 1 := by omega
      subst hm'; exact hW3
  · intro m hm hmk s hs u hu
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact ((HR.orr m (by omega)).2 s hs u hu).1
    · have hm' : m = k + 1 := by omega
      subst hm'
      have hs1 : s = T'.t (k + 1) := le_antisymm hs.2 hs.1
      subst hs1
      have hu1 : u = T'.t (k + 1) := le_antisymm hu.2 hu.1
      subst hu1
      nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ 1e-6 by norm_num),
          norm_nonneg (T'.xi (k + 1) (T'.t (k + 1)))]
  · intro m hm t' ht'
    rcases Nat.lt_or_ge (m + 1) (k + 1) with hmk | hmk
    · exact hSR.lever_tilt m (by omega) t' ht'
    · have hm' : m = k := by omega
      subst hm'
      exact H.clsAt.excursion t' ht'
  · intro t' ht'
    have hSsum : ∑ j ∈ Finset.Icc 1 (k + 1),
        2 * (T'.steerSched j * T'.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
        ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j := by rfl
    rcases le_or_gt t' (T'.t k) with h1 | h1
    · refine (hSR.S9_sup t' ⟨ht'.1, h1⟩).trans ?_
      have hx : 0 ≤ 2 * (T'.steerSched (k + 1) * T'.frakA (k + 1 - 1) ^ (-(1 / 3 : ℝ))) := by
        have hκ := HR.prelim_aux_kpos
        obtain ⟨fA, ρ', hG, -, -, hst⟩ :=
          TowerEstimates.TowerData.schedule_prefix T' k hSR.toStateCore
        have h1 : 0 < T'.steerSched (k + 1) := by
          rw [← hst (k + 1) le_rfl]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 _
        have h2 : 0 ≤ T'.frakA (k + 1 - 1) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_nonneg (mul_pos hκ (hSR.Aflat_pos (k + 1 - 1) (by omega))).le _
        positivity
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      linarith
    · obtain ⟨-, -, -, -, -, hsup⟩ := HR.closed (T'.t (k + 1)) ⟨hlt.le, le_rfl⟩
      rw [hSsum]
      exact hsup t' ⟨by rw [← htk]; exact h1.le, ht'.2⟩
  · intro t' ht'
    rcases le_or_gt t' (T'.t k) with h1 | h1
    · exact hSR.abs_Om0_le t' ⟨ht'.1, h1⟩
    · obtain ⟨-, -, -, hcu, hpos⟩ := HR.torque 0 (by omega) t' ⟨h1.le, ht'.2⟩
      have hΩ : T'.Om0 t' = T'.Omega 0 t' := by unfold Tower.TowerData.Omega; simp
      rw [hΩ, abs_of_pos hpos]
      have hA0 : T'.Agrad 0 (T'.t (0 + 1)) = T'.base.A0 :=
        (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T' _).2.2.1
      have hσ : T'.sigmaS2 0 = Real.sqrt (κ * T'.base.A0) := by
        unfold Tower.TowerData.sigmaS2; rw [hA0]
      have hσpos : 0 < T'.sigmaS2 0 := by
        rw [hσ]; exact Real.sqrt_pos.2 (mul_pos HR.prelim_aux_kpos (by linarith [T'.base.A0_ge]))
      have hc : T'.Omega 0 t' = T'.clock 0 t' * T'.sigmaS2 0 := by
        unfold Tower.TowerData.clock; field_simp
      rw [hc, ← hσ]
      nlinarith

/-- At `t (k + 1)` the older layers have positive vorticity, the child is parked and vertical, and
the wave vectors are ordered. -/
private theorem StateNextInputs.red_S1 {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    ((∀ i, i < (k + 1) → 0 < T'.Omega i (T'.t (k + 1))) ∧ T'.Omega (k + 1) (T'.t (k + 1)) = 0) ∧
    (T'.phiAng (k + 1) (T'.t (k + 1)) = Real.pi / 2) ∧
    (∀ i, i < (k + 1) → 0 < T'.delta i (T'.t (k + 1)) ∧
      Complex.arg (T'.zc 0 (T'.t (k + 1)) * (starRingEnd ℂ) (T'.zc (k + 1) (T'.t (k + 1)))) <
        Real.pi / 2) := by
  obtain ⟨C, HR⟩ := H.rinputs
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have hκ : 0 < κ := H.hD.kpos
  have htk : T'.t k = T.t k := (H.run.agrees.times k le_rfl).1
  obtain ⟨hms1, hms2⟩ := H.run.tD_gt
  have hlt : T'.t k < T'.t (k + 1) := by rw [htk]; exact hms1.trans hms2
  obtain ⟨hW0, hW1, hW2, hW3, -, -, hW6, hW6'⟩ := H.W
  have ht1 : T'.t (k + 1) ∈ Icc (T'.t k) (T'.t (k + 1)) := ⟨hlt.le, le_rfl⟩
  obtain ⟨-, hsteerS', -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees H.hD.state.1.t_mono
  have hψ1 : 0 < T'.psi0 (k + 1) := by
    obtain ⟨fA, ρ', hG, -, -, hst⟩ :=
      TowerEstimates.TowerData.schedule_prefix T' k hSR.toStateCore
    have h1 : 0 < T'.steerSched (k + 1) := by
      rw [← hst (k + 1) le_rfl]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 _
    change 0 < (T'.P (k + 1)).psi0
    unfold LayerParams.psi0
    rw [H.run.sched.1, ← (hsteerS' (k + 1) le_rfl).1]
    exact mul_pos h1 (Real.rpow_pos_of_pos (T'.P (k + 1)).aPrev_pos _)
  set a := T'.xiN (k + 1) (T'.t (k + 1)) 1 with ha
  have hz1 : T'.zc (k + 1) (T'.t (k + 1)) = ⟨0, a⟩ := by
    unfold Tower.TowerData.zc
    have h0 : T'.xiN (k + 1) (T'.t (k + 1)) 0 = 0 := by
      rw [hW6]; simp [e]
    rw [h0]
  refine ⟨⟨fun i hi ↦ ?_, ?_⟩, ?_, fun i hi ↦ ⟨?_, ?_⟩⟩
  · rcases Nat.lt_or_ge i k with hik | hik
    · exact (HR.torque i (by omega) (T'.t (k + 1)) ht1).2.2.2.2
    · have hi1 : i = k := by omega
      subst hi1
      obtain ⟨hlo, -, -⟩ := (HR.orr i le_rfl).1 (T'.t (i + 1)) ht1
      have hA : 0 < T'.Agrad i (T'.t (i + 1)) := by
        have := lt_of_lt_of_le (Real.exp_pos _) hlo
        have hAf := hSR.Aflat_pos i le_rfl
        exact (div_pos_iff.1 this).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.2 hAf.le))
      have hσ : 0 < T'.sigmaS2 i := by
        unfold Tower.TowerData.sigmaS2; exact Real.sqrt_pos.2 (mul_pos hκ hA)
      have hc : T'.Omega i (T'.t (i + 1)) = T'.clock i (T'.t (i + 1)) * T'.sigmaS2 i := by
        unfold Tower.TowerData.clock; field_simp
      rw [hc]; exact mul_pos (by linarith [hW1.1]) hσ
  · unfold Tower.TowerData.Omega
    rw [ite_eq_right (by omega), hW0]; simp
  · unfold Tower.TowerData.phiAng
    rw [hz1, Complex.arg_eq_pi_div_two_iff]
    exact ⟨rfl, hW6'⟩
  · rcases Nat.lt_or_ge i k with hik | hik
    · exact (HR.angles.1 i (by omega) (T'.t (k + 1)) ht1).2.2.1
    · have hi1 : i = k := by omega
      subst hi1
      nlinarith [hW2.1]
  · have hz0 : T'.zc 0 (T'.t (k + 1)) =
        ⟨-Real.sin (T'.ψ (T'.t (k + 1))), Real.cos (T'.ψ (T'.t (k + 1)))⟩ := by
      unfold Tower.TowerData.zc Tower.TowerData.xiN
      simp [frameE2, e]
    obtain ⟨-, -, -, -, -, hsup⟩ := HR.closed (T'.t (k + 1)) ht1
    have hψb := hsup (T'.t (k + 1)) ⟨by rw [← htk]; exact hlt.le, le_rfl⟩
    obtain ⟨-, hψS, hrat, -⟩ := TowerEstimates.TowerData.schedule_sizes T' k Cg hS'
    have hsum : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j ≤ 0.014 := by
      set S := ∑ j ∈ Finset.Icc 1 (k + 1), T'.psi0Sched j with hS
      have hpos : ∀ j ∈ Finset.Icc 1 (k + 1), 0 ≤ T'.psi0Sched j := fun j hj ↦
        (hψS j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2).1.le
      have h1 : S = T'.psi0Sched 1 + ∑ j ∈ Finset.Icc 2 (k + 1), T'.psi0Sched j := by rfl
      have h2 : ∑ j ∈ Finset.Icc 2 (k + 1), T'.psi0Sched j ≤ 4.65e-4 * ∑ j ∈ Finset.Icc 1 k,
          T'.psi0Sched j := by
        rw [Finset.mul_sum]
        have : Finset.Icc 2 (k + 1) = (Finset.Icc 1 k).image (· + 1) := by norm_num
        rw [this, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
        exact Finset.sum_le_sum fun j hj ↦ hrat j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      have h3 : ∑ j ∈ Finset.Icc 1 k, T'.psi0Sched j ≤ S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
          (fun j hj _ ↦ hpos j hj)
      have h4 := (hψS 1 le_rfl (by omega)).2
      rw [← Finset.mul_sum]
      have : (0.0069 : ℝ) / (1 - 4.65e-4) ≤ 0.007 := by norm_num
      linarith
    have hψabs : |T'.ψ (T'.t (k + 1))| < Real.pi / 2 := by
      have := Real.pi_gt_three; linarith
    have hcos : 0 < Real.cos (T'.ψ (T'.t (k + 1))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hψabs).1], (abs_lt.1 hψabs).2⟩
    have hre :
        0 < (T'.zc 0 (T'.t (k + 1)) * (starRingEnd ℂ) (T'.zc (k + 1) (T'.t (k + 1)))).re := by
      rw [hz0, hz1]
      simp only [Complex.mul_re, Complex.conj_re, mul_zero, Complex.conj_im, mul_neg,
          sub_neg_eq_add, zero_add]
      exact mul_pos hcos hW6'
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    exact (abs_lt.1 this).2

/-- The child's flat value `N^β |ξ|` is positive with `N > 1` and `Λ > 0`. -/
private theorem StateNextInputs.red_S7_aux_parked {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ}
    {Kexp : ℕ} {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    T'.Aflat (k + 1) = T'.N (k + 1) ^ (T'.P (k + 1)).β * ‖T'.xiN (k + 1) (T'.t (k + 1))‖ ∧
    0 < T'.Aflat (k + 1) ∧ 1 < T'.N (k + 1) ∧ 0 < (T'.P (k + 1)).Λ := by
  obtain ⟨-, -, -, -, hAfpos, -, -, hramp, -, -, -, -, -, -, -⟩ := H.red_core
  obtain ⟨tv, -, -, -, -, -, -, hexp⟩ := H.birth
  obtain ⟨_, hΛge⟩ := H.gain
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  obtain ⟨-, -, -, -, -, -, -, -, -, hρ, -⟩ :=
    TowerEstimates.TowerData.schedule_sizes T' k Cg hS'
  have hρk : T.rho k = T'.rho k := by
    obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees
        H.hD.state.1.t_mono
    exact ((hsc k le_rfl).2.2.2.2.2.2.1).symm
  have hΛ : 0 < (T'.P (k + 1)).Λ := by
    have h1 : 0 < T.rho k := by rw [hρk]; linarith [hρ k H.hD.hk le_rfl]
    have := Real.rpow_pos_of_pos h1 (1 / 2 : ℝ)
    linarith
  set p := T'.P (k + 1) with hp
  have hden : 0 < (p.m0 : ℝ) + p.β := by have := p.β_pos; positivity
  have hN1 : 1 < p.N := by
    unfold LayerParams.N; exact Real.one_lt_exp_iff.2 (div_pos hΛ hden)
  have hNpos : 0 < p.N := by linarith
  have hNpow : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hden.ne']
  have hseedG : p.thetaSeed * T'.growth (k + 1) (T'.t (k + 1)) = p.N ^ (p.β - 1) := by
    rw [← hexp, ← hNpow]
    unfold LayerParams.thetaSeed
    rw [← Real.rpow_add hNpos]
    congr 1; ring
  have hramp1 : T'.ramp (k + 1) (T'.t (k + 1)) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hN : 0 < T'.N (k + 1 - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T' _
    have h1 := hramp (k + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hN h1 ⊢
    have h2 : (T'.N k)⁻¹ ≤ T'.t (k + 1) - T'.tIn (k + 1) := by linarith
    have := mul_le_mul_of_nonneg_left h2 hN.le
    rwa [mul_inv_cancel₀ hN.ne'] at this
  have hNeq : T'.N (k + 1) = p.N := by unfold Tower.TowerData.N; simp [hp]
  refine ⟨?_, hAfpos (k + 1) le_rfl, by rw [hNeq]; exact hN1, hΛ⟩
  change T'.Agrad (k + 1) (T'.t (k + 1)) = _
  unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.sgnAmp
  rw [ite_eq_right (by omega), hramp1, one_mul, norm_smul, Real.norm_eq_abs, hNeq, abs_of_pos hNpos]
  have habs : |(-1 : ℝ) * (p.thetaSeed * T'.growth (k + 1) (T'.t (k + 1)))| = p.N ^ (p.β - 1) := by
    rw [hseedG, abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos hNpos _)]
  rw [← hp, habs, ← mul_assoc, ← Real.rpow_add_one hNpos.ne', sub_add_cancel]

/-- Under the gap law `log frakA n ≥ 67 n - 32.5` for `n ≥ 1`. -/
theorem StateNextInputs.red_S7_aux_logA (frakA rho : ℕ → ℝ) (h : Tower.Schedule.GapLaw frakA rho) :
    ∀ n : ℕ, 1 ≤ n → 67 * (n : ℝ) - 32.5 ≤ Real.log (frakA n) := by
  obtain ⟨h5, h10, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (1e15 : ℝ) ≤ frakA 1 := by
      have hstep : (1e10 : ℝ) * frakA 0 ≤ frakA 1 := by
        simpa only [Nat.sub_self] using h10 1 le_rfl
      nlinarith only [h5 0, hstep]
    have : Real.log 1e15 ≤ Real.log (frakA 1) := Real.log_le_log (by norm_num) h1
    have h2 : (67 : ℝ) * 1 - 32.5 ≤ Real.log 1e15 := by cega
    push_cast; linarith
  | succ n hn ih =>
    have hgap := h.gap n hn
    have hmult := h.mult (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at hmult
    have hAn := hA n
    have hA1 : 1 ≤ frakA n := by linarith [h5 n]
    have hexp : (2.5 : ℝ) + 3.17 * ((n : ℝ) - 1) ≥ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpow : 1 ≤ frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) := Real.one_le_rpow hA1 hexp
    have hρ : Real.exp 67 ≤ rho (n + 1) := by nlinarith [Real.exp_pos (67 : ℝ)]
    have hstep : Real.exp 67 * frakA n ≤ frakA (n + 1) := by rw [hmult]; nlinarith
    have := Real.log_le_log (by positivity) hstep
    rw [Real.log_mul (Real.exp_pos _).ne' hAn.ne', Real.log_exp] at this
    push_cast at ih ⊢; linarith

/-- The growth record `MoveOut` of the escalation at stage `k`. -/
private theorem StateNextInputs.red_S7_aux_moveout {κ : ℝ} {Pr : Profiles}
    {NStar Cg Cε Nrow : ℝ → ℝ}
    {Kexp : ℕ} {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    SolutionConstruction.Escalation.MoveOut κ T'.frakA T'.rho (fun i ↦ T'.N i) (fun i ↦ (T'.P i).Λ)
      (fun i ↦ (T'.P i).β)
      (fun i ↦ T'.steerSched i) (fun i ↦ T'.psi0 i * ‖T'.xiN i (T'.t i)‖) k := by
  obtain ⟨C, HR⟩ := H.rinputs
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have hκ : 0 < κ := H.hD.kpos
  obtain ⟨hpark, hAf1, hN1, hΛ⟩ := H.red_S7_aux_parked
  obtain ⟨_, _, _, hW3, -, -, -, -⟩ := H.W
  obtain ⟨hsc, hss', -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees H.hD.state.1.t_mono
  have hρk : T.rho k = T'.rho k := ((hsc k le_rfl).2.2.2.2.2.2.1).symm
  obtain ⟨fA, ρ', hG, _, _, hst⟩ := TowerEstimates.TowerData.schedule_prefix T' k hSR.toStateCore
  have hAfk := hSR.Aflat_pos k le_rfl
  have hfk : 0 < T'.frakA k := mul_pos hκ hAfk
  set p := T'.P (k + 1) with hp
  have hNeq : T'.N (k + 1) = p.N := by unfold Tower.TowerData.N; simp [hp]
  have hsteer : p.steer = T'.steerSched (k + 1) := by
    rw [hp, H.run.sched.1, ← (hss' (k + 1) le_rfl).1]
  have hsteer_pos : 0 < T'.steerSched (k + 1) := by
    rw [← hst (k + 1) le_rfl]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 _
  have haPrev : p.aPrev = T'.frakAman k := by rw [hp]; exact H.run.sched.2
  have hms : T'.manStart (k + 1) ∈ Icc (T'.t k) (T'.t (k + 1)) := by
    obtain ⟨h1, h2⟩ := H.run.tD_gt
    exact ⟨by rw [(H.run.agrees.times k le_rfl).1]; exact h1.le, h2.le⟩
  have hman : Real.exp (-(0.9725e-6 : ℝ)) * T'.frakA k ≤ T'.frakAman k := by
    obtain ⟨hlo, -, -⟩ := (HR.orr k le_rfl).1 _ hms
    unfold TowerData.frakAman Tower.TowerData.frakA
    rw [le_div_iff₀ hAfk] at hlo
    nlinarith
  have hψ : T'.psi0 (k + 1) ≤ 2.19 * (T'.steerSched (k + 1) * T'.frakA k ^ (-(1 / 3 : ℝ))) := by
    change p.psi0 ≤ _
    unfold LayerParams.psi0
    rw [hsteer, haPrev]
    have h1 : T'.frakAman k ^ (-(1 / 3 : ℝ)) ≤ (Real.exp (-(0.9725e-6 : ℝ)) * T'.frakA k) ^
        (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) hfk) hman (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul] at h1
    have h2 : Real.exp (-(0.9725e-6 : ℝ) * -(1 / 3)) ≤ 2.19 := by cega
    have h3 : 0 ≤ T'.frakA k ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hfk.le _
    calc T'.steerSched (k + 1) * T'.frakAman k ^ (-(1 / 3 : ℝ))
        ≤ T'.steerSched (k + 1) *
          (Real.exp (-(0.9725e-6 : ℝ) * -(1 / 3)) * T'.frakA k ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 hsteer_pos.le
      _ ≤ T'.steerSched (k + 1) * (2.19 * T'.frakA k ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h3) hsteer_pos.le
      _ = _ := by ring
  refine ⟨hκ, hfk, by simpa [hNeq] using hN1, ⟨p.β_pos, by linarith [p.β_le]⟩, hW3.1, ?_,
      hsteer_pos, ?_, ?_, ?_, ?_⟩
  · show T'.steerSched (k + 1) ≤ 0.45
    rw [← hst (k + 1) le_rfl]
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · unfold Tower.Schedule.steerR; rw [ite_eq_left (by omega)]
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
      nlinarith
    · obtain ⟨-, -, -, -, hsmall, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
      exact (hsmall k hk2).trans (by norm_num)
  · change p.β * Real.log (T'.N (k + 1)) = SolutionConstruction.Escalation.qβ p.β * p.Λ
    rw [hNeq]; unfold LayerParams.N SolutionConstruction.Escalation.qβ
        SolutionConstruction.Escalation.m0 LayerParams.m0
    rw [Real.log_exp]
    field_simp
  · change 0.634 * T'.rho k ^ (1 / 2 : ℝ) ≤ p.Λ
    rw [← hρk]; exact H.gain.2
  · change T'.psi0 (k + 1) * ‖T'.xiN (k + 1) (T'.t (k + 1))‖ *
        (T'.steerSched (k + 1) * T'.frakA k ^ (-(1 / 3 : ℝ)))⁻¹ *
        T'.N (k + 1) ^ p.β / (2.19 * (T'.frakA k / κ)) ≤ T'.rho (k + 1)
    have hAk : T'.frakA k / κ = T'.Aflat k := by unfold Tower.TowerData.frakA; field_simp
    rw [hAk]
    unfold Tower.TowerData.rho
    rw [Nat.add_sub_cancel, hpark]
    have hNβ : 0 < T'.N (k + 1) ^ p.β := Real.rpow_pos_of_pos (by rw [hNeq]; linarith) _
    have hθA : 0 < T'.steerSched (k + 1) * T'.frakA k ^ (-(1 / 3 : ℝ)) :=
      mul_pos hsteer_pos (Real.rpow_pos_of_pos hfk _)
    rw [div_le_div_iff₀ (by positivity) hAfk]
    have h1 : T'.psi0 (k + 1) * (T'.steerSched (k + 1) * T'.frakA k ^ (-(1 / 3 : ℝ)))⁻¹ ≤ 2.19 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hθA]; exact hψ
    have h2 : 0 ≤ ‖T'.xiN (k + 1) (T'.t (k + 1))‖ * T'.N (k + 1) ^ p.β * T'.Aflat k := by positivity
    calc T'.psi0 (k + 1) * ‖T'.xiN (k + 1) (T'.t (k + 1))‖ *
          (T'.steerSched (k + 1) * T'.frakA k ^ (-(1 / 3 : ℝ)))⁻¹ *
          T'.N (k + 1) ^ p.β * T'.Aflat k
        = (T'.psi0 (k + 1) * (T'.steerSched (k + 1) * T'.frakA k ^ (-(1 / 3 : ℝ)))⁻¹) *
          (‖T'.xiN (k + 1) (T'.t (k + 1))‖ * T'.N (k + 1) ^ p.β * T'.Aflat k) := by ring
      _ ≤ 2.19 * (‖T'.xiN (k + 1) (T'.t (k + 1))‖ * T'.N (k + 1) ^ p.β * T'.Aflat k) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = T'.N (k + 1) ^ p.β * ‖T'.xiN (k + 1) (T'.t (k + 1))‖ * (2.19 * T'.Aflat k) := by ring
  · show T'.frakA (k + 1) = T'.frakA k * T'.rho (k + 1)
    unfold Tower.TowerData.frakA Tower.TowerData.rho
    rw [Nat.add_sub_cancel]; field_simp

/-- The gap law fields of `StateCore` at stage `k + 1`: ratios at least `1e10`, the gap instances,
the frequency gauge, and the escalation condition at `k + 1`. -/
theorem StateNextInputs.red_S7 {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    (∀ i, 1 ≤ i → i ≤ (k + 1) → (1e10 : ℝ) ≤ T'.rho i) ∧
    (∀ i, 2 ≤ i → i ≤ (k + 1) →
      Real.exp 67 * T'.frakA (i - 1) ^ (2.5 + 3.17 * ((i : ℝ) - 2)) ≤ T'.rho i) ∧
    (T'.sweepSep (k + 1) ≤ 0.05 ∧ T'.clock ((k + 1) - 1) (T'.t (k + 1)) ≤ 2.76) ∧
    (∀ n, 1 ≤ n → n + 1 ≤ (k + 1) →
      5.07 * (T'.P (n + 1)).β * T'.rho n ^ (1 / 2 : ℝ) ≤ Real.log (T'.N (n + 1)) ∧
      T'.N n ≤ (Real.log (T'.N (n + 1)) / (2 * (T'.P (n + 1)).β)) ^ (4 / (T'.P n).β) ∧
      T'.frakA n ≤ (Real.log (T'.N (n + 1)) / (5 * (T'.P (n + 1)).β)) ^ (3.1 : ℝ) ∧
      2 * Real.log (T'.N n) ≤ Real.log (T'.N (n + 1))) ∧
    SolutionConstruction.Escalation.Esc NStar κ T'.frakA T'.rho (k + 1) βnext := by
  obtain ⟨C, HR⟩ := H.rinputs
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have hκ : 0 < κ := H.hD.kpos
  obtain ⟨hpark, hAf1, hN1, hΛ⟩ := H.red_S7_aux_parked
  have hM := H.red_S7_aux_moveout
  obtain ⟨hW0, hW1, -, -, -, -, -, -⟩ := H.W
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k H.run.agrees
      H.hD.state.1.t_mono
  have hρk : T'.rho k = T.rho k := (hsc k le_rfl).2.2.2.2.2.2.1
  have hfAk : T'.frakA k = T.frakA k := (hsc k le_rfl).2.2.2.2.2.1
  obtain ⟨fA, ρ', hG, hfA, hρ', hst⟩ :=
    TowerEstimates.TowerData.schedule_prefix T' k hSR.toStateCore
  obtain ⟨h5, -, -, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
  set p := T'.P (k + 1) with hp
  have hβ1 : p.β = βnext := by rw [hp]; exact H.run.beta
  have hE : SolutionConstruction.Escalation.Esc NStar κ T'.frakA T'.rho k
      ((fun i ↦ (T'.P i).β) (k + 1)) := by
    have h := H.hD.esc
    change SolutionConstruction.Escalation.Esc NStar κ T'.frakA T'.rho k (T'.P (k + 1)).β
    rw [H.run.beta]
    exact ⟨by rw [hfAk, hρk]; exact h.a, by rw [hρk]; exact h.b⟩
  have hA1 : 1 ≤ T'.frakA k := by rw [← hfA k le_rfl]; linarith [h5 k]
  obtain ⟨hlog, hgap, h1e10, -⟩ :=
    SolutionConstruction.Escalation.esc_gap NStar κ T'.frakA T'.rho (fun i ↦ T'.N i)
      (fun i ↦ (T'.P i).Λ)
    (fun i ↦ (T'.P i).β) (fun i ↦ T'.steerSched i) (fun i ↦
      T'.psi0 i * ‖T'.xiN i (T'.t i)‖) k hk hA1 hM hE
  have hAlog : 67 * (k : ℝ) - 32.5 ≤ Real.log (T'.frakA k) := by
    rw [← hfA k le_rfl]; exact StateNextInputs.red_S7_aux_logA fA ρ' hG k hk
  have hρpos : 0 < T'.rho k := by
    have := hG.rho_floor k hk; rw [hρ' k hk le_rfl] at this; linarith
  have hρmono : T'.rho k ≤ T'.rho (k + 1) := by
    have hfk1 : 1 ≤ T'.frakA (k - 1) := by rw [← hfA (k - 1) (by omega)]; linarith [h5 (k - 1)]
    have hmult : T'.frakA k = T'.frakA (k - 1) * T'.rho k := by
      have := hG.mult k hk
      rw [hfA k le_rfl, hfA (k - 1) (by omega), hρ' k hk le_rfl] at this
      exact this
    have h1 : T'.rho k ≤ T'.frakA k := by rw [hmult]; nlinarith
    have hexp1 : (1 : ℝ) ≤ 2.5 + 3.17 * ((k : ℝ) - 1) := by
      have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have h2 : T'.frakA k ≤ T'.frakA k ^ (2.5 + 3.17 * ((k : ℝ) - 1)) := by
      calc T'.frakA k = T'.frakA k ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hA1 hexp1
    have h3 : (1 : ℝ) ≤ Real.exp 67 := Real.one_le_exp (by norm_num)
    nlinarith
  have hEsc := SolutionConstruction.Escalation.esc_available NStar κ T'.frakA T'.rho
      (fun i ↦ T'.N i)
      (fun i ↦ (T'.P i).Λ)
    (fun i ↦ (T'.P i).β) (fun i ↦ T'.steerSched i) (fun i ↦ T'.psi0 i * ‖T'.xiN i (T'.t i)‖) k hk
      H.hD.klog hAlog
    ⟨by show (2 : ℝ) ^ (-((k : ℝ) - 1)) / 80 ≤
         (T'.P (k + 1)).β; rw [H.run.beta]; exact H.hD.betafloor, p.β_le⟩ hM hE hlog hρmono
  obtain ⟨g2, g3, g4⟩ := H.gauge_next
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, by rw [← H.run.beta]; exact hEsc⟩
  · intro i hi hik
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact hSR.S7_rho i hi (by omega)
    · have : i = k + 1 := by omega
      subst this; exact h1e10
  · intro i hi hik
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact hSR.S7_gap i hi (by omega)
    · have hi1 : i = k + 1 := by omega
      subst hi1
      rw [Nat.add_sub_cancel]
      have : ((k + 1 : ℕ) : ℝ) - 2 = (k : ℝ) - 1 := by push_cast; ring
      rw [this]; exact hgap
  · obtain ⟨fA2, ρ2, hG2, hfA2, hρ2⟩ := Tower.Schedule.GapLaw.extend (k + 1) T'.frakA T'.rho
      (fun n hn ↦ mul_pos hκ (by
        rcases Nat.lt_or_ge n (k + 1) with h | h
        · exact hSR.Aflat_pos n (by omega)
        · have : n = k + 1 := by omega
          subst this; exact hAf1))
      (by rw [← hfA 0 (by omega)]; exact hG.frakA0)
      (fun n hn hnk ↦ by
        unfold Tower.TowerData.frakA Tower.TowerData.rho
        have := hSR.Aflat_pos (n - 1) (by omega)
        field_simp)
      (fun n hn hnk ↦ by
        rcases Nat.lt_or_ge n (k + 1) with h | h
        · exact hSR.S7_rho n hn (by omega)
        · have : n = k + 1 := by omega
          subst this; exact h1e10)
      (fun _ ↦ by
        unfold Tower.TowerData.frakA; rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0];
            exact hSR.S7_rho1)
      (fun n hn hnk ↦ by
        rcases Nat.lt_or_ge (n + 1) (k + 1) with h | h
        · have := hSR.S7_gap (n + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at this
          have e : ((n + 1 : ℕ) : ℝ) - 2 = (n : ℝ) - 1 := by push_cast; ring
          rwa [e] at this
        · have : n = k := by omega
          subst this; exact hgap)
    have hsteer2 : T'.steerSched (k + 2) = Tower.Schedule.steerR fA2 ρ2 (k + 2) := by
      unfold Tower.TowerData.steerSched
      exact (Tower.Schedule.steerR_congr fA2 T'.frakA ρ2 T'.rho (k + 1)
          (fun n hn ↦ (hfA2 n hn).symm)
        (fun n hn ↦ (hρ2 n hn).symm) (k + 2) (by omega)).1
    have heq := Tower.Schedule.sweepSep_eq fA2 ρ2 hG2 (T'.clock k (T'.t (k + 1)))
        (k + 1) (by omega)
    rw [Nat.add_sub_cancel, hfA2 k (by omega), hρ2 (k + 1) le_rfl] at heq
    unfold Tower.TowerData.sweepSep
    rw [Nat.add_sub_cancel, show k + 1 + 1 = k + 2 by ring, hsteer2, heq]
    have h55 : T'.clock k (T'.t (k + 1)) / 55.2 ≤ 2.42 / 55.2 :=
      div_le_div_of_nonneg_right hW1.2 (by norm_num)
    have : (2.42 : ℝ) / 55.2 ≤ 0.05 := by norm_num
    linarith
  · rw [Nat.add_sub_cancel]; linarith [hW1.2]
  · intro n hn hnk
    rcases Nat.lt_or_ge (n + 1) (k + 1) with h | h
    · exact hSR.S7_gauge n hn (by omega)
    · have hn1 : n = k := by omega
      subst hn1
      refine ⟨?_, g2, g3, g4⟩
      have hNeq : T'.N (n + 1) = p.N := by unfold Tower.TowerData.N; simp [hp]
      rw [hNeq]; unfold LayerParams.N; rw [Real.log_exp]
      have hβpos := p.β_pos
      have hden : 0 < (p.m0 : ℝ) + p.β := by positivity
      have hm0 : (p.m0 : ℝ) + p.β ≤ 1 / (8 * p.β) := by
        have h1 : (p.m0 : ℝ) ≤ 1 / (8 * p.β) - 10 := by
          unfold LayerParams.m0
          have hfl : ((Nat.floor (1 / (8 * p.β)) : ℕ) : ℝ) ≤ 1 / (8 * p.β) :=
            Nat.floor_le (by positivity)
          have : ((Nat.floor (1 / (8 * p.β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * p.β)) : ℝ) - 10 ∨
              (Nat.floor (1 / (8 * p.β)) : ℕ) < 10 := by
            by_cases h10 : 10 ≤ Nat.floor (1 / (8 * p.β))
            · left; rw [Nat.cast_sub h10]; norm_num
            · right; omega
          rcases this with h2 | h2
          · linarith
          · have : (Nat.floor (1 / (8 * p.β)) - 10 : ℕ) = 0 := by omega
            rw [this]; push_cast
            have : (10 : ℝ) ≤ 1 / (8 * p.β) := by
              rw [le_div_iff₀ (by positivity)]; nlinarith [p.β_le]
            linarith
        linarith [p.β_le]
      have hΛge : 0.634 * T'.rho n ^ (1 / 2 : ℝ) ≤ p.Λ := by rw [hρk]; exact H.gain.2
      rw [le_div_iff₀ hden]
      have h1 : 5.07 * p.β * T'.rho n ^ (1 / 2 : ℝ) * ((p.m0 : ℝ) + p.β) ≤
          5.07 * p.β * T'.rho n ^ (1 / 2 : ℝ) * (1 / (8 * p.β)) :=
            mul_le_mul_of_nonneg_left hm0 (by positivity)
      have h2 : 5.07 * p.β * T'.rho n ^ (1 / 2 : ℝ) * (1 / (8 * p.β)) =
          (5.07 / 8) * T'.rho n ^ (1 / 2 : ℝ) * (p.β / p.β) := by
        ring
      rw [div_self hβpos.ne', mul_one] at h2
      linarith

/-- The stirrer is smooth up to `t (k + 1)` and turns at speed at most `1`. -/
private theorem StateNextInputs.red_S9 {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    (ContDiffOn ℝ ∞ T'.ψ (Icc 0 (T'.t (k + 1)))) ∧
    (∀ t' ∈ Icc 0 (T'.t (k + 1)), |derivWithin T'.ψ (Icc 0 (T'.t (k + 1))) t'| ≤ 1) := by
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hk : 1 ≤ k := H.hD.hk
  have htk : T'.t k = T.t k := (H.run.agrees.times k le_rfl).1
  obtain ⟨hms1, hms2⟩ := H.run.tD_gt
  have hlt : T'.t k < T'.t (k + 1) := by rw [htk]; exact hms1.trans hms2
  have htk0 : 0 < T'.t k := by
    have := hSR.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} by simp)
        (show k ∈ {i | i ≤ k} by simp) (by omega)
    rwa [hSR.t_zero] at this
  obtain ⟨-, -, -, -, ⟨hCinf, -, -⟩, -⟩ :=
    TowerEstimates.TowerData.isPartialRun_pins T T' k c βnext (T'.t (k + 1) + ε) H.overrun
  have hdiffAt : ∀ x, 0 < x → x ≤ T'.t (k + 1) → DifferentiableAt ℝ T'.ψ x := by
    intro x hx0 hx1
    have hx : Icc 0 (T'.t (k + 1) + ε) ∈ nhds x := Icc_mem_nhds hx0 (by linarith [H.ε_pos])
    exact ((hCinf.differentiableOn (by simp)).differentiableAt hx)
  have hU1 : UniqueDiffOn ℝ (Icc (0 : ℝ) (T'.t (k + 1))) := uniqueDiffOn_Icc (by linarith)
  have hUk : UniqueDiffOn ℝ (Icc (0 : ℝ) (T'.t k)) := uniqueDiffOn_Icc htk0
  have hset : (Icc 0 (T'.t (k + 1)) : Set ℝ) =ᶠ[nhds (0 : ℝ)] (Icc 0 (T'.t k) : Set ℝ) := by
    filter_upwards [Iio_mem_nhds htk0] with x hx
    simp only [Set.mem_Iio] at hx
    apply propext
    exact ⟨fun h ↦ ⟨h.1, hx.le⟩, fun h ↦ ⟨h.1, h.2.trans hlt.le⟩⟩
  refine ⟨H.run.smooth, ?_⟩
  · intro t' ht'
    rcases le_or_gt t' (T'.t k) with h1 | h1
    · have hv := hSR.S9_vel t' ⟨ht'.1, h1⟩
      rcases eq_or_lt_of_le ht'.1 with h0 | h0
      · subst h0; rw [derivWithin_congr_set hset]; exact hv
      · rw [(hdiffAt t' h0 ht'.2).derivWithin (hU1 t' ht')]
        rw [(hdiffAt t' h0 ht'.2).derivWithin (hUk t' ⟨ht'.1, h1⟩)] at hv
        exact hv
    · have h0 : 0 < t' := htk0.trans h1
      rw [(hdiffAt t' h0 ht'.2).derivWithin (hU1 t' ht')]
      exact H.clsAt.steerRate t' ⟨h1.le, ht'.2⟩

/-- The selected run satisfies `StateRed` at stage `k + 1`. -/
theorem StateNextInputs.stateRed {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    T'.StateRed (k + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := H.red_core
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := H.red_windows
  obtain ⟨s1, s2, s3⟩ := H.red_S1
  obtain ⟨r1, r2, r3, r4, -⟩ := H.red_S7
  obtain ⟨n1, n2⟩ := H.red_S9
  exact ⟨⟨h1, h2, h3, h4, s1, s2, s3, w1, w3, w5, h5, h6, w9, w10, h7, h8, w11, w12,
    r1, h14, r2, h13, r3, r4, n1, n2, h15, w13, h9, h10, h11, h12⟩, w2, w4, w6, w7, w8⟩

/-- The selected run satisfies `StatePDE` at stage `k + 1`. -/
theorem StateNextInputs.statePDE {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    T'.StatePDE Cg (k + 1) := by
  have hmem : T'.t (k + 1) ∈ Icc (T.t k) (T'.t (k + 1) + ε) :=
    ⟨(H.run.tD_gt.1.trans H.run.tD_gt.2).le, le_add_of_nonneg_right H.ε_pos.le⟩
  obtain ⟨C, HR, hCg⟩ := rinputs_of_records NStar Cg Cε Nrow Kexp T k βnext H.hD c T'
      (T'.t (k + 1) + ε) H.overrun H.baseOK
    (T'.t (k + 1)) hmem (fun s hs ↦ H.records s ⟨hs.1, hs.2.trans hmem.2⟩) H.clsAt
  have hS' : T'.State Cg k := state_transport Cg T T' k H.run.agrees H.hD.state
  have hSR := hS'.1
  have hSP := hS'.2
  have hk : 1 ≤ k := H.hD.hk
  have htimes : ∀ i, i ≤ k → T'.t i = T.t i := fun i hi ↦ (H.run.agrees.times i hi).1
  have htk : T'.t k = T.t k := htimes k le_rfl
  obtain ⟨hms1, hms2⟩ := H.run.tD_gt
  have hlt : T'.t k < T'.t (k + 1) := by rw [htk]; exact hms1.trans hms2
  have ht1 : T'.t (k + 1) ∈ Icc (T'.t k) (T'.t (k + 1)) := ⟨hlt.le, le_rfl⟩
  obtain ⟨-, -, -, -, hAfpos, -, -, -, -, -, -, -, -, -, -⟩ := H.red_core
  obtain ⟨⟨-, hΩ1⟩, hvert, -⟩ := H.red_S1
  obtain ⟨hW0, hW1, hW2, hW3, -, -, hW6, hW6'⟩ := H.W
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · obtain ⟨⟨R, hK, hamp, K, hS4, hG, hGl⟩, -⟩ := H.pdeAt m hm (by omega)
      exact ⟨R, hK, hamp, K, hS4, hG, hGl⟩
    · have hm1 : m = k + 1 := by omega
      subst hm1
      exact H.kin1
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact H.LAt m hm (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1
      obtain ⟨R, hK, -, K, hS4, -, -⟩ := H.kin1
      have htin : T'.tIn (k + 1) = T'.t k := by unfold Tower.TowerData.tIn; simp
      have hAf := hAfpos (k + 1) le_rfl
      refine ⟨fun u hu hle ↦ ?_, fun u hu hle ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
      · have hu1 : u = T'.t (k + 1) := le_antisymm hu.2 hle
        subst hu1
        change T'.Aflat (k + 1) / 2 ≤ T'.Aflat (k + 1) ∧ T'.Aflat (k + 1) ≤ 8 * T'.Aflat (k + 1)
        constructor <;> linarith
      · have hu1 : u = T'.t (k + 1) := le_antisymm hu.2 hle
        subst hu1
        rw [hΩ1, abs_zero]
        exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      · have huI : u ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)) := hu
        have hx := (hS4.stretch u huI).2
        have hN : 0 < T'.N (k + 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T' _
        have hψ : 0 < (T'.P (k + 1)).psi0 := by
          have := hW2.1; have := hW2.2
          have h0 : 0 ≤ T'.psi0 (k + 1) := by nlinarith
          rcases eq_or_lt_of_le h0 with h | h
          · exfalso; rw [← h] at hW3; simp at hW3; linarith [hW3.1]
          · exact h
        have heq : T'.xiN (k + 1) u = R.xiN u :=
          TowerEstimates.TowerData.xiN_eq_recipe T' (k + 1) (by omega) (T'.t (k + 1)) R hK u huI
        unfold Tower.TowerData.xi
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN, heq]
        unfold LayerParams.gammaStar
        rw [div_mul_eq_mul_div, le_div_iff₀ hψ] at *
        nlinarith [hx, norm_nonneg (R.xiN u)]
      · rw [← hK.Phi_eq u hu v hv]
        exact hS4.deform u hu v hv
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · obtain ⟨⟨R, hK, -, -⟩, -⟩ := H.pdeAt m hm (by omega)
      obtain ⟨hpos, hg⟩ := hCg m hm (by omega)
      exact ⟨C m, hpos, hg, HR.H1own m hm (by omega), (HR.h1m_of_isKinOn m hm (by omega) R hK).2.2⟩
    · have hm1 : m = k + 1 := by omega
      subst hm1
      obtain ⟨C1, hpos, hg, hH⟩ := H.H1own1
      refine ⟨C1, hpos, hg, hH, fun s hs u hu ↦ ?_⟩
      obtain ⟨R, hK, hgr, -⟩ := H.kin1
      have hgu : 0 ≤ T'.growth (k + 1) u := by
        have huI : u ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)) := ⟨hs.1.trans hu.1, hu.2⟩
        have h0 := (hgr u huI).1
        have e : R.growth u = T'.growth (k + 1) u := by
          unfold RecipeKin.growth Tower.TowerData.growth
          change R.Rhat u (T'.tIn (k + 1)) (e 0) 0 = T'.Rhat (k + 1) u (T'.tIn (k + 1)) (e 0) 0
          rw [hK.Rhat_eq (T'.tIn (k + 1)) ⟨le_rfl, hs.1.trans (hu.1.trans hu.2)⟩ u huI]
        rw [← e]; exact h0
      calc ‖T'.Rhat (k + 1) u s‖ * T'.growth (k + 1) s ≤ C1 * T'.growth (k + 1) u := hH s hs u hu
        _ ≤ 1.05 * C1 * T'.growth (k + 1) u := by nlinarith
  · intro m hm hmk
    rcases Nat.lt_or_ge m (k + 1) with hmk' | hmk'
    · exact hSP.birth m hm (by omega)
    · have hm1 : m = k + 1 := by omega
      subst hm1
      exact H.birth
  · intro m hmk
    constructor
    intro u hu
    rcases Nat.lt_or_ge (m + 1) (k + 1) with hmk' | hmk'
    · rcases le_or_gt u (T'.t k) with h1 | h1
      · exact (hSP.abandoned m (by omega)).tilt u ⟨hu.1, h1⟩
      · obtain ⟨-, -, -, -, hτpos, hτle, -⟩ := HR.angles.1 m (by omega) u ⟨h1.le, hu.2⟩
        have hψ : 0 ≤ T'.psi0 (m + 1) := (HR.prelim.1 (m + 1) (by omega) (by omega)).1.le
        exact ⟨hτpos.le, by nlinarith⟩
    · have hm1 : m = k := by omega
      subst hm1
      have hu1 : u = T'.t (m + 1) := le_antisymm hu.2 hu.1
      subst hu1
      have hz1 : T'.zc (m + 1) (T'.t (m + 1)) = ((T'.xiN (m + 1) (T'.t (m + 1)) 1 : ℝ) : ℂ) *
          Complex.I := by
        unfold Tower.TowerData.zc
        have h0 : T'.xiN (m + 1) (T'.t (m + 1)) 0 = 0 := by rw [hW6]; simp [e]
        apply Complex.ext <;> simp [h0]
      have hτδ : T'.tauTilt m (T'.t (m + 1)) = T'.delta m (T'.t (m + 1)) := by
        unfold Tower.TowerData.tauTilt Tower.TowerData.delta
        rw [hz1, map_mul, Complex.conj_ofReal,
          show T'.zc m (T'.t (m + 1)) *
            ((((T'.xiN (m + 1) (T'.t (m + 1)) 1 : ℝ) : ℂ)) * (starRingEnd ℂ) Complex.I) =
            (((T'.xiN (m + 1) (T'.t (m + 1)) 1 : ℝ) : ℂ)) *
              (T'.zc m (T'.t (m + 1)) * (starRingEnd ℂ) Complex.I) by ring,
          Complex.arg_real_mul _ hW6']
      rw [hτδ]
      have hψ : 0 ≤ T'.psi0 (m + 1) := by nlinarith [hW2.1, hW2.2]
      exact ⟨by nlinarith [hW2.1], by nlinarith [hW2.2]⟩

/-- The site jet bounds of every layer up to `k + 1` from its parking time to `t (k + 1)`. -/
theorem StateNextInputs.jetsHist {κ : ℝ} {Pr : Profiles} {NStar Cg Cε Nrow : ℝ → ℝ} {Kexp : ℕ}
    {T T' : TowerData κ Pr} {k : ℕ}
    {βnext : ℝ} {c : ControlMember flatScheme} {ε : ℝ}
    (H : StateNextInputs NStar Cg Cε Nrow Kexp T T' k βnext c ε) :
    ∀ i, i ≤ k + 1 → ∀ s ∈ Icc (T'.t i) (T'.t (k + 1)), SiteJetBounds T' (T'.epsJ Cε) i s := by
  obtain ⟨C, HR⟩ := H.rinputs
  intro i hi s hs
  rcases Nat.lt_or_ge i (k + 1) with hik | hik
  · exact HR.jets i (by omega) s hs
  · have hi1 : i = k + 1 := by omega
    subst hi1
    have hs1 : s = T'.t (k + 1) := le_antisymm hs.2 hs.1
    subst hs1
    exact H.jetk1

end Tower
end BoussinesqBlowup
