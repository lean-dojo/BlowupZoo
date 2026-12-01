/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Angles
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.TowerEstimates.Angles.GapRate

/-!
# The angle bounds

The bounds on the crossing angles and tilts of the older layers (`RInputsRing.angles`,
`RInputsRing.angles_margin`): for every finished layer `m` the gap `δ_m` and the tilt keep their
bounds with margin, and the gaps of the finished layers rise by at most `5·10⁻⁵ ψ₀(m + 1)` during
the stage. The error budget of the gap rate integrates to at most `2.3·10⁻⁶ ψ₀(m + 1)` over the
stage (`RInputsRing.angles_aux_budget`). The steering facts, the rate of the gaps and the flow
bound `norm_flow_le_of_classMGradient_approx` are in
`EulerBlowup.TowerEstimates.Angles.GapRate`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

set_option maxHeartbeats 1000000 in
-- 663807 heartbeats: 34 `omega`, 8 `nlinarith`, 5 `grind`; 301-line proof, 36-line statement
/-- The error budget of the gap rate integrates to at most `2.3·10⁻⁶ ψ₀(m + 1)` over the stage. -/
private theorem RInputsRing.angles_aux_budget {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m :
        ℕ) (hm : m + 1 ≤ k) :
    0 ≤
      Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1))) +
        2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) ∧
    0 ≤ 2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
      ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) ∧
    0 ≤ T.epsJRing Cε m * T.pl.sigmaFlat m +
      2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) ∧
    (Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
      2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1))) +
        2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) +
        2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
          ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
            T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)))) * (t -
          T.pl.t (m + 1)) ≤ 0.008 * (1 + 1.1e-5) ∧
    (T.epsJRing Cε m * T.pl.sigmaFlat m +
      2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) *
      (t - T.pl.t (m + 1)) ≤
      2.3e-6 * T.pl.psi0 (m + 1) ∧
    2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
      ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) *
      (t - T.pl.t (m + 1)) ≤ 4.6e-8 := by
  have hSR := H.state.1
  have hκ := (RInputsRing.prelim_aux_kpos H)
  obtain ⟨ht, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  obtain ⟨hψS, hψS2, -, -, -, -, hdeltaTot, -, -, hρ, hlast⟩ :=
    schedule_sizes_ring pde T Cg k H.state
  have hAf : ∀ i, i ≤ k → 0 < T.pl.Aflat i := hSR.Aflat_pos
  have hfrakA : ∀ i, i ≤ k → 0 < T.pl.frakA i := fun i hi ↦ mul_pos hκ (hAf i hi)
  have hσpos : ∀ i, i ≤ k → 0 < T.pl.sigmaFlat i :=
    fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hAf i hi))
  have hσrpow : ∀ i, i ≤ k → T.pl.sigmaFlat i = T.pl.frakA i ^ (1 / 2 : ℝ) := fun i _ ↦ by
    change Real.sqrt (κc * T.pl.Aflat i) = (κc * T.pl.Aflat i) ^ (1 / 2 : ℝ); rw [Real.sqrt_eq_rpow]
  obtain ⟨-, hσmono, -⟩ := RInputsRing.angles_aux_aflat_chain H
  have hta : 0 ≤ t - T.pl.t (m + 1) := by linarith [hle (m + 1) k hm le_rfl]
  have hψm := hψ (m + 1) (by omega) hm
  have hsteer0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ T.pl.steer j := by
    intro j hj1 hjk
    have h := (hSR.sched j hj1 hjk).1
    change 0 ≤ (T.pl.P j).steer
    rw [h]
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    split_ifs
    · positivity
    · have h1 : 0 ≤ T.pl.frakA (j - 1) := (hfrakA (j - 1) (by omega)).le
      have h2 : 0 ≤ T.pl.rho (j - 1) :=
        (show (0 : ℝ) ≤ 2.8e23 by norm_num).trans (hρ (j - 1) (by omega) (by omega))
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h1 _)) (Real.rpow_nonneg h2 _)
  have hexp22 : Real.exp (0.0022 + 4e-7) ≤ 1.002205 := by cega
  have hexp22' : Real.exp 0.0022 ≤ 1.0023 := by cega
  have hexp058 : Real.exp (-0.1 + 0.042) ≤ 0.944 := by cega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q =
      2 * (∑ i ∈ Finset.range m, 2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1))) +
    2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1)) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc =
      2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
        ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
          T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = T.epsJRing Cε m * T.pl.sigmaFlat m := ⟨_, rfl⟩
  obtain ⟨c0', hc0'⟩ : ∃ c0' : ℝ, c0' = T.epsJRing Cε m * T.pl.sigmaFlat m +
      2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) := ⟨_, rfl⟩
  rw [← hQ, ← hKc, ← hc0']
  obtain ⟨hε0, hεtot⟩ := RInputsRing.angles_aux_epsUpToR H hεR m (by omega)
  obtain ⟨hem0, hem⟩ := RInputsRing.angles_aux_absR H hεR m (by omega)
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi ↦ ?_)) ?_
    · have him := Finset.mem_range.1 hi
      have := (hψ (i + 1) (by omega) (by omega)).1
      have := hσpos i (by omega)
      positivity
    · have := hσpos m (by omega); have := hψm.1; positivity
  have hOFF0' : ∀ j, 0 ≤ T.gaugeL Cg j ^ 2 * T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) := fun j ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j).le _)
  have hOFFg' :
      0 ≤ (if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) := by
    split_ifs; exacts [le_rfl, hOFF0' m]
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]; have := hσpos (m - 1) (by omega); have := hOFF0' m; have := hOFFg'; have :=
      hOFF0' (m + 1); positivity
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact mul_nonneg hem0 (hσpos m (by omega)).le
  have hOFF0 : ∀ j, 0 ≤ T.gaugeL Cg j ^ 2 * T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) := fun j ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg
      (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j).le _)
  have hc00' : 0 ≤ c0' := by rw [hc0']; linarith [hOFFg', hOFF0 (m + 1), hc00]
  have hoffA :
      ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
      T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) * (t -
        T.pl.t (m + 1)) ≤ 5e-8 * T.pl.psi0 (m + 1) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · subst hm0; rw [ite_eq_left rfl, zero_add]; exact H.offAng.1 hm
    · rw [ite_eq_right (by omega)]; exact H.offAng.2 m hm1 hm
  have hlife : T.pl.sigmaFlat m * (t - T.pl.t (m + 1)) ≤ 1.203 := by
    have hl := (feed_ring_aux_life H) (m + 1) (by omega) hm
    have hρm := hρ (m + 1) (by omega) hm
    have hρpos : 0 < T.pl.rho (m + 1) := by linarith
    have hy : 0 < T.pl.rho (m + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
    have hsq : (5.2e11 : ℝ) ≤ T.pl.rho (m + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)] <;> nlinarith
    have hσσ : T.pl.sigmaFlat (m + 1) = T.pl.sigmaFlat m * T.pl.rho (m + 1) ^ (1 / 2 : ℝ) := by
      have hA0 := hAf m (by omega)
      have hA1 := hAf (m + 1) hm
      have e1 : κc * T.pl.Aflat (m + 1) = (κc * T.pl.Aflat m) * T.pl.rho (m + 1) := by
        unfold Tower.TowerData.rho; simp only [Nat.add_sub_cancel]; field_simp
      change Real.sqrt (κc * T.pl.Aflat (m + 1)) =
          Real.sqrt (κc * T.pl.Aflat m) * T.pl.rho (m + 1) ^ (1 / 2 : ℝ)
      rw [e1, Real.sqrt_mul (mul_pos hκ hA0).le, Real.sqrt_eq_rpow (T.pl.rho (m + 1))]
    rw [hσσ] at hl
    have h1 : T.pl.sigmaFlat m * (t - T.pl.t (m + 1)) * T.pl.rho (m + 1) ^ (1 / 2 : ℝ) ≤
        Real.exp 0.0022 * (1.2 * T.pl.rho (m + 1) ^ (1 / 2 : ℝ) + 1.21) := by nlinarith
    by_contra hcon
    push Not at hcon
    have h2 : 1.203 * T.pl.rho (m + 1) ^ (1 / 2 : ℝ) < T.pl.sigmaFlat m * (t - T.pl.t (m + 1)) *
        T.pl.rho (m + 1) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hcon hy
    nlinarith [Real.exp_pos (0.0022 : ℝ)]
  have hKc_le : Kc ≤ 3.7e-8 * T.pl.sigmaFlat m +
      2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) := by
    rw [hKc]
    have h1 : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m ≤ 1.84e-8 + 1e-10 := hεtot
    have h2 : T.pl.sigmaFlat (m - 1) ≤ T.pl.sigmaFlat m := hσmono (m - 1) m (by omega) (by omega)
    have h3 := hσpos (m - 1) (by omega)
    nlinarith
  have hoffA0 := hoffA
  have hKc_era : Kc * (t - T.pl.t (m + 1)) ≤ 4.6e-8 := by
    have hmain : 3.7e-8 * T.pl.sigmaFlat m * (t - T.pl.t (m + 1)) ≤ 3.7e-8 * 1.203 := by nlinarith
    have hoff' :
        2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
          T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) *
        (t - T.pl.t (m + 1)) ≤ 1e-7 * 0.0069 := by nlinarith [hψm.1, hψm.2]
    calc Kc * (t - T.pl.t (m + 1)) ≤
          (3.7e-8 * T.pl.sigmaFlat m +
            2 *
            ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
              T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) *
          (t - T.pl.t (m + 1)) :=
          mul_le_mul_of_nonneg_right hKc_le hta
      _ = 3.7e-8 * T.pl.sigmaFlat m * (t - T.pl.t (m + 1)) +
          2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
            T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) *
          (t - T.pl.t (m + 1)) := by ring
      _ ≤ 3.7e-8 * 1.203 + 1e-7 * 0.0069 := add_le_add hmain hoff'
      _ ≤ 4.6e-8 := by norm_num
  have hc0_era : c0 * (t - T.pl.t (m + 1)) ≤ 2.2e-6 * T.pl.psi0 (m + 1) := by
    have hSm := hψS2 (m + 1) (by omega) (by omega)
    have hcmp := hψS (m + 1) (by omega) hm
    have hS_le : T.pl.psi0Sched (m + 1) ≤ Real.exp 0.042 * T.pl.psi0 (m + 1) := by
      have h := mul_le_mul_of_nonneg_left hcmp.2.2.1 (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h
      exact h
    obtain ⟨hagree, -⟩ := RInputsRing.angles_aux_pins H
    have hmono₀ : StrictMonoOn T₀.pl.t {i | i ≤ k} := by
      intro a ha b hb hab; rw [← ht a ha, ← ht b hb]; exact hSR.t_mono ha hb hab
    have hT0 : T.pl.psi0Sched (m + 1) = T₀.pl.psi0Sched (m + 1) :=
      ((TowerEstimates.TowerData.agrees_scalars T₀.pl T.pl k hagree hmono₀).2.1
        (m + 1) (by omega)).2
    beta_reduce at hem
    rw [← hT0] at hem
    have hS0 := hSm.1
    have hsq : T.pl.psi0Sched (m + 1) ^ 2 ≤ 0.0069 * (Real.exp 0.042 * T.pl.psi0 (m + 1)) := by
      rw [sq]; exact mul_le_mul hSm.2 hS_le hS0.le (by norm_num)
    have hee : Real.exp (-0.05) ^ 2 * Real.exp 0.042 = Real.exp (-0.1 + 0.042) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    have heps : T.epsJRing Cε m ≤ 2.7e-4 * (0.0069 * 0.944) * T.pl.psi0 (m + 1) := by
      rw [mul_pow] at hem
      have h1 : 2.7e-4 * (Real.exp (-0.05) ^ 2 * T.pl.psi0Sched (m + 1) ^ 2) ≤
          2.7e-4 * (Real.exp (-0.05) ^ 2 * (0.0069 * (Real.exp 0.042 * T.pl.psi0 (m + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
      have h2 : Real.exp (-0.05) ^ 2 * (0.0069 * (Real.exp 0.042 * T.pl.psi0 (m + 1))) =
          0.0069 * (Real.exp (-0.05) ^ 2 * Real.exp 0.042) * T.pl.psi0 (m + 1) := by ring
      rw [h2, hee] at h1
      have h3 : 0.0069 * Real.exp (-0.1 + 0.042) * T.pl.psi0 (m + 1) ≤
          0.0069 * 0.944 * T.pl.psi0 (m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp058 (by norm_num)) hψm.1.le
      linarith [hem, h1, h3]
    calc c0 * (t - T.pl.t (m + 1)) =
          T.epsJRing Cε m * (T.pl.sigmaFlat m * (t - T.pl.t (m + 1))) := by rw [hc0, mul_assoc]
      _ ≤ T.epsJRing Cε m * 1.203 := mul_le_mul_of_nonneg_left hlife hem0
      _ ≤ 2.7e-4 * (0.0069 * 0.944) * T.pl.psi0 (m + 1) * 1.203 :=
        mul_le_mul_of_nonneg_right heps (by norm_num)
      _ ≤ 2.2e-6 * T.pl.psi0 (m + 1) := by linarith [hψm.1]
  have hera : t - T.pl.t (m + 1) ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m + 1) (k + 1),
      T.pl.varsigma j := by
    have h := H.durations.2.2.1 (m + 2) (by omega) (by omega)
    simpa using h
  obtain ⟨Sς, hSς⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.Ico (m + 1) (k + 1), T.pl.varsigma j := ⟨_, rfl⟩
  rw [← hSς] at hera
  have hSς0 : 0 ≤ Sς := hSς ▸ Finset.sum_nonneg fun j hj ↦ by grind
  have hδtot : (1 + 1.1e-5) * (T.pl.qIncr m * Sς) ≤ 0.008 * (1 + 1.1e-5) := by
    have h := hdeltaTot m hm
    simp only [Tower.TowerData.incrDelta] at h
    rw [← Finset.mul_sum, ← hSς] at h
    exact h
  have hunit : ∀ n, n + 1 ≤ k →
      T.pl.sigmaFlat n * T.pl.psi0 (n + 1) ≤
        Real.exp 4e-7 * (T.pl.steer (n + 1) * T.pl.frakA n ^ (1 / 6 : ℝ)) := by
    intro n hn
    have hcmp := (hψS (n + 1) (by omega) hn).2.2.2
    have hsched := (hSR.sched (n + 1) (by omega) hn).1
    have hfA := hfrakA n (by omega)
    have hS : T.pl.psi0Sched (n + 1) = T.pl.steer (n + 1) * T.pl.frakA n ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched
      rw [show T.pl.steer (n + 1) = T.pl.steerSched (n + 1) from hsched, Nat.add_sub_cancel]
    have hprod : T.pl.sigmaFlat n * (T.pl.steer (n + 1) * T.pl.frakA n ^ (-(1 / 3 : ℝ))) =
        T.pl.steer (n + 1) * T.pl.frakA n ^ (1 / 6 : ℝ) := by
      rw [hσrpow n (by omega)]
      have : T.pl.frakA n ^ (1 / 6 : ℝ) = T.pl.frakA n ^ (1 / 2 : ℝ) * T.pl.frakA n ^
          (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hfA]; norm_num
      rw [this]; ring
    calc T.pl.sigmaFlat n * T.pl.psi0 (n + 1) ≤
          T.pl.sigmaFlat n * (Real.exp 4e-7 * T.pl.psi0Sched (n + 1)) :=
          mul_le_mul_of_nonneg_left hcmp (hσpos n (by omega)).le
      _ = Real.exp 4e-7 * (T.pl.sigmaFlat n *
          (T.pl.steer (n + 1) * T.pl.frakA n ^ (-(1 / 3 : ℝ)))) := by rw [hS]; ring
      _ = Real.exp 4e-7 * (T.pl.steer (n + 1) * T.pl.frakA n ^ (1 / 6 : ℝ)) := by rw [hprod]
  have hA0 : 0 ≤ T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ) :=
    mul_nonneg (hsteer0 (m + 1) (by omega) hm) (Real.rpow_nonneg (hfrakA m (by omega)).le _)
  have hQ_era : Q * (t - T.pl.t (m + 1)) ≤ 0.00673 := by
    have hstep1 : Q * (t - T.pl.t (m + 1)) ≤ Q * (Real.exp 0.0022 * Sς) :=
      mul_le_mul_of_nonneg_left hera hQ0
    refine hstep1.trans ?_
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · have hsum0 : ∑ i ∈ Finset.range m,
          2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1)) = 0 := by
        cas
      have hQe : Q = 2.4343 * 0.312 * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) := by grind
      have hq : T.pl.qIncr m = 0.93 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ)) := by
        unfold Tower.TowerData.qIncr; rw [ite_eq_left hm0, add_zero]; ac_rfl
      have hu := hunit m hm
      rw [hq] at hδtot
      rw [hQe]
      have h1 : 2.4343 * 0.312 * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) * (Real.exp 0.0022 * Sς) ≤
          2.4343 * 0.312 * (Real.exp 4e-7 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) *
            (Real.exp 0.0022 * Sς) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)
      refine h1.trans ?_
      have h2 : 2.4343 * 0.312 *
          (Real.exp 4e-7 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) *
          (Real.exp 0.0022 * Sς) =
          2.4343 * 0.312 * Real.exp (0.0022 + 4e-7) *
            ((T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ)) * Sς) := by
        rw [Real.exp_add]; ac_rfl
      rw [h2]
      have hP : 0 ≤ (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ)) * Sς := mul_nonneg hA0 hSς0
      have h3 := mul_le_mul_of_nonneg_right hexp22 hP
      linarith
    · have hvarpi := (RInputsRing.orr_aux_varpi H) m hm1 (by omega)
      have hum := hunit m hm
      have hum1 : T.pl.sigmaFlat (m - 1) * T.pl.psi0 m ≤
          Real.exp 4e-7 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) := by
        grind
      have hB0 : 0 ≤ T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ) :=
        mul_nonneg (hsteer0 m hm1 (by omega)) (Real.rpow_nonneg (hfrakA (m - 1) (by omega)).le _)
      have hq : T.pl.qIncr m = 0.93 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ)) +
          1.91 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) := by
        unfold Tower.TowerData.qIncr; rw [ite_eq_right (by omega)]; ac_rfl
      rw [hq] at hδtot
      have hs : ∑ i ∈ Finset.range m, 2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1)) =
          (2.4343 * 0.3124) * ∑ i ∈ Finset.range m, T.pl.sigmaFlat i * T.pl.psi0 (i + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_mul_mul_comm _ _ _ _
      have hQe :
          Q =
          2 * ((2.4343 * 0.3124) * (∑ i ∈ Finset.range m, T.pl.sigmaFlat i * T.pl.psi0 (i + 1))) +
          2.4343 * 0.312 * (T.pl.sigmaFlat m * T.pl.psi0 (m + 1)) := by grind
      have hQle : Q ≤ Real.exp 4e-7 * (1.5888 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) +
          0.7596 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) := by
        rw [hQe]
        have e0 : 0 < Real.exp 4e-7 := Real.exp_pos _
        have hEA : 0 ≤ Real.exp 4e-7 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ)) :=
          mul_nonneg e0.le hA0
        linarith
      have h1 : Q * (Real.exp 0.0022 * Sς) ≤
          Real.exp 4e-7 * (1.5888 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) +
          0.7596 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) * (Real.exp 0.0022 * Sς) :=
        mul_le_mul_of_nonneg_right hQle (by positivity)
      refine h1.trans ?_
      have h2 : Real.exp 4e-7 * (1.5888 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) +
            0.7596 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) * (Real.exp 0.0022 * Sς) =
          Real.exp (0.0022 + 4e-7) * ((1.5888 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) +
            0.7596 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) * Sς) := by
        rw [Real.exp_add]; ac_rfl
      rw [h2]
      have hPA : 0 ≤ (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ)) * Sς := mul_nonneg hA0 hSς0
      have hPB : 0 ≤ (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) * Sς := mul_nonneg hB0 hSς0
      have hP : 0 ≤ (1.5888 * (T.pl.steer m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) +
            0.7596 * (T.pl.steer (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) * Sς := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right hexp22 hP
      linarith
  have hexp7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
  have hQera' : Real.exp 1e-7 * Q * (t - T.pl.t (m + 1)) ≤ 0.00674 := by
    have hQe0 : 0 ≤ Q * (t - T.pl.t (m + 1)) := mul_nonneg hQ0 hta
    have h1 : Real.exp 1e-7 * (Q * (t - T.pl.t (m + 1))) ≤
        (1 + 2e-7) * (Q * (t - T.pl.t (m + 1))) :=
      mul_le_mul_of_nonneg_right hexp7 hQe0
    rw [mul_assoc]
    nlinarith [hQ_era]
  refine ⟨mul_nonneg (Real.exp_pos _).le hQ0, hKc0, hc00', ?_, ?_, hKc_era⟩
  · have : (Real.exp 1e-7 * Q + Kc) * (t - T.pl.t (m + 1)) =
        Real.exp 1e-7 * Q * (t - T.pl.t (m + 1)) + Kc * (t - T.pl.t (m + 1)) := add_mul _ _ _
    rw [this]
    linarith
  · rw [hc0']
    have h3 := hc0_era
    rw [hc0] at h3
    have hsplit' :
        (T.epsJRing Cε m * T.pl.sigmaFlat m +
          2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
            T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) *
        (t - T.pl.t (m + 1)) =
        T.epsJRing Cε m * T.pl.sigmaFlat m * (t - T.pl.t (m + 1)) +
          2 *
          (((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
            T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) *
          (t - T.pl.t (m + 1))) := by ring
    rw [hsplit']
    linarith

/-- The gap `δ_m` is continuous after `t_{m+1}` and the wave vectors of the inserted layers do not
vanish. -/
private theorem RInputsRing.angles_aux_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) (m : ℕ)
    (hm : m + 1 ≤ k) :
    ContinuousOn (T.pl.delta m) (Icc (T.pl.t (m + 1)) t) ∧ ∀ j, j ≤ k → ∀ u ∈ Icc (T.pl.t j) t,
      T.pl.xiN j u ≠ 0 := by
  have hSR := H.state.1
  obtain ⟨_, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  have hat : T.pl.t (m + 1) ≤ t := (hle (m + 1) k hm le_rfl).trans htk
  have hlay : ∀ j, j ≤ k → ContinuousOn (T.pl.xiN j) (Icc (T.pl.t j) t) ∧ ∀ u ∈ Icc (T.pl.t j) t,
      T.pl.xiN j u ≠ 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := RInputsRing.angles_aux_pins H
      have hψc : ContinuousOn T.pl.ψ (Icc 0 t) := hcd.continuousOn
      have hfr : Continuous Layer.frameE2 := by
        change Continuous fun b ↦ (-(Real.sin b)) • e 0 + (Real.cos b) • e 1
        exact (Real.continuous_sin.neg.smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      have hξfun : T.pl.xiN 0 = fun u ↦ Layer.frameE2 (T.pl.ψ u) := by
        funext u; simp [Tower.TowerData.xiN]
      refine ⟨?_, fun u _ ↦ ?_⟩
      · rw [hξfun, hSR.t_zero]; exact hfr.comp_continuousOn hψc
      · have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).1
        intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    · have htin : T.pl.tIn j ≤ T.pl.t j := hle (j - 1) j (by omega) hj
      obtain ⟨hc, -⟩ := RInputsRing.angles_aux_reduced_continuity4 H j hj1 hj
      obtain ⟨-, -, hnz⟩ := RInputsRing.angles_aux_xiN_transport4 H j hj1 hj
      exact ⟨hc.mono (Icc_subset_Icc_left htin), fun u hu ↦ hnz u ⟨htin.trans hu.1, hu.2⟩⟩
  refine ⟨?_, fun j hj ↦ (hlay j hj).2⟩
  have hsubm : Icc (T.pl.t (m + 1)) t ⊆ Icc (T.pl.t m) t :=
    Icc_subset_Icc_left (hle m (m + 1) (by omega) hm)
  obtain ⟨hcm, hnm⟩ := hlay m (by omega)
  obtain ⟨hcm1, hnm1⟩ := hlay (m + 1) hm
  have hz := TowerEstimates.TowerData.angle_continuity_aux_zc T.pl m _ (hcm.mono hsubm)
  have hz' := TowerEstimates.TowerData.angle_continuity_aux_zc T.pl (m + 1) _ hcm1
  have hp : ContinuousOn (fun u ↦ T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u))
      (Icc (T.pl.t (m + 1)) t) :=
    hz.mul (Complex.continuous_conj.comp_continuousOn hz')
  have hzne : ∀ u ∈ Icc (T.pl.t (m + 1)) t, T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u) ≠
      0 := fun u hu ↦
    mul_ne_zero (TowerEstimates.TowerData.angle_rates_aux_zc_ne T.pl m u (hnm u (hsubm hu)))
      ((map_ne_zero _).2 (TowerEstimates.TowerData.angle_rates_aux_zc_ne T.pl
        (m + 1) u (hnm1 u hu)))
  have harg_small : ∀ u ∈ Icc (T.pl.t (m + 1)) t, u < t →
      0 < T.pl.delta m u ∧ T.pl.delta m u ≤ 0.0022 := by
    intro u hu hut
    obtain ⟨-, -, hδ, -⟩ := (RInputsRing.angles_aux_facts H) m hm u ⟨hu.1, hut⟩
    obtain ⟨h0, h1⟩ := hδ m le_rfl
    have := (hψ (m + 1) (by omega) hm).2
    exact ⟨h0, by nlinarith⟩
  have hslit : ∀ u ∈ Icc (T.pl.t (m + 1)) t, T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u) ∈
      Complex.slitPlane := by
    intro u hu
    have hzu := hzne u hu
    have hoff : ∀ v ∈ Icc (T.pl.t (m + 1)) t, 0 < T.pl.delta m v → T.pl.delta m v ≤ 0.0022 →
        T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v) ∈ Complex.slitPlane := by
      intro v hv h0 h1
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, hzne v hv⟩
      change T.pl.delta m v ≠ Real.pi
      linarith [Real.pi_gt_three]
    rcases lt_or_eq_of_le hu.2 with hut | hut
    · obtain ⟨h0, h1⟩ := harg_small u hu hut
      exact hoff u hu h0 h1
    · subst hut
      rcases lt_or_eq_of_le hat with hat' | hat'
      · set g : ℝ → ℝ := fun v ↦ (T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v)).re -
          (1 / 2) * ‖T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v)‖ with hg
        have hgc : ContinuousOn g (Icc (T.pl.t (m + 1)) u) := by
          rw [hg]
          exact (Complex.continuous_re.comp_continuousOn hp).sub
              (hp.norm.const_smul (1 / 2 : ℝ) |>.congr
            (fun v _ ↦ by simp [smul_eq_mul]))
        have hgpos : ∀ v ∈ Ico (T.pl.t (m + 1)) u, 0 ≤ g v := by
          intro v hv
          obtain ⟨h0, h1⟩ := harg_small v ⟨hv.1, hv.2.le⟩ hv.2
          have hcos : (1 / 2 : ℝ) ≤ Real.cos (T.pl.delta m v) := by cas
          have hre := Complex.norm_mul_cos_arg (T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v))
          have hn : 0 ≤ ‖T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v)‖ := norm_nonneg _
          change 0 ≤ (T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v)).re -
            (1 / 2) * ‖T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v)‖
          have hcos' : (1 / 2 : ℝ) ≤
              Real.cos (Complex.arg (T.pl.zc m v * (starRingEnd ℂ) (T.pl.zc (m + 1) v))) := hcos
          nlinarith
        have : (nhdsWithin u (Ico (T.pl.t (m + 1)) u)).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat'.ne]; exact ⟨hat'.le, le_rfl⟩
        have hgu : 0 ≤ g u := ge_of_tendsto ((hgc u ⟨hat, le_rfl⟩).mono Ico_subset_Icc_self)
          (eventually_nhdsWithin_of_forall hgpos)
        have hnorm : 0 < ‖T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u)‖ := norm_pos_iff.2 hzu
        rw [Complex.mem_slitPlane_iff]
        left
        show 0 < (T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u)).re
        have : 0 ≤ (T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u)).re -
            (1 / 2) * ‖T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u)‖ := hgu
        linarith
      · rw [← hat']
        have hl := hSR.S3_land m (by omega)
        have hp0 := (hψ (m + 1) (by omega) hm).1
        have hp1 := (hψ (m + 1) (by omega) hm).2
        exact hoff (T.pl.t (m + 1)) ⟨le_rfl, hat⟩ (by nlinarith [hl.1]) (by nlinarith [hl.2])
  intro u hu
  unfold Tower.TowerData.delta
  exact ContinuousAt.comp_continuousWithinAt (f := fun u ↦
      T.pl.zc m u * (starRingEnd ℂ) (T.pl.zc (m + 1) u))
    (Complex.continuousAt_arg (hslit u hu)) (hp u hu)

/-- Gap row for a finished layer `m`: after `t_{m+1}`,
`(0.175 e^(-0.008(1 + 1.1·10⁻⁵)) - 0.9725·10⁻⁴) ψ₀ ≤ δ_m ≤ (0.311 + 0.9725·10⁻⁴) ψ₀`, and `δ_m`
rises by at most `2.4·10⁻⁶ ψ₀` later on. -/
private theorem RInputsRing.angles_aux_row {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) (m :
        ℕ) (hm : m + 1 ≤ k) :
    ∀ u ∈ Icc (T.pl.t (m + 1)) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5))) - 0.9725e-4) * T.pl.psi0 (m + 1) ≤
        T.pl.delta m u ∧
      T.pl.delta m u ≤ (0.311 + 0.9725e-4) * T.pl.psi0 (m + 1) ∧ 0 < T.pl.delta m u ∧
      ∀ v ∈ Icc (T.pl.t (m + 1)) u, T.pl.delta m u ≤
        T.pl.delta m v + 2.4e-6 * T.pl.psi0 (m + 1) := by
  have hSR := H.state.1
  obtain ⟨_, hle, htk, _⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  have hψm := hψ (m + 1) (by omega) hm
  have hat : T.pl.t (m + 1) ≤ t := (hle (m + 1) k hm le_rfl).trans htk
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q =
      Real.exp 1e-7 * (2 * (∑ i ∈ Finset.range m,
        2.4343 * T.pl.sigmaFlat i * (0.3124 * T.pl.psi0 (i + 1))) +
    2.4343 * T.pl.sigmaFlat m * (0.312 * T.pl.psi0 (m + 1))) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc =
      2 * (1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) m * T.pl.sigmaFlat (m - 1) +
        ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
          T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β))) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = T.epsJRing Cε m * T.pl.sigmaFlat m +
      2 * ((if m = 0 then (0 : ℝ) else T.gaugeL Cg m ^ 2 * T.pl.N m ^ (-2 + 2 * (T.pl.P m).β)) +
        T.gaugeL Cg (m + 1) ^ 2 * T.pl.N (m + 1) ^ (-2 + 2 * (T.pl.P (m + 1)).β)) := ⟨_, rfl⟩
  obtain ⟨hQ0, hKc0, hc00, hLera, hcera, hKera⟩ := (RInputsRing.angles_aux_budget H hεR) m hm
  rw [← hQ, ← hKc] at hLera
  rw [← hQ] at hQ0
  rw [← hKc] at hKc0 hKera
  rw [← hc0] at hc00 hcera
  obtain ⟨hcont, -⟩ := (RInputsRing.angles_aux_cont H) m hm
  have hland := hSR.S3_land m (by omega)
  have hder : ∀ s ∈ Ioo (T.pl.t (m + 1)) t, ∃ r : ℝ, HasDerivAt (T.pl.delta m) r s ∧
      r ≤ Kc * T.pl.delta m s + c0 ∧ -((Q + Kc) * T.pl.delta m s) - c0 ≤ r := by
    intro s hs
    obtain ⟨r, hd, hup, hlo⟩ := (RInputsRing.angles_aux_rate H hεR) m hm s hs
    rw [← hKc, ← hc0] at hup
    rw [← hQ, ← hKc, ← hc0] at hlo
    exact ⟨r, hd, hup, hlo⟩
  have hdiff : ∀ s ∈ Ioo (T.pl.t (m + 1)) t, DifferentiableAt ℝ (T.pl.delta m) s := fun s hs ↦ by
    obtain ⟨r, hd, -, -⟩ := hder s hs; exact hd.differentiableAt
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1.1e-5))) := by cega
  have hexpK : Real.exp 4.6e-8 ≤ 1 + 1e-7 := by cega
  obtain ⟨-, hlow⟩ := TowerEstimates.scalar_comparison (T.pl.delta m) (T.pl.t (m + 1)) t hcont hdiff
  have hL0 : 0 ≤ Q + Kc := add_nonneg hQ0 hKc0
  have hfloor : ∀ u ∈ Icc (T.pl.t (m + 1)) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5))) - 0.9725e-4) * T.pl.psi0 (m + 1) ≤
        T.pl.delta m u := by
    intro u hu
    have h := hlow (Q + Kc) c0 hL0 hc00 (fun s hs ↦ by
      obtain ⟨r, hd, -, hlo⟩ := hder s hs
      rw [hd.deriv]; exact hlo) u hu
    have hua : u - T.pl.t (m + 1) ≤ t - T.pl.t (m + 1) := by linarith [hu.2]
    have h1 : Real.exp (-(0.008 * (1 + 1.1e-5))) ≤ Real.exp (-((Q + Kc) * (u - T.pl.t (m + 1)))) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hua hL0])
    have h2 : c0 * (u - T.pl.t (m + 1)) ≤ 2.3e-6 * T.pl.psi0 (m + 1) :=
      (mul_le_mul_of_nonneg_left hua hc00).trans hcera
    have h3 : 0.175 * T.pl.psi0 (m + 1) * Real.exp (-(0.008 * (1 + 1.1e-5))) ≤
        T.pl.delta m (T.pl.t (m + 1)) * Real.exp (-((Q + Kc) * (u - T.pl.t (m + 1)))) :=
      mul_le_mul hland.1 h1 (Real.exp_pos _).le (le_trans (by nlinarith [hψm.1]) hland.1)
    nlinarith [hψm.1]
  have hpos : ∀ u ∈ Icc (T.pl.t (m + 1)) t, 0 < T.pl.delta m u := fun u hu ↦ by
    have := hfloor u hu; nlinarith [hψm.1]
  have hupper : ∀ v ∈ Icc (T.pl.t (m + 1)) t, ∀ u ∈ Icc v t,
      T.pl.delta m u ≤ (T.pl.delta m v + 2.3e-6 * T.pl.psi0 (m + 1)) * (1 + 1e-7) := by
    intro v hv u hu
    have hsub : Icc v t ⊆ Icc (T.pl.t (m + 1)) t := Icc_subset_Icc_left hv.1
    obtain ⟨hup, -⟩ := TowerEstimates.scalar_comparison (T.pl.delta m) v t (hcont.mono hsub)
      (fun s hs ↦ hdiff s ⟨lt_of_le_of_lt hv.1 hs.1, hs.2⟩)
    have h := hup Kc c0 hKc0 hc00 (fun w hw ↦ (hpos w (hsub hw)).le) (fun s hs ↦ by
      obtain ⟨r, hd, hhi, -⟩ := hder s ⟨lt_of_le_of_lt hv.1 hs.1, hs.2⟩
      rw [hd.deriv]; exact hhi) u hu
    have huv : u - v ≤ t - T.pl.t (m + 1) := by linarith [hu.2, hv.1]
    have h1 : c0 * (u - v) ≤ 2.3e-6 * T.pl.psi0 (m + 1) :=
      (mul_le_mul_of_nonneg_left huv hc00).trans hcera
    have h2 : Real.exp (Kc * (u - v)) ≤ 1 + 1e-7 :=
      (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left huv hKc0).trans hKera)).trans hexpK
    have hδv := (hpos v hv).le
    calc T.pl.delta m u ≤ (T.pl.delta m v + c0 * (u - v)) * Real.exp (Kc * (u - v)) := h
      _ ≤ (T.pl.delta m v + 2.3e-6 * T.pl.psi0 (m + 1)) * (1 + 1e-7) :=
          mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by nlinarith [hψm.1])
  have hcap : ∀ u ∈ Icc (T.pl.t (m + 1)) t, T.pl.delta m u ≤
      (0.311 + 0.9725e-4) * T.pl.psi0 (m + 1) := by
    intro u hu
    have hupper0 := hupper (T.pl.t (m + 1)) ⟨le_rfl, hat⟩ u hu
    nlinarith only [hupper0, hland.2, hψm.1]
  intro u hu
  refine ⟨hfloor u hu, hcap u hu, hpos u hu, fun v hv ↦ ?_⟩
  have hvI : v ∈ Icc (T.pl.t (m + 1)) t := ⟨hv.1, hv.2.trans hu.2⟩
  have h := hupper v hvI u ⟨hv.2, hu.2⟩
  have hcv := hcap v hvI
  nlinarith [hψm.1, (hpos v hvI).le]

/-- During the stage the wave vectors do not vanish, the tilt of layer `k` is at most
`7·10⁻⁴ ψ₀(k)`, and older tilts are the tilt of layer `k` plus the gaps in between, with angles in
`(0, π)`. -/
private theorem RInputsRing.angles_aux_fanU {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) :
    ∀ u ∈ Icc (T.pl.t k) t, (∀ i, i ≤ k → T.pl.xiN i u ≠ 0) ∧ |T.pl.tauTilt k u| ≤
      7e-4 * T.pl.psi0 k ∧
      ∀ m, m ≤ k → T.pl.phiAng m u ∈ Ioo 0 Real.pi ∧
        T.pl.tauTilt m u = T.pl.tauTilt k u + ∑ j ∈ Finset.Ico m k, T.pl.delta j u := by
  intro u hu
  have hk := H.hk
  obtain ⟨ht, hle, htk, hlt⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, -, -, hψtail, -⟩ := H.prelim
  obtain ⟨-, hnzall⟩ := (RInputsRing.angles_aux_cont H) 0 hk
  have hnz : ∀ i, i ≤ k → T.pl.xiN i u ≠ 0 := fun i hi ↦
    hnzall i hi u ⟨(hle i k hi le_rfl).trans hu.1, hu.2⟩
  have hψk := hψ k hk le_rfl
  have hexc := H.cls.excursion u hu
  have hτk : |T.pl.tauTilt k u| ≤ 7e-4 * T.pl.psi0 k := by
    rcases le_or_gt u (T.pl.manStart (k + 1)) with h1 | h1
    · first
        | (rw [hexc.1 h1, abs_zero]; nlinarith [hψk.1])
    · have h2 := hexc.2 h1.le
      obtain ⟨-, -, -, h3⟩ := H.durations.2.2.2.1 (h1.le.trans hu.2)
      have hb := Real.exp_bound (x := 0.05) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb; rw [abs_le] at hb
      nlinarith [hψk.1, hb.2]
  have hbook := TowerEstimates.TowerData.fan_bookkeeping T.pl k u (fun j ↦
      (0.311 + 0.9725e-4) * T.pl.psi0 (j + 1)) hnz
    (hτk.trans (by nlinarith [hψk.2]))
    (fun j hj ↦ by
      obtain ⟨-, hcap, hpos, -⟩ :=
        (RInputsRing.angles_aux_row H hεR) j (by omega) u
            ⟨(hle (j + 1) k (by omega) le_rfl).trans hu.1, hu.2⟩
      exact ⟨hpos, hcap⟩)
    (fun m' hm' ↦ by
      rcases lt_or_eq_of_le hm' with hlt' | heq
      · have h2 := hψtail m' (by omega)
        have h3 := (hψ (m' + 1) (by omega) (by omega)).2
        rw [← Finset.mul_sum]
        nlinarith
      · subst heq; norm_num)
  exact ⟨hnz, hτk, fun m' hm' ↦ ⟨(hbook m' hm').1, (hbook m' hm').2.2.1⟩⟩

set_option maxHeartbeats 800000 in
-- 248794 heartbeats: 24 `omega`, 7 `nlinarith`, 3 `simp`; 115-line proof, 18-line statement
/-- Main angle bounds: for every finished layer the gap and the tilt keep their bounds with margin
`0.9725·10⁻⁴`, gap ratios are at least `0.493 ρ^(1/3)`, and all angles stay in `(0, π)`. -/
private theorem RInputsRing.angles_aux_main {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g}
    {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme} {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ}
    {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring)
    (hεR : 0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤ 1e-10 ∧
      T.epsJRing Cε 0 ≤ 2.7e-4 * (Real.exp (-0.05) * T₀.pl.psi0Sched 1) ^ 2) :
    (∀ m, m + 1 ≤ k → ∀ u ∈ Icc (T.pl.t k) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5))) - 0.9725e-4) * T.pl.psi0 (m + 1) ≤
        T.pl.delta m u ∧
      T.pl.delta m u ≤ (0.311 + 0.9725e-4) * T.pl.psi0 (m + 1) ∧ 0 < T.pl.delta m u ∧
      (∀ v ∈ Icc (T.pl.t (m + 1)) u, T.pl.delta m u ≤ T.pl.delta m v + 2.4e-6 * T.pl.psi0 (m + 1)) ∧
      0 < T.pl.tauTilt m u ∧ T.pl.tauTilt m u ≤ (0.3118 + 0.9725e-4) * T.pl.psi0 (m + 1) ∧
      (m + 2 ≤ k → 0.493 * T.pl.rho (m + 1) ^ (1 / 3 : ℝ) ≤
        T.pl.delta m u / T.pl.delta (m + 1) u)) ∧
    (∀ m, m ≤ k → ∀ u ∈ Icc (T.pl.t k) t, T.pl.xiN m u ≠ 0 ∧ T.pl.phiAng m u ∈ Ioo 0 Real.pi) := by
  have hSR := H.state.1
  have hk := H.hk
  have hκ := (RInputsRing.prelim_aux_kpos H)
  obtain ⟨ht, hle, htk, hlt⟩ := (RInputsRing.prelim_aux_times H)
  obtain ⟨hψ, hψratio, hψanti, hψtail, -⟩ := H.prelim
  refine ⟨fun m hm u hu ↦ ?_, fun m hm u hu ↦ ?_⟩
  · have huI : u ∈ Icc (T.pl.t (m + 1)) t := ⟨(hle (m + 1) k hm le_rfl).trans hu.1, hu.2⟩
    obtain ⟨hfl, hcap, hpos, hmono⟩ := (RInputsRing.angles_aux_row H hεR) m hm u huI
    obtain ⟨hnz, hτk, hbook⟩ := (RInputsRing.angles_aux_fanU H hεR) u hu
    obtain ⟨-, hτm⟩ := hbook m (by omega)
    have hψm := hψ (m + 1) (by omega) hm
    have hψk := hψ k hk le_rfl
    have hτabs := abs_le.1 hτk
    have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1.1e-5))) := by cega
    have hflnum : 0.1735 * T.pl.psi0 (m + 1) ≤ T.pl.delta m u := by nlinarith
    have hδj : ∀ j ∈ Finset.Ico m k, 0 < T.pl.delta j u ∧
        T.pl.delta j u ≤ (0.311 + 0.9725e-4) * T.pl.psi0 (j + 1) := by
      intro j hj
      have hj' := (Finset.mem_Ico.1 hj).2
      obtain ⟨-, hc, hp, -⟩ := (RInputsRing.angles_aux_row H hεR) j (by omega) u
          ⟨(hle (j + 1) k (by omega) le_rfl).trans hu.1, hu.2⟩
      exact ⟨hp, hc⟩
    have hsum_ge : T.pl.delta m u ≤ ∑ j ∈ Finset.Ico m k, T.pl.delta j u :=
      Finset.single_le_sum (fun j hj ↦ (hδj j hj).1.le) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hanti : T.pl.psi0 k ≤ T.pl.psi0 (m + 1) := hψanti (m + 1) k (by omega) hm le_rfl
    refine ⟨hfl, hcap, hpos, hmono, ?_, ?_, ?_⟩
    · rw [hτm]; nlinarith [hτabs.1, hψk.1]
    · rw [hτm]
      have hsum_le : ∑ j ∈ Finset.Ico m k, T.pl.delta j u ≤ ∑ j ∈ Finset.Ico m k,
          (0.311 + 0.9725e-4) * T.pl.psi0 (j + 1) :=
        Finset.sum_le_sum fun j hj ↦ (hδj j hj).2
      rw [← Finset.mul_sum] at hsum_le
      rcases Nat.lt_or_ge (m + 1) k with hm2 | hm1
      · have hsplit : ∑ j ∈ Finset.Ico m k, T.pl.psi0 (j + 1) =
            T.pl.psi0 (m + 1) + ∑ j ∈ Finset.Ico (m + 1) k, T.pl.psi0 (j + 1) :=
              Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        have htail := hψtail (m + 1) hm2
        have hrat := hψratio (m + 1) (by omega) hm2
        have hanti2 : T.pl.psi0 k ≤ T.pl.psi0 (m + 2) := hψanti (m + 2) k (by omega) hm2 le_rfl
        rw [hsplit] at hsum_le
        nlinarith [hτabs.2, hψk.1, hψm.1]
      · have hkm : k = m + 1 := by omega
        subst hkm
        simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at hsum_le ⊢
        nlinarith [hτabs.2, hψm.1]
    · intro hm2
      obtain ⟨-, hcap1, hpos1, -⟩ :=
        (RInputsRing.angles_aux_row H hεR) (m + 1) hm2 u
            ⟨(hle (m + 2) k hm2 le_rfl).trans hu.1, hu.2⟩
      rw [le_div_iff₀ hpos1]
      obtain ⟨hψS, -, -, -, -, -, -, -, -, hρ, -⟩ := schedule_sizes_ring pde T Cg k H.state
      obtain ⟨fA, ρ', hG, _, _, hθ⟩ :=
        TowerEstimates.TowerData.schedule_prefix T.pl k hSR.toStateCore
      have hAf : ∀ i, i ≤ k → 0 < T.pl.Aflat i := hSR.Aflat_pos
      have hfm : 0 < T.pl.frakA m := mul_pos hκ (hAf m (by omega))
      have hρm : 0 < T.pl.rho (m + 1) := by have := hρ (m + 1) (by omega) (by omega); linarith
      have hsteer1 : T.pl.steer (m + 1) = T.pl.steerSched (m + 1) :=
        (hSR.sched (m + 1) (by omega) (by omega)).1
      have hsteer2 : T.pl.steer (m + 2) = T.pl.steerSched (m + 2) :=
        (hSR.sched (m + 2) (by omega) hm2).1
      have hθle : T.pl.steerSched (m + 2) ≤ T.pl.steerSched (m + 1) := by
        rw [← hθ (m + 2) (by omega), ← hθ (m + 1) (by omega)]
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · subst hm0
          unfold Tower.Schedule.steerR; simp
        · exact (Tower.Schedule.steer_small fA ρ' hG).2.1 m hm1
      have hθpos : 0 ≤ T.pl.steerSched (m + 2) := by
        rw [← hθ (m + 2) (by omega)]; exact ((Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 (m + 2)).le
      have hS1 : T.pl.psi0Sched (m + 1) = T.pl.steerSched (m + 1) * T.pl.frakA m ^
          (-(1 / 3 : ℝ)) := by
        rfl
      have hfA2 : T.pl.frakA (m + 1) = T.pl.frakA m * T.pl.rho (m + 1) := by
        unfold Tower.TowerData.frakA Tower.TowerData.rho
        have := hAf m (by omega)
        simp only [Nat.add_sub_cancel]; field_simp
      have hS2 : T.pl.psi0Sched (m + 2) =
          T.pl.steerSched (m + 2) *
          (T.pl.frakA m ^ (-(1 / 3 : ℝ)) * T.pl.rho (m + 1) ^ (-(1 / 3 : ℝ))) := by
        unfold Tower.TowerData.psi0Sched
        rw [show m + 2 - 1 = m + 1 by omega, hfA2, Real.mul_rpow hfm.le hρm.le]
      have hlo := (hψS (m + 1) (by omega) (by omega)).2.2.1
      have hhi := (hψS (m + 2) (by omega) hm2).2.2.2
      rw [hS1] at hlo
      rw [hS2] at hhi
      set X := T.pl.frakA m ^ (-(1 / 3 : ℝ))
      have hX0 : 0 < X := Real.rpow_pos_of_pos hfm _
      have hrr : T.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T.pl.rho (m + 1) ^ (-(1 / 3 : ℝ)) = 1 := by cas
      have he1 : (0.9588 : ℝ) ≤ Real.exp (-0.042) := by cega
      have he2 : Real.exp 4e-7 ≤ 1.000001 := by cega
      have hup : 0.493 * T.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T.pl.delta (m + 1) u ≤
          0.493 * (0.311 + 0.9725e-4) * 1.000001 * (T.pl.steerSched (m + 2) * X) := by
        have h1 : T.pl.delta (m + 1) u ≤ (0.311 + 0.9725e-4) * (Real.exp 4e-7 *
            (T.pl.steerSched (m + 2) * (X * T.pl.rho (m + 1) ^ (-(1 / 3 : ℝ))))) :=
          hcap1.trans (mul_le_mul_of_nonneg_left hhi (by norm_num))
        have h2 : 0.493 * T.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T.pl.delta (m + 1) u ≤
            0.493 * T.pl.rho (m + 1) ^ (1 / 3 : ℝ) * ((0.311 + 0.9725e-4) * (Real.exp 4e-7 *
              (T.pl.steerSched (m + 2) * (X * T.pl.rho (m + 1) ^ (-(1 / 3 : ℝ)))))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 0.493 * T.pl.rho (m + 1) ^ (1 / 3 : ℝ) * ((0.311 + 0.9725e-4) * (Real.exp 4e-7 *
              (T.pl.steerSched (m + 2) * (X * T.pl.rho (m + 1) ^ (-(1 / 3 : ℝ)))))) =
            0.493 * (0.311 + 0.9725e-4) * Real.exp 4e-7 * (T.pl.steerSched (m + 2) * X) *
              (T.pl.rho (m + 1) ^ (1 / 3 : ℝ) * T.pl.rho (m + 1) ^ (-(1 / 3 : ℝ))) := by ac_rfl
        rw [h3, hrr, mul_one] at h2
        have hP : 0 ≤ T.pl.steerSched (m + 2) * X := mul_nonneg hθpos hX0.le
        nlinarith [mul_le_mul_of_nonneg_right he2 hP]
      have hlow : 0.1735 * 0.9588 * (T.pl.steerSched (m + 1) * X) ≤ T.pl.delta m u := by
        refine le_trans ?_ hflnum
        have hP : 0 ≤ T.pl.steerSched (m + 1) * X := mul_nonneg (hθpos.trans hθle) hX0.le
        nlinarith [mul_le_mul_of_nonneg_right he1 hP]
      have hθX : T.pl.steerSched (m + 2) * X ≤ T.pl.steerSched (m + 1) * X :=
        mul_le_mul_of_nonneg_right hθle hX0.le
      nlinarith
  · obtain ⟨hnz, -, hbook⟩ := (RInputsRing.angles_aux_fanU H hεR) u hu
    exact ⟨hnz m hm, (hbook m hm).1⟩

/-- The angle bound of Theorem R: for every finished layer `m`, the gap `δ_m` lies between
`(0.175 e^(-(0.008(1 + 1.1·10⁻⁵) + 10⁻⁷)) - 10⁻⁴) ψ₀(m + 1)` and `(0.311 + 10⁻⁴) ψ₀(m + 1)` and
rises by at most `10⁻⁴ ψ₀`, the tilt is in `(0, (0.3118 + 10⁻⁴) ψ₀]`, consecutive gaps have ratio at
least `0.493 ρ^(1/3)`, and all angles stay in `(0, π)`. -/
theorem RInputsRing.angles {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} {pde : PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    (∀ m, m + 1 ≤ k → ∀ u ∈ Icc (T.pl.t k) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) - 1e-4) * T.pl.psi0 (m + 1) ≤
        T.pl.delta m u ∧
      T.pl.delta m u ≤ (0.311 + 1e-4) * T.pl.psi0 (m + 1) ∧ 0 < T.pl.delta m u ∧
      (∀ v ∈ Icc (T.pl.t (m + 1)) u, T.pl.delta m u ≤ T.pl.delta m v + 1e-4 * T.pl.psi0 (m + 1)) ∧
      0 < T.pl.tauTilt m u ∧ T.pl.tauTilt m u ≤ (0.3118 + 1e-4) * T.pl.psi0 (m + 1) ∧
      (m + 2 ≤ k → 0.493 * T.pl.rho (m + 1) ^ (1 / 3 : ℝ) ≤
        T.pl.delta m u / T.pl.delta (m + 1) u)) ∧
    (∀ m, m ≤ k → ∀ u ∈ Icc (T.pl.t k) t, T.pl.xiN m u ≠ 0 ∧ T.pl.phiAng m u ∈ Ioo 0 Real.pi) := by
  have hεR := H.eps0
  obtain ⟨h1, h2⟩ := RInputsRing.angles_aux_main H hεR
  refine ⟨fun m hm u hu ↦ ?_, h2⟩
  obtain ⟨a, b, c, d, e, f, g⟩ := h1 m hm u hu
  have hexp : Real.exp (-(0.008 * (1 + 1.1e-5) + 1e-7)) ≤ Real.exp (-(0.008 * (1 + 1.1e-5))) :=
    Real.exp_le_exp.2 (by norm_num)
  refine ⟨?_, ?_, c, fun v hv ↦ (d v hv).trans ?_, e, ?_, g⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The gaps of the finished layers rise by at most `5·10⁻⁵ ψ₀(m + 1)` during the stage. -/
theorem RInputsRing.angles_margin {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {pde : PDEIface g κc Pr} {K : (R2 → ℝ) → R2 → R2}
    {T₀ T : Tower.TowerData g κc Pr} {b : RingBaseParams g} {Kth : ThrConsts} {k : ℕ}
    {c : Tower.ControlMember Tower.flatScheme}
    {βnext Λnext aPrevNext t : ℝ} {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} {εring : ℝ}
    (H : RInputsRing pde K T₀ T b Kth k c βnext Λnext aPrevNext t Cg Cε C εring) :
    ∀ m, m + 1 ≤ k → ∀ u ∈ Icc (T.pl.t k) t, ∀ v ∈ Icc (T.pl.t (m + 1)) u,
      T.pl.delta m u ≤ T.pl.delta m v + 5e-5 * T.pl.psi0 (m + 1) := by
  intro m hm u hu v hv
  obtain ⟨h1, -⟩ := RInputsRing.angles_aux_main H H.eps0
  obtain ⟨-, -, -, hacc, -⟩ := h1 m hm u hu
  have hψ := (H.prelim.1 (m + 1) (by omega) hm).1.le
  exact (hacc v hv).trans (by nlinarith [hψ])

end Tower
end EulerBlowup.Ring
