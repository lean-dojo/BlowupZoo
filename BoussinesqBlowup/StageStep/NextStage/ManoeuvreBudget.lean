/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan
public import BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt

/-!
# The manoeuvre budget

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `psi0_fan_sums_of_schedule`: The tail sums of the steering angles and the weighted fan sums are
  dominated by their last term.
* `steerSched_scale_bounds`: The steering scale of the next stage is large and the amplitude scales
  are well separated.
* `log_N_ge_of_stateCore`: Every layer frequency up to `k` is at least `exp 316` once the base
  frequency is large.
* `aflat_prev_small_of_lever`: The previous amplitude and shear rate are small against the lever
  scale of stage `k + 1`.
* `chain_drive_man_budget_aux_parseval`: Pythagoras in the frame of a unit vector `w`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- The tail sums of the steering angles and the weighted fan sums are dominated by their last term.
-/
theorem psi0_fan_sums_of_schedule {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hnorm : κ * T.base.A0 = 1e5)
    (hsz1 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m)
    (hsz2 : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069)
    (hsz3 : ∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m)
    (hρ : ∀ m, 1 ≤ m → m ≤ k → (2.8e23 : ℝ) ≤ T.rho m)
    (hθpos : ∀ m, m ≤ k + 1 → 0 ≤ T.steerSched m) (hψeq : ∀ m, m ≤ k → T'.psi0 m = T.psi0 m)
    (hψpos : ∀ i, i < k → 0 < T'.psi0 (i + 1)) (hσpos : ∀ i, i ≤ k → 0 < T'.sigmaFlat i)
    (hbuilt : ∀ m, 1 ≤ m → m ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤
        Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.sigmaFlat (m - 1) * T'.psi0 m) :
    (∀ i, i < k → ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) ≤ 1.0005 * T'.psi0 (i + 1)) ∧
    (∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i * T'.psi0 (i + 1)) ≤
      1.31e-4 * (T'.sigmaFlat (k - 1) * T'.psi0 k) ∧
    (∑ i ∈ Finset.range k, T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) ≤
      1.00014 * (T'.sigmaFlat (k - 1) * T'.psi0 k) := by
  obtain ⟨-, hfloor, -, -, hkey1, hkey2⟩ :=
    frakA_steerSched_growth T k hApos (fun m h1 h2 ↦ hρ m h1 h2) hnorm hk
  obtain ⟨he4, he42, -⟩ := chain_drive_man_budget_aux_expnum
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  have hVnn : ∀ m, m ≤ k → 0 ≤ T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ) := fun m hm ↦
    mul_nonneg (hθpos (m + 1) (by omega)) (Real.rpow_nonneg (hfpos m hm).le _)
  have hdec : ∀ m, 1 ≤ m → m + 1 ≤ k → T'.psi0 (m + 1) ≤ 4.86e-4 * T'.psi0 m := by
    intro m hm1 hmk
    have hp : 0 < T'.psi0 m := by
      have := hψpos (m - 1) (by omega); rwa [show m - 1 + 1 = m by omega] at this
    rw [hψeq (m + 1) hmk, hψeq m (by omega)] at *
    have h1 := (hsz1 (m + 1) (by omega) hmk).2.2.2
    have h2 := hsz3 m hm1 (by omega)
    have h3 := (hsz1 m hm1 (by omega)).2.2.1
    have h4 : 0 < T.psi0Sched m := (hsz2 m hm1 (by omega)).1
    have hexp : Real.exp 0.042 * Real.exp (-0.042) = 1 := by rw [← Real.exp_add]; norm_num
    have h5 : T.psi0Sched m ≤ Real.exp 0.042 * T.psi0 m := by
      have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 0.042).le
      rw [← mul_assoc, hexp, one_mul] at this; exact this
    have h6 : T.psi0Sched m ≤ 1.0439 * T.psi0 m := h5.trans (mul_le_mul_of_nonneg_right he42 hp.le)
    have h7 : T.psi0 (m + 1) ≤ 1.000001 * (4.65e-4 * T.psi0Sched m) :=
      h1.trans ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he4 (by positivity)))
    calc T.psi0 (m + 1) ≤ 1.000001 * (4.65e-4 * T.psi0Sched m) := h7
      _ ≤ 1.000001 * (4.65e-4 * (1.0439 * T.psi0 m)) := by linarith
      _ ≤ 4.86e-4 * T.psi0 m := by nlinarith
  have htail : ∀ i, i < k → ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) ≤ 1.0005 * T'.psi0 (i + 1) := by
    have key : ∀ d i, i + d + 1 = k → ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) ≤
        1.0005 * T'.psi0 (i + 1) := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have : Finset.Ico i k = {i} := by rw [← hi]; simp
        rw [this, Finset.sum_singleton]
        have := hψpos i (by omega); linarith
      | succ d ih =>
        intro i hi
        have hik : i < k := by omega
        rw [Finset.sum_eq_sum_Ico_succ_bot hik]
        have h1 := ih (i + 1) (by omega)
        have h2 := hdec (i + 1) (by omega) (by omega)
        have := hψpos i hik
        linarith
    intro i hi
    exact key (k - i - 1) i (by omega)
  have hW : ∀ m, 1 ≤ m → m + 1 ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤ 1.3e-4 * (T'.sigmaFlat m * T'.psi0 (m + 1)) := by
    intro m hm1 hmk
    have h1 := (hbuilt m hm1 (by omega)).1
    have h3 := (hbuilt (m + 1) (by omega) hmk).2
    rw [Nat.add_sub_cancel] at h3
    have h2 : T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) ≤
        1.2365e-4 * (T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) := by
      rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · have : m = 1 := by omega
        subst this; exact hkey1
      · exact (hkey2 m hm2 (by omega)).trans (by nlinarith [hVnn m (by omega)])
    have hV := hVnn m (by omega)
    have hexp : Real.exp 0.042 * Real.exp (-0.042) = 1 := by rw [← Real.exp_add]; norm_num
    have h4 : T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ) ≤
        1.0439 * (T'.sigmaFlat m * T'.psi0 (m + 1)) := by
      have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos 0.042).le
      rw [← mul_assoc, hexp, one_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_right he42
          (mul_pos (hσpos m (by omega)) (hψpos m (by omega))).le)
    calc T'.sigmaFlat (m - 1) * T'.psi0 m ≤
          Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) := h1
      _ ≤ 1.000001 * (1.2365e-4 * (1.0439 * (T'.sigmaFlat m * T'.psi0 (m + 1)))) := by
          have : 0 ≤ T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) := by grind
          calc Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ))
              ≤ 1.000001 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) :=
                mul_le_mul_of_nonneg_right he4 this
            _ ≤ 1.000001 * (1.2365e-4 * (1.0439 * (T'.sigmaFlat m * T'.psi0 (m + 1)))) := by
                linarith
      _ ≤ 1.3e-4 * (T'.sigmaFlat m * T'.psi0 (m + 1)) := by linarith
  have hWsum : ∀ n, n + 1 ≤ k → ∑ i ∈ Finset.range n, T'.sigmaFlat i * T'.psi0 (i + 1) ≤
      1.31e-4 * (T'.sigmaFlat n * T'.psi0 (n + 1)) := by
    intro n
    induction n with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, zero_add]
      exact mul_nonneg (by norm_num) (mul_pos (hσpos 0 (by omega)) (hψpos 0 (by omega))).le
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hW (m + 1) (by omega) hm
      rw [Nat.add_sub_cancel] at h2
      have : 0 ≤ T'.sigmaFlat (m + 1) * T'.psi0 (m + 1 + 1) :=
        (mul_pos (hσpos (m + 1) (by omega)) (hψpos (m + 1) (by omega))).le
      nlinarith
  have hmid := hWsum (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at hmid
  refine ⟨htail, hmid, ?_⟩
  have hsplit : ∑ i ∈ Finset.range k, T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) =
      (∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) +
        T'.sigmaFlat (k - 1) * T'.psi0 k := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Finset.sum_range_succ, show k - 1 + 1 = k by omega]
    congr 1
    have : Finset.Ico (k - 1) k = {k - 1} := by
      rw [show k = (k - 1) + 1 by omega, Nat.add_sub_cancel]; simp
    rw [this, Finset.sum_singleton, show k - 1 + 1 = k by omega]
  rw [hsplit]
  have hdeep : ∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) ≤
      1.0005 * ∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i * T'.psi0 (i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i < k := by have := Finset.mem_range.1 hi; omega
    have := mul_le_mul_of_nonneg_left (htail i hik) (hσpos i hik.le).le
    linarith
  have hpos : 0 ≤ T'.sigmaFlat (k - 1) * T'.psi0 k := by
    have := hψpos (k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at this
    exact (mul_pos (hσpos (k - 1) (by omega)) this).le
  nlinarith

/-- The steering scale of the next stage is large and the amplitude scales are well separated. -/
theorem steerSched_scale_bounds {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n)
    (hnorm : κ * T.base.A0 = 1e5) (hk : 1 ≤ k) :
    (17000 : ℝ) ≤ T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) ∧
    (2 ≤ k → (9e15 : ℝ) ≤ T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.sqrt (T.frakA (k - 1)) ≤ 1.8904e-12 * Real.sqrt (T.frakA k) := by
  obtain ⟨_, hfloor, hρm, hA1, _, hkey2⟩ := frakA_steerSched_growth T k hApos hρ28 hnorm hk
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  obtain ⟨hρk, hmulk⟩ := hρm k hk le_rfl
  have hθ2 : T.steerSched 2 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left le_rfl]
  have hθge3 : ∀ m, 3 ≤ m → T.steerSched m = 55.2 * T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.rho (m - 1) ^
      (-(1 / 2 : ℝ)) := by
    intro m hm; unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]
  obtain ⟨hθlo, -⟩ := chain_drive_man_budget_aux_sqrt2
  have hσ : Real.sqrt (T.frakA (k - 1)) ≤ 1.8904e-12 * Real.sqrt (T.frakA k) := by
    have h1 : (2.8e23 : ℝ) * T.frakA (k - 1) ≤ T.frakA k := by
      rw [hmulk]; have := hfpos (k - 1) (by omega); nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num)] at h2
    have h3 : (5.29e11 : ℝ) ≤ Real.sqrt 2.8e23 := by cega
    have h4 := Real.sqrt_nonneg (T.frakA (k - 1))
    nlinarith
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk' : k = 1 := by omega
    subst hk'
    have h16 : (55000 : ℝ) ≤ T.frakA 1 ^ (1 / 6 : ℝ) := by
      have h2 : (55000 : ℝ) ≤ (2.8e28 : ℝ) ^ (1 / 6 : ℝ) := by cega
      exact h2.trans (Real.rpow_le_rpow (by norm_num) hA1 (by norm_num))
    refine ⟨?_, fun h ↦ absurd h (by omega), hσ⟩
    rw [hθ2]; nlinarith
  · have hVm : T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) =
        55.2 * T.frakA (k - 1) ^ (1 / 2 : ℝ) := by
      have ham := hfpos k le_rfl
      have hamm := hfpos (k - 1) (by omega)
      have hρp : 0 < T.rho k := lt_of_lt_of_le (by norm_num) hρk
      rw [hθge3 (k + 1) (by omega), Nat.add_sub_cancel]
      have h1 : T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (1 / 6 : ℝ) = T.frakA k ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add ham]; norm_num
      have h2 : T.frakA k ^ (1 / 2 : ℝ) = T.frakA (k - 1) ^ (1 / 2 : ℝ) * T.rho k ^
          (1 / 2 : ℝ) := by
        rw [hmulk]; exact Real.mul_rpow hamm.le hρp.le
      have h3 : T.rho k ^ (1 / 2 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) = 1 := by cas
      calc 55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) * T.frakA k ^ (1 / 6 : ℝ)
          = 55.2 * (T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (1 / 6 : ℝ)) * T.rho k ^
            (-(1 / 2 : ℝ)) := by ring
        _ = 55.2 * (T.frakA (k - 1) ^ (1 / 2 : ℝ) * T.rho k ^ (1 / 2 : ℝ)) * T.rho k ^
            (-(1 / 2 : ℝ)) := by rw [h1, h2]
        _ = 55.2 * T.frakA (k - 1) ^ (1 / 2 : ℝ) *
            (T.rho k ^ (1 / 2 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ))) := by ring
        _ = 55.2 * T.frakA (k - 1) ^ (1 / 2 : ℝ) := by rw [h3, mul_one]
    have hmono : ∀ n, 1 ≤ n → n ≤ k → T.frakA 1 ≤ T.frakA n := by
      intro n hn1 hn
      induction n with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · subst hm0; exact le_rfl
        · have := ih hm1 (by omega)
          obtain ⟨hρ, hmul⟩ := hρm (m + 1) (by omega) hn
          rw [Nat.add_sub_cancel] at hmul
          have := hfpos m (by omega)
          nlinarith
    have hak : (2.8e28 : ℝ) ≤ T.frakA (k - 1) := hA1.trans (hmono (k - 1) (by omega) (by omega))
    have h12 : (1.673e14 : ℝ) ≤ T.frakA (k - 1) ^ (1 / 2 : ℝ) := by
      have h2 : (1.673e14 : ℝ) ≤ (2.8e28 : ℝ) ^ (1 / 2 : ℝ) := by cega
      exact h2.trans (Real.rpow_le_rpow (by norm_num) hak (by norm_num))
    rw [hVm]
    refine ⟨by nlinarith, fun _ ↦ by nlinarith, hσ⟩

/-- Every layer frequency up to `k` is at least `exp 316` once the base frequency is large. -/
theorem log_N_ge_of_stateCore {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (hSR : T.StateCore k) (hsmall : Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1))
    (hnorm : κ * T.base.A0 = 1e5) :
    (316 : ℝ) ≤ Real.log (T.N k) ∧ T.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 := by
  have h1 : (316 : ℝ) ≤ Real.log (T.N 1) := by
    have h := hsmall
    rw [hnorm] at h
    have : (316 : ℝ) ≤ Real.sqrt 1e5 := by cega
    linarith
  have hlog : ∀ n, 1 ≤ n → n ≤ k → (316 : ℝ) ≤ Real.log (T.N n) := by
    intro n hn1 hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · subst hm0; exact h1
      · have := ih hm1 (by omega)
        have h2 := (hSR.S7_gauge m hm1 hn).2.2.2
        linarith
  have hL := hlog k hk le_rfl
  refine ⟨hL, ?_⟩
  have hNpos : 0 < T.N k := by
    unfold TowerData.N; rw [ite_eq_right (by omega)]; unfold LayerParams.N; exact Real.exp_pos _
  rw [Real.rpow_def_of_pos hNpos]
  have h2 : Real.log (T.N k) * (-(1 / 2 : ℝ)) ≤ -158 := by linarith
  refine (Real.exp_le_exp.2 h2).trans ?_
  rw [Real.exp_neg]
  have h3 : (1e15 : ℝ) ≤ Real.exp 158 := by cega
  rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) h3

/-- The previous amplitude and shear rate are small against the lever scale of stage `k + 1`. -/
theorem aflat_prev_small_of_lever {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n)
    (hnorm : κ * T.base.A0 = 1e5) (hlay : ∀ i ≤ k, 0 < T'.Aflat i ∧ T'.Aflat i = T.Aflat i)
    (hσ : ∀ i, i ≤ k → T'.sigmaFlat i = Real.sqrt (T.frakA i)) (hσkpos : 0 < T'.sigmaFlat k)
    (hlev_lo : Real.exp (-0.041) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.sigmaFlat k * T'.psi0 (k + 1)) :
    T'.Aflat (k - 1) ≤ 3.6e-14 * T'.Aflat k * T'.psi0 (k + 1) ∧
    T'.sigmaFlat (k - 1) ≤ 0.02 * (T'.sigmaFlat k * T'.psi0 (k + 1)) := by
  obtain ⟨hA0, hfloor, hρm, hA1, -, -⟩ := frakA_steerSched_growth T k hApos hρ28 hnorm hk
  obtain ⟨hV1, -, -⟩ := steerSched_scale_bounds T k hApos hρ28 hnorm hk
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  have h958 : (0.958 : ℝ) ≤ Real.exp (-0.041) := by
    have := Real.add_one_le_exp (-(0.041 : ℝ)); linarith
  set W : ℝ := T'.sigmaFlat k * T'.psi0 (k + 1) with hWdef
  set Vk : ℝ := T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) with hVkdef
  have hVk0 : 0 ≤ Vk := by linarith [hV1]
  have hW : 0.958 * Vk ≤ W := (mul_le_mul_of_nonneg_right h958 hVk0).trans hlev_lo
  have hfr : ∀ i, i ≤ k → T.frakA i = κ * T'.Aflat i := fun i hi ↦ by rw [(hlay i hi).2]; rfl
  have hκ : 0 < κ := by
    by_contra hn
    nlinarith [hfpos k le_rfl, hfr k le_rfl, (hlay k le_rfl).1]
  have hσk : T'.sigmaFlat k = Real.sqrt (T.frakA k) := hσ k le_rfl
  have hσk1 : T'.sigmaFlat (k - 1) = Real.sqrt (T.frakA (k - 1)) := hσ (k - 1) (by omega)
  have hθ2 : T.steerSched 2 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left le_rfl]
  obtain ⟨hθlo, -⟩ := chain_drive_man_budget_aux_sqrt2
  have hVm : 2 ≤ k → Vk = 55.2 * Real.sqrt (T.frakA (k - 1)) := by
    intro hk2
    obtain ⟨hρk, hmulk⟩ := hρm k hk le_rfl
    have hθge3 : T.steerSched (k + 1) = 55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^
        (-(1 / 2 : ℝ)) := by
      unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have hρp : 0 < T.rho k := lt_of_lt_of_le (by norm_num) hρk
    rw [hVkdef, hθge3, Real.sqrt_eq_rpow]
    have h1 : T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (1 / 6 : ℝ) = T.frakA k ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (hfpos k le_rfl)]; norm_num
    have h2 : T.frakA k ^ (1 / 2 : ℝ) = T.frakA (k - 1) ^ (1 / 2 : ℝ) * T.rho k ^ (1 / 2 : ℝ) := by
      rw [hmulk]; exact Real.mul_rpow (hfpos (k - 1) (by omega)).le hρp.le
    have h3 : T.rho k ^ (1 / 2 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) = 1 := by cas
    calc 55.2 * T.frakA k ^ (1 / 3 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ)) * T.frakA k ^ (1 / 6 : ℝ)
        = 55.2 * (T.frakA k ^ (1 / 3 : ℝ) * T.frakA k ^ (1 / 6 : ℝ)) * T.rho k ^
          (-(1 / 2 : ℝ)) := by ring
      _ = 55.2 * (T.frakA (k - 1) ^ (1 / 2 : ℝ) * T.rho k ^ (1 / 2 : ℝ)) * T.rho k ^
          (-(1 / 2 : ℝ)) := by rw [h1, h2]
      _ = 55.2 * T.frakA (k - 1) ^ (1 / 2 : ℝ) *
          (T.rho k ^ (1 / 2 : ℝ) * T.rho k ^ (-(1 / 2 : ℝ))) := by ring
      _ = 55.2 * T.frakA (k - 1) ^ (1 / 2 : ℝ) := by rw [h3, mul_one]
  constructor
  · suffices h : T.frakA (k - 1) ≤ 3.6e-14 * T.frakA k * T'.psi0 (k + 1) by
      rw [hfr (k - 1) (by omega), hfr k le_rfl] at h
      have := (hlay k le_rfl).1
      nlinarith
    have hakψ : T.frakA k * T'.psi0 (k + 1) = T'.sigmaFlat k * W := by grind
    rw [mul_assoc, hakψ]
    have hσV : 0.958 * (T'.sigmaFlat k * Vk) ≤ T'.sigmaFlat k * W := by nlinarith [hσkpos]
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk' : k = 1 := by omega
      subst hk'
      rw [Nat.sub_self, hA0]
      have h23 : T'.sigmaFlat 1 * Vk = 0.45 / Real.sqrt 2 * T.frakA 1 ^ (2 / 3 : ℝ) := by
        rw [hVkdef, hθ2, hσk, Real.sqrt_eq_rpow]
        have : T.frakA 1 ^ (1 / 2 : ℝ) * T.frakA 1 ^ (1 / 6 : ℝ) = T.frakA 1 ^ (2 / 3 : ℝ) := by cas
        rw [← this]; ring
      have h9 : (9.217e18 : ℝ) ≤ T.frakA 1 ^ (2 / 3 : ℝ) := by
        have h2 : (9.217e18 : ℝ) ≤ (2.8e28 : ℝ) ^ (2 / 3 : ℝ) := by cega
        exact h2.trans (Real.rpow_le_rpow (by norm_num) hA1 (by norm_num))
      rw [h23] at hσV
      have hθp : (0 : ℝ) ≤ 0.45 / Real.sqrt 2 := by linarith
      have hm : 0.3181 * 9.217e18 ≤ 0.45 / Real.sqrt 2 * T.frakA 1 ^ (2 / 3 : ℝ) :=
        mul_le_mul hθlo h9 (by norm_num) hθp
      linarith
    · obtain ⟨hρk, hmulk⟩ := hρm k hk le_rfl
      have hamm := hfpos (k - 1) (by omega)
      have hVm := hVm hk2
      have hsk : 5.29e11 * Real.sqrt (T.frakA (k - 1)) ≤ T'.sigmaFlat k := by
        rw [hσk]
        have h1 : (2.8e23 : ℝ) * T.frakA (k - 1) ≤ T.frakA k := by rw [hmulk]; nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num)] at h2
        have h3 : (5.29e11 : ℝ) ≤ Real.sqrt 2.8e23 := by cega
        nlinarith [Real.sqrt_nonneg (T.frakA (k - 1))]
      have hs0 : 0 ≤ Real.sqrt (T.frakA (k - 1)) := Real.sqrt_nonneg _
      have hss : Real.sqrt (T.frakA (k - 1)) * Real.sqrt (T.frakA (k - 1)) = T.frakA (k - 1) :=
        Real.mul_self_sqrt hamm.le
      rw [hVm] at hσV
      have h1 : 5.29e11 * Real.sqrt (T.frakA (k - 1)) * Real.sqrt (T.frakA (k - 1)) ≤
          T'.sigmaFlat k * Real.sqrt (T.frakA (k - 1)) :=
        mul_le_mul_of_nonneg_right hsk hs0
      rw [mul_assoc, hss] at h1
      have h2 : 0.958 * (T'.sigmaFlat k * (55.2 * Real.sqrt (T.frakA (k - 1)))) =
          0.958 * 55.2 * (T'.sigmaFlat k * Real.sqrt (T.frakA (k - 1))) := by ring
      rw [h2] at hσV
      linarith
  · rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk' : k = 1 := by omega
      subst hk'
      rw [hσk1, Nat.sub_self, hA0]
      have h316 : Real.sqrt 1e5 ≤ 316.3 := by cega
      nlinarith [hV1]
    · rw [hσk1]
      rw [hVm hk2] at hW
      nlinarith [Real.sqrt_nonneg (T.frakA (k - 1))]

/-- Pythagoras in the frame of a unit vector `w`. -/
theorem chain_drive_man_budget_aux_parseval (v w : R2) (hw : ‖w‖ = 1) :
    ‖v‖ ^ 2 = inner ℝ v w ^ 2 + inner ℝ (perp v) w ^ 2 := by
  rw [normSq_coord, inner_coord, inner_coord]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← normSq_coord, hw]; norm_num
  have hp0 : perp v 0 = -(v 1) := by simp [perp, e]
  have hp1 : perp v 1 = v 0 := by simp [perp, e]
  rw [hp0, hp1]
  nlinarith [hw2]

end Tower
end BoussinesqBlowup
