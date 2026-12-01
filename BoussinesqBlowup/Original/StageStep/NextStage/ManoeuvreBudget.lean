/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Original.StageStep.NextStage.ManoeuvreBudget.AngleFan
public import BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt

/-!
# The manoeuvre budget

Bounds the budget of the drive during the manoeuvre in units of the slow rate
(`chain_drive_man_budget`): `ManoeuvreBudget`, `ManoeuvreFan` and `ManoeuvreLevel` hold on
`[manStart, U]` and the parent's tilt stays below `π / 2`. The fan sums of rates times tilts are
dominated by their last term (`psi0_fan_sums_of_schedule`), the frequencies have `log N ≥ 316`
(`log_N_ge_of_stateCore`), and the previous amplitude and shear rate are small against the lever
scale (`aflat_prev_small_of_lever`). The rate bound combines the three terms of the log rate of the
parent's gradient with the relative rate of the child's coefficients
(`chain_drive_man_budget_aux_rate1`, `chain_drive_man_budget_aux_rate2`). Well formedness up the
tower is in `BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.WellFormed`, and the child's flat
value and the angle fan in `BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget.AngleFan`.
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

/-- The fan sums of rates times tilts are dominated by their last term. -/
private theorem chain_drive_man_budget_aux_fanSum {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    (∀ i, i < k → ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) ≤ 1.0005 * T'.psi0 (i + 1)) ∧
    (∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i * T'.psi0 (i + 1)) ≤
      1.31e-4 * (T'.sigmaFlat (k - 1) * T'.psi0 k) ∧
    (∑ i ∈ Finset.range k, T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) ≤
      1.00014 * (T'.sigmaFlat (k - 1) * T'.psi0 k) := by
  obtain ⟨hκ, hk, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hθb, _, hψold, -, -⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨hbuilt, -, -, -, -, -, hσ⟩ :=
    chain_drive_man_budget_aux_link NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨hsz1, hsz2, hsz3, -, -, -, -, -, -, hρ, -⟩ :=
    TowerEstimates.TowerData.schedule_sizes T k Cg hD.state
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hD.state.1.t_mono
  exact psi0_fan_sums_of_schedule T T' k hk hD.state.1.Aflat_pos hD.base.normalisation
      hsz1 hsz2 hsz3 hρ
    (fun m hm ↦ (hθb m hm).1) (fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2) (fun i hi ↦ (hψold i hi).1)
    (fun i hi ↦ (hσ i hi).2) hbuilt

/-- The geometry of the fan: unit wave vectors, and `sin (φ_i - φ_k) ≤ 0.312 ∑ psi0` with the angles
ordered. -/
private theorem chain_drive_man_budget_aux_geom {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) (u : ℝ) (hu : u ∈ Icc (T.t k) ts) :
    ∀ i, i < k →
      |inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| ≤ 0.312 * ∑ j ∈ Finset.Ico i k,
          T'.psi0 (j + 1) ∧
      |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u))| ≤ 1 ∧
      Real.sin (T'.phiAng i u - T'.phiAng k u) ≤ 0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) ∧
      0 ≤ T'.phiAng i u - T'.phiAng k u := by
  obtain ⟨-, -, -, hnorm, -, -⟩ :=
    chain_drive_classfacts_aux_units NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec u hu
  have hstep := chain_drive_classfacts_aux_fanstep NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
      ts hts hrec u hu
  obtain ⟨-, hδ, hord, hψb, -⟩ :=
    chain_drive_man_budget_aux_fan NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
        hts hrec hms u hu
  intro i hi
  have hchord : ∀ j, j < k → ‖unitVec (T'.xi j u) - unitVec (T'.xi (j + 1) u)‖ ≤
      0.312 * T'.psi0 (j + 1) := by
    intro j hj
    have hp : 0 ≤ 0.312 * T'.psi0 (j + 1) := by have := (hψb j hj).1; positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hp two_ne_zero).1 (hstep j hj)
  have hpoly : ∀ n, i ≤ n → n ≤ k → ‖unitVec (T'.xi i u) - unitVec (T'.xi n u)‖ ≤
      ∑ j ∈ Finset.Ico i n, 0.312 * T'.psi0 (j + 1) := by
    intro n hin hnk
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ m him ih =>
      rw [Finset.sum_Ico_succ_top him]
      calc ‖unitVec (T'.xi i u) - unitVec (T'.xi (m + 1) u)‖
          ≤ ‖unitVec (T'.xi i u) - unitVec (T'.xi m u)‖ + ‖unitVec (T'.xi m u) -
            unitVec (T'.xi (m + 1) u)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add (ih (by omega)) (hchord m (by omega))
  have hE : ‖unitVec (T'.xi i u) - unitVec (T'.xi k u)‖ ≤ 0.312 * ∑ j ∈ Finset.Ico i k,
      T'.psi0 (j + 1) := by
    rw [Finset.mul_sum]; exact hpoly k hi.le le_rfl
  have huk : ‖unitVec (T'.xi k u)‖ = 1 := hnorm k le_rfl
  have hui : ‖unitVec (T'.xi i u)‖ = 1 := hnorm i hi.le
  have htel : ∀ n, i ≤ n → n ≤ k → T'.phiAng i u - T'.phiAng n u ≤ ∑ j ∈ Finset.Ico i n,
      0.312 * T'.psi0 (j + 1) := by
    intro n hin hnk
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ m him ih =>
      rw [Finset.sum_Ico_succ_top him]
      have h1 := ih (by omega)
      have h2 := hδ m (by omega)
      have h3 := h2.2.2
      rw [h2.1] at h3
      linarith
  have hx0 : 0 ≤ T'.phiAng i u - T'.phiAng k u := by have := (hord i hi).1; linarith
  have hxE : T'.phiAng i u - T'.phiAng k u ≤ 0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) := by
    rw [Finset.mul_sum]; exact htel k hi.le le_rfl
  refine ⟨?_, ?_, (Real.sin_le hx0).trans hxE, hx0⟩
  · have h := (chain_drive_classfacts_aux_perp (unitVec (T'.xi i u)) (unitVec (T'.xi k u))).2.2.2
    rw [huk, one_pow, mul_one] at h
    have h2 := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2.trans hE
  · have := abs_real_inner_le_norm (unitVec (T'.xi i u)) (unitVec (T'.xi k u))
    rw [hui, huk, mul_one] at this; exact this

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

/-- The scheduled slow rate is at least `17000`, at least `9e15` from stage `2` on, and the rates
separate by `1.8904e-12`. -/
private theorem chain_drive_man_budget_aux_Vk {κ : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ}
    (T : TowerData κ Pr) (k : ℕ)
    (hS : T.State Cg k) (hB : T.BaseOK) (hk : 1 ≤ k) :
    (17000 : ℝ) ≤ T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) ∧
    (2 ≤ k → (9e15 : ℝ) ≤ T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.sqrt (T.frakA (k - 1)) ≤ 1.8904e-12 * Real.sqrt (T.frakA k) := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  exact steerSched_scale_bounds T k hS.1.Aflat_pos
      (TowerEstimates.TowerData.schedule_sizes T k Cg hS).2.2.2.2.2.2.2.2.2.1
      hB.normalisation hk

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

/-- The parent's frequency has `log N ≥ 316` and `N^(-1/2) ≤ 1e-15`. -/
private theorem chain_drive_man_budget_aux_Nk {κ : ℝ} {Pr : Profiles}
    (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ) (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) :
    (316 : ℝ) ≤ Real.log (T.N k) ∧ T.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 :=
  log_N_ge_of_stateCore T k hD.hk hD.state.1.toStateCore hD.basesmall.2.2 hD.base.normalisation

/-- The budget `ManoeuvreBudget` on `[manStart, U]` while `|C| ≤ 7`. -/
private theorem chain_drive_man_budget_aux_budget {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7) :
    ManoeuvreBudget Cε T' k (T'.manStart (k + 1)) U := by
  obtain ⟨hκ, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hσsum, hεkσ, hψk,
      hψ0, hσpos1, hεold, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσkpos, hσ⟩ :=
    chain_drive_man_budget_aux_link NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ :=
    chain_drive_man_budget_aux_link2 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨_, hfloor, hρm, _, hkey1, hkey2⟩ :=
    chain_drive_man_budget_aux_sched T k hD.state hD.base hk
  obtain ⟨hV1, hV2, hσratio⟩ := chain_drive_man_budget_aux_Vk T k hD.state hD.base hk
  obtain ⟨-, hNr⟩ := chain_drive_man_budget_aux_Nk NStar Cg Cε Nrow Kexp T k βnext hD
  obtain ⟨-, hWsum, hfs⟩ :=
    chain_drive_man_budget_aux_fanSum NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec hms
  have herr := chain_drive_classfacts_aux_err0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec
  obtain ⟨hscal1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hSR.t_mono
  obtain ⟨he4, _, he41, _, _, _, _⟩ := chain_drive_man_budget_aux_expnum
  have hNeq : T'.N k = T.N k := (hscal1 k le_rfl).2.2.2.1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.sigmaFlat k * T'.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.sigmaFlat (k - 1) * T'.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.steerSched k * T.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i := ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  have hWpos : 0 < W := by rw [hWdef]; exact mul_pos hσkpos hψ0'
  have hW1le : W1 ≤ Real.exp 4e-7 * Vk1 := by grind
  have hVkle : Vk ≤ 1.0428 * W := by
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left hlev_lo (Real.exp_pos 0.041).le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right he41 hWpos.le)
  have hϖ' : Real.exp (-(5e-7 : ℝ)) * W ≤ T'.varpiS k := by
    rw [hWdef, mul_comm (T'.sigmaFlat k)]; exact hϖ
  have he5' : (0.9999995 : ℝ) ≤ Real.exp (-(5e-7 : ℝ)) := by
    have := Real.add_one_le_exp (-(5e-7 : ℝ)); linarith
  have hϖW : 0.9999995 * W ≤ T'.varpiS k := (mul_le_mul_of_nonneg_right he5' hWpos.le).trans hϖ'
  have hE : E ≤ 5e-6 := by rw [hEdef]; exact herr
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hεold i (Finset.mem_range.1 hi)).1 (hσ i (Finset.mem_range.1 hi).le).2.le
  have hratio : W1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * (1.000001 * (1.0428 * W)) := by
    have hV : Vk1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * Vk := by
      split_ifs with h1
      · subst h1; rw [hVk1def, hVkdef]; exact hkey1
      · rw [hVk1def, hVkdef]; exact hkey2 k (by omega) le_rfl
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hVk1nn : 0 ≤ Vk1 := by
      rw [hVk1def]
      exact mul_nonneg ((chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c
          T' t₁ hrun ts hts hrec).1 k (by omega)).1
        (Real.rpow_nonneg (by linarith [hfloor (k - 1) (by omega)]) _)
    calc W1 ≤ Real.exp 4e-7 * Vk1 := hW1le
      _ ≤ 1.000001 * Vk1 := mul_le_mul_of_nonneg_right he4 hVk1nn
      _ ≤ 1.000001 * ((if k = 1 then 1.2365e-4 else 1.9e-12) * (1.0428 * W)) := by
          refine mul_le_mul_of_nonneg_left
              (hV.trans (mul_le_mul_of_nonneg_left hVkle hc)) (by norm_num)
      _ = _ := by ring
  have hWbig : (if k = 1 then (16286 : ℝ) else 8.6e15) ≤ W := by
    have h958 : (0.958 : ℝ) ≤ Real.exp (-0.041) := by
      have := Real.add_one_le_exp (-(0.041 : ℝ)); linarith
    split_ifs with h1
    · have : 0.958 * 17000 ≤ Real.exp (-0.041) * Vk := mul_le_mul h958 hV1 (by norm_num)
          (Real.exp_pos _).le
      linarith
    · have : 0.958 * 9e15 ≤ Real.exp (-0.041) * Vk := mul_le_mul h958 (hV2 (by omega)) (by norm_num)
          (Real.exp_pos _).le
      linarith
  intro u hu
  have hut : u ∈ Icc (T.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
  obtain ⟨hΩ, _, _, _, _, _, _, _⟩ :=
    chain_drive_man_budget_aux_windows NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec u hut
  have hgeom := chain_drive_man_budget_aux_geom NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts hrec hms u hut
  obtain ⟨hfan1, -, -, -, -⟩ :=
    chain_drive_man_budget_aux_fan NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
        hts hrec hms u hut
  refine ⟨hcapU u hu, fun i hi ↦ (hfan1 i hi).2.1, ?_, ?_⟩
  · have hsum : ∑ i ∈ Finset.range k, (|T'.Omega i u| *
        |2 * inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) * inner ℝ (unitVec (T'.xi i u))
            (perp (unitVec (T'.xi k u)))| +
        2 * T'.epsJ Cε i * T'.sigmaFlat i) ≤
        1.64112 * (∑ i ∈ Finset.range k, T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) +
            2 * E := by
      rw [hEdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik := Finset.mem_range.1 hi
      obtain ⟨hperp, hcos, -, -⟩ := hgeom i hik
      have hΩi := hΩ i hik
      have hab : |2 * inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
          inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| ≤
            2 * (0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) := by
        rw [abs_mul, abs_mul, abs_two]
        have h1 := mul_le_mul hcos hperp (abs_nonneg _) zero_le_one
        linarith
      have hσi := (hσ i hik.le).2
      have h2 : |T'.Omega i u| * |2 * inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
          inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| ≤
          (2.63 * T'.sigmaFlat i) * (2 * (0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1))) :=
        mul_le_mul hΩi hab (abs_nonneg _) (by positivity)
      linarith
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hεσ : 2 * T'.epsJ Cε k * T'.sigmaFlat k ≤ 5.94e-14 * W := by
      have h1 : T'.epsJ Cε k * T'.sigmaFlat k ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2 * T'.sigmaFlat k :=
        mul_le_mul_of_nonneg_right hεk hσkpos.le
      have h2 : 2.7e-4 * T'.psi0 (k + 1) ^ 2 * T'.sigmaFlat k = 2.7e-4 * T'.psi0 (k + 1) * W := by
        rw [hWdef]; ring
      rw [h2] at h1
      have h3 : 2.7e-4 * T'.psi0 (k + 1) * W ≤ 2.7e-4 * 1.1e-10 * W := by
        have := mul_le_mul_of_nonneg_right hψsmall hWpos.le
        have h4 : 2.7e-4 * T'.psi0 (k + 1) * W = 2.7e-4 * (T'.psi0 (k + 1) * W) := by ring
        rw [h4]; linarith
      linarith
    split_ifs at hratio hWbig hc with h1
    · rw [ite_eq_left h1]
      linarith [hsum, hfs, hratio, hWbig, hεσ, hE, hϖW]
    · rw [ite_eq_right h1]
      linarith [hsum, hfs, hratio, hWbig, hεσ, hE, hϖW]
  · have hσall : ∑ i ∈ Finset.range k, T'.sigmaFlat i ≤ (1 + 1.1e-5) * T'.sigmaFlat (k - 1) := by
      have hsplit : ∑ i ∈ Finset.range k, T'.sigmaFlat i =
          (∑ i ∈ Finset.range (k - 1), T'.sigmaFlat i) + T'.sigmaFlat (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
      rw [hsplit]; linarith
    have hσk1 : T'.sigmaFlat (k - 1) ≤ 1.8904e-12 * T'.sigmaFlat k := by
      rw [(hσ (k - 1) (by omega)).1, (hσ k le_rfl).1]; exact hσratio
    have hsumΩ : ∑ i ∈ Finset.range k, (|T'.Omega i u| + 2 * T'.epsJ Cε i * T'.sigmaFlat i) ≤
        2.63 * ((1 + 1.1e-5) * (1.8904e-12 * T'.sigmaFlat k)) + 2 * E := by
      rw [Finset.sum_add_distrib, hEdef, Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.range k, |T'.Omega i u| ≤ ∑ i ∈ Finset.range k,
          2.63 * T'.sigmaFlat i :=
        Finset.sum_le_sum fun i hi ↦ hΩ i (Finset.mem_range.1 hi)
      rw [← Finset.mul_sum] at h1
      have h2 : 2.63 * ∑ i ∈ Finset.range k, T'.sigmaFlat i ≤
          2.63 * ((1 + 1.1e-5) * (1.8904e-12 * T'.sigmaFlat k)) :=
        mul_le_mul_of_nonneg_left (hσall.trans (mul_le_mul_of_nonneg_left hσk1 (by norm_num)))
          (by norm_num)
      have h3 : ∑ i ∈ Finset.range k, 2 * T'.epsJ Cε i * T'.sigmaFlat i = ∑ i ∈ Finset.range k,
          2 * (T'.epsJ Cε i * T'.sigmaFlat i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h3]; linarith
    have hNr' : T'.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 := by rw [hNeq]; exact hNr
    have hNr0 : 0 ≤ T'.N k ^ (-(1 / 2 : ℝ)) := by
      rw [hNeq]; exact Real.rpow_nonneg
          (by unfold TowerData.N; rw [ite_eq_right (by omega)]; unfold LayerParams.N;
               exact (Real.exp_pos _).le) _
    have hterm4 : 49 * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ))) / T'.psi0 (k + 1) ≤
        1.33e-17 * W := by
      rw [div_le_iff₀ hψ0']
      have h1 : T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ)) ≤
          (2.7e-4 * T'.psi0 (k + 1) ^ 2) * T'.sigmaFlat k * 1e-15 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hεk hσkpos.le) hNr' hNr0 (by positivity)
      have h2 : (2.7e-4 * T'.psi0 (k + 1) ^ 2) * T'.sigmaFlat k * 1e-15 =
          1.323e-17 / 49 * (T'.psi0 (k + 1) * W) := by
        rw [hWdef]; ring
      have h0 : 0 ≤ T'.psi0 (k + 1) * W := by positivity
      calc 49 * (T'.epsJ Cε k * T'.sigmaFlat k * T'.N k ^ (-(1 / 2 : ℝ)))
          ≤ 49 * (1.323e-17 / 49 * (T'.psi0 (k + 1) * W)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by norm_num)
        _ = 1.323e-17 * (T'.psi0 (k + 1) * W) := by ring
        _ ≤ 1.33e-17 * (T'.psi0 (k + 1) * W) := mul_le_mul_of_nonneg_right (by norm_num) h0
        _ = 1.33e-17 * W * T'.psi0 (k + 1) := by ring
    have hterm1 : T'.psi0 (k + 1) * (T'.epsJ Cε k * T'.sigmaFlat k) ≤ 3e-14 * W := by
      have h1 : T'.epsJ Cε k * T'.sigmaFlat k ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2 * T'.sigmaFlat k :=
        mul_le_mul_of_nonneg_right hεk hσkpos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hψ0'.le
      have h3 : T'.psi0 (k + 1) * (2.7e-4 * T'.psi0 (k + 1) ^ 2 * T'.sigmaFlat k) =
          2.7e-4 * T'.psi0 (k + 1) ^ 2 * W := by rw [hWdef]; ring
      rw [h3] at h2
      have h4 : T'.psi0 (k + 1) ^ 2 ≤ 1.1e-10 ^ 2 := pow_le_pow_left₀ hψ0'.le hψsmall 2
      have h5 : 2.7e-4 * T'.psi0 (k + 1) ^ 2 * W ≤ 2.7e-4 * 1.1e-10 ^ 2 * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hWpos.le
      linarith
    have hmain : T'.psi0 (k + 1) * ∑ i ∈ Finset.range k,
        (|T'.Omega i u| + 2 * T'.epsJ Cε i * T'.sigmaFlat i) ≤
        4.9719e-12 * W + 2 * 1.1e-10 * E := by
      have h := mul_le_mul_of_nonneg_left hsumΩ hψ0'.le
      have h2 : T'.psi0 (k + 1) * (2.63 * ((1 + 1.1e-5) * (1.8904e-12 * T'.sigmaFlat k)) + 2 * E) =
          2.63 * (1 + 1.1e-5) * 1.8904e-12 * W + 2 * T'.psi0 (k + 1) * E := by rw [hWdef]; ring
      rw [h2] at h
      have h3 : 2 * T'.psi0 (k + 1) * E ≤ 2 * 1.1e-10 * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψsmall (by norm_num)) hE0
      linarith
    rw [mul_add]
    split_ifs at hWbig with h1
    · rw [ite_eq_left h1]; linarith [hmain, hterm1, hterm4, hWbig, hE, hE0, hϖW]
    · rw [ite_eq_right h1]; linarith [hmain, hterm1, hterm4, hWbig, hE, hE0, hϖW]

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

/-- `Aflat (k - 1) ≤ 3.6e-14 Aflat k psi0 (k + 1)` and
`sigmaFlat (k - 1) ≤ 0.02 sigmaFlat k psi0 (k + 1)`. -/
theorem chain_drive_man_budget_aux_rho {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) :
    T'.Aflat (k - 1) ≤ 3.6e-14 * T'.Aflat k * T'.psi0 (k + 1) ∧
    T'.sigmaFlat (k - 1) ≤ 0.02 * (T'.sigmaFlat k * T'.psi0 (k + 1)) := by
  obtain ⟨hκ, hk, -, -, -, -, -, -, -, hlay, -⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨-, hlev_lo, -, -, -, hσkpos, hσ⟩ :=
    chain_drive_man_budget_aux_link NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  exact aflat_prev_small_of_lever T T' k hk hD.state.1.Aflat_pos
    (TowerEstimates.TowerData.schedule_sizes T k Cg hD.state).2.2.2.2.2.2.2.2.2.1
      hD.base.normalisation
    (fun i hi ↦ ⟨(hlay i hi).1, (hlay i hi).2.1⟩) (fun i hi ↦ (hσ i hi).1) hσkpos hlev_lo

/-- Pythagoras in the frame of a unit vector `w`. -/
theorem chain_drive_man_budget_aux_parseval (v w : R2) (hw : ‖w‖ = 1) :
    ‖v‖ ^ 2 = inner ℝ v w ^ 2 + inner ℝ (perp v) w ^ 2 := by
  rw [normSq_coord, inner_coord, inner_coord]
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← normSq_coord, hw]; norm_num
  have hp0 : perp v 0 = -(v 1) := by simp [perp, e]
  have hp1 : perp v 1 = v 0 := by simp [perp, e]
  rw [hp0, hp1]
  nlinarith [hw2]

/-- The three terms of the log rate of the parent's gradient (equation (9.9) of the book) in units
of `W = sigmaFlat k psi0 (k + 1)` and `W₁ = sigmaFlat (k - 1) psi0 k`: at most
`3e-14 W + 0.82068 W₁` plus the jet error terms. -/
theorem chain_drive_man_budget_aux_rate1 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U,
      ‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
          (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) ≤
        1.36e-13 * (T'.sigmaFlat k * T'.psi0 (k + 1)) +
          0.82068 * (T'.sigmaFlat (k - 1) * T'.psi0 k) +
          3.68e-10 * (T'.sigmaFlat k * T'.psi0 (k + 1)) ∧
      T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.Omega i u| *
            |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) * inner ℝ (unitVec (T'.xi i u))
                (perp (unitVec (T'.xi k u)))| +
            T'.epsJ Cε i * T'.sigmaFlat i) ≤ 3e-14 * (T'.sigmaFlat k * T'.psi0 (k + 1)) +
                0.82068 * (T'.sigmaFlat (k - 1) * T'.psi0 k) + (∑ i ∈ Finset.range k,
                  T'.epsJ Cε i * T'.sigmaFlat i) := by
  obtain ⟨hκ, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hσsum, hεkσ, hψk,
      hψ0, hσpos1, hεold, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσkpos, hσ⟩ :=
    chain_drive_man_budget_aux_link NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ :=
    chain_drive_man_budget_aux_link2 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨_, hfloor, hρm, _, hkey1, hkey2⟩ :=
    chain_drive_man_budget_aux_sched T k hD.state hD.base hk
  obtain ⟨hV1, hV2, hσratio⟩ := chain_drive_man_budget_aux_Vk T k hD.state hD.base hk
  obtain ⟨-, hNr⟩ := chain_drive_man_budget_aux_Nk NStar Cg Cε Nrow Kexp T k βnext hD
  obtain ⟨-, hWsum, hfs⟩ :=
    chain_drive_man_budget_aux_fanSum NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec hms
  obtain ⟨hAρ1, hσk1W⟩ := chain_drive_man_budget_aux_rho NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec hms
  have herr := chain_drive_classfacts_aux_err0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec
  obtain ⟨hscal1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hSR.t_mono
  obtain ⟨he4, he42, he41, he615, he5, he999, he123⟩ := chain_drive_man_budget_aux_expnum
  have hNeq : T'.N k = T.N k := (hscal1 k le_rfl).2.2.2.1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.sigmaFlat k * T'.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.sigmaFlat (k - 1) * T'.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.steerSched k * T.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i := ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi hσk1W
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  have hWpos : 0 < W := by rw [hWdef]; exact mul_pos hσkpos hψ0'
  have hW1nn : 0 ≤ W1 := by rw [hW1def]; exact (mul_pos (hσ (k - 1) (by omega)).2 hψk.1).le
  have hW1le : W1 ≤ Real.exp 4e-7 * Vk1 := by rw [hW1def, hVk1def]; exact (hbuilt k hk le_rfl).1
  have hVkle : Vk ≤ 1.0428 * W := by
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left hlev_lo (Real.exp_pos 0.041).le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right he41 hWpos.le)
  have hE : E ≤ 5e-6 := by rw [hEdef]; exact herr
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hεold i (Finset.mem_range.1 hi)).1 (hσ i (Finset.mem_range.1 hi).le).2.le
  have hratio : W1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * (1.000001 * (1.0428 * W)) := by
    have hV : Vk1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * Vk := by
      split_ifs with h1
      · subst h1; rw [hVk1def, hVkdef]; exact hkey1
      · rw [hVk1def, hVkdef]; exact hkey2 k (by omega) le_rfl
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hVk1nn : 0 ≤ Vk1 := by
      rw [hVk1def]
      exact mul_nonneg ((chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c
          T' t₁ hrun ts hts hrec).1 k (by omega)).1
        (Real.rpow_nonneg (by linarith [hfloor (k - 1) (by omega)]) _)
    calc W1 ≤ Real.exp 4e-7 * Vk1 := hW1le
      _ ≤ 1.000001 * Vk1 := mul_le_mul_of_nonneg_right he4 hVk1nn
      _ ≤ 1.000001 * ((if k = 1 then 1.2365e-4 else 1.9e-12) * (1.0428 * W)) :=
          mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hVkle hc)) (by norm_num)
      _ = _ := by ring
  have hWbig : (16286 : ℝ) ≤ W := by linarith
  have hdur0 : 0 ≤ U - T'.manStart (k + 1) := by linarith [hU.1]
  have hdur : (U - T'.manStart (k + 1)) * W ≤ 3.8 := by
    have h := helapsed hms
    rw [hWdef, mul_comm (T'.sigmaFlat k)]
    have : (U - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤
        (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (by linarith [hU.2]) (mul_pos hψ0' hσkpos).le
    linarith
  have hεsum : 1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k ≤ 1.84e-8 := by
    have hepsJ : ∀ i ≤ k, T'.epsJ Cε i = T.epsJ Cε i := by
      intro i hi
      unfold TowerData.epsJ TowerData.gaugeJ
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), (hscal1 i hi).2.2.2.1,
            (hrun.1.params i hi).1]
    obtain ⟨-, _⟩ := hD.abs10
    obtain ⟨hab1, -⟩ := hD.abs10
    have h3 := (abs10UpTo_of_sched T Cε (k + 1) hD.abs10).2.2
    unfold TowerEstimates.epsUpTo
    rw [← Finset.sum_div, mul_div_cancel₀ _ (by norm_num : (1.84 : ℝ) ≠ 0)]
    have h4 : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' ≤ ∑ i' ∈ Finset.range (k + 1), T.epsJ Cε i' := by
      rw [Finset.sum_range_succ]
      have h5 : ∑ i' ∈ Finset.range k, T'.epsJ Cε i' = ∑ i' ∈ Finset.range k, T.epsJ Cε i' :=
        Finset.sum_congr rfl fun i hi ↦ hepsJ i (Finset.mem_range.1 hi).le
      rw [h5]; linarith [(hab1 k le_rfl).1]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.84)] at h3
    linarith
  intro u hu
  have hut : u ∈ Icc (T.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
  obtain ⟨hΩ, hΩk, hAk, hAi, hG, hAsum, hAρ, hAf⟩ :=
    chain_drive_man_budget_aux_windows NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec u hut
  have hgeom := chain_drive_man_budget_aux_geom NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts hrec hms u hut
  obtain ⟨hfan1, -, hord, hψb, -⟩ :=
    chain_drive_man_budget_aux_fan NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
        hts hrec hms u hut
  have hAkpos : 0 < T'.Agrad k u := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf k le_rfl)) hAk.1
  have hGb : ‖T'.Glt k u‖ ≤ 1.1405 * T'.Aflat (k - 1) := by
    refine hG.trans ?_
    have h1 : ∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u ≤ ∑ i ∈ Finset.range k,
        1.1404 * T'.Aflat i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik := Finset.mem_range.1 hi
      obtain ⟨hA0i, hAi2⟩ := hAi i hik
      obtain ⟨_, hε1⟩ := hεold i hik
      have hAfi := (hAf i hik.le).le
      calc (1 + T'.epsJ Cε i) * T'.Agrad i u ≤ (1 + 2.7e-8) * (Real.exp 0.123 * T'.Aflat i) :=
            mul_le_mul (by linarith) hAi2 hA0i (by norm_num)
        _ ≤ (1 + 2.7e-8) * (1.1403 * T'.Aflat i) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he123 hAfi) (by norm_num)
        _ ≤ 1.1404 * T'.Aflat i := by linarith
    rw [← Finset.mul_sum] at h1
    have := hAf (k - 1) (by omega)
    have h2 := mul_le_mul_of_nonneg_left hAsum (by norm_num : (0 : ℝ) ≤ 1.1404)
    linarith
  have hterm1 : ‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u ≤ 1.36e-13 * W := by
    rw [div_le_iff₀ hAkpos]
    have h1 : ‖T'.Glt k u‖ * |T'.Omega k u| ≤
        (1.1405 * T'.Aflat (k - 1)) * (3.3 * T'.sigmaFlat k) :=
      mul_le_mul hGb hΩk (abs_nonneg _) (by have := hAf (k - 1) (by omega); positivity)
    have h2 : (1.1405 * T'.Aflat (k - 1)) * (3.3 * T'.sigmaFlat k) ≤
        1.1405 * (3.6e-14 * T'.Aflat k * T'.psi0 (k + 1)) * (3.3 * T'.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAρ1 (by norm_num)) (by positivity)
    have h3 : 1.1405 * (3.6e-14 * T'.Aflat k * T'.psi0 (k + 1)) * (3.3 * T'.sigmaFlat k) =
        1.354914e-13 * (W * T'.Aflat k) := by
      cas
    have hA := (hAf k le_rfl).le
    have h5 : 0.999 * T'.Aflat k ≤ T'.Agrad k u := (mul_le_mul_of_nonneg_right he999 hA).trans hAk.1
    have h6 : W * (0.999 * T'.Aflat k) ≤ W * T'.Agrad k u := mul_le_mul_of_nonneg_left h5 hWpos.le
    have h7 : 0 ≤ W * T'.Aflat k := mul_nonneg hWpos.le hA
    calc ‖T'.Glt k u‖ * |T'.Omega k u| ≤
          1.354914e-13 * (W * T'.Aflat k) := by linarith [h1, h2, h3.le]
      _ ≤ 1.35864e-13 * (W * T'.Aflat k) := mul_le_mul_of_nonneg_right (by norm_num) h7
      _ = 1.36e-13 * (W * (0.999 * T'.Aflat k)) := by ring
      _ ≤ 1.36e-13 * (W * T'.Agrad k u) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = 1.36e-13 * W * T'.Agrad k u := by ring
  have hterm2 : ∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u) ≤
      0.82056 * ∑ i ∈ Finset.range k, T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik := Finset.mem_range.1 hi
    obtain ⟨-, -, hsin, -⟩ := hgeom i hik
    have hΩ0 := (hord i hik).2.2
    have hΩi := hΩ i hik
    rw [abs_of_nonneg hΩ0] at hΩi
    have hS0 : 0 ≤ 0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) := by
      have : 0 ≤ ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) :=
        Finset.sum_nonneg fun j hj ↦ (hψb j (Finset.mem_Ico.1 hj).2).1.le
      positivity
    calc T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u) ≤
          T'.Omega i u * (0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) :=
          mul_le_mul_of_nonneg_left hsin hΩ0
      _ ≤ (2.63 * T'.sigmaFlat i) * (0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) :=
        mul_le_mul_of_nonneg_right hΩi hS0
      _ = _ := by ring
  have hterm5 : ∑ i ∈ Finset.range k, (|T'.Omega i u| *
        |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) * inner ℝ (unitVec (T'.xi i u))
            (perp (unitVec (T'.xi k u)))| +
        T'.epsJ Cε i * T'.sigmaFlat i) ≤
      0.82056 * (∑ i ∈ Finset.range k,
            T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1)) + E := by
    rw [hEdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik := Finset.mem_range.1 hi
    obtain ⟨hperp, hcos, -, -⟩ := hgeom i hik
    have hΩi := hΩ i hik
    have hab : |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) * inner ℝ (unitVec (T'.xi i u))
        (perp (unitVec (T'.xi k u)))|
        ≤ 0.312 * ∑ j ∈ Finset.Ico i k, T'.psi0 (j + 1) := by
      rw [abs_mul]
      have h1 := mul_le_mul hcos hperp (abs_nonneg _) zero_le_one
      linarith
    have h2 := mul_le_mul hΩi hab (abs_nonneg _) (by have := (hσ i hik.le).2; positivity)
    linarith
  have hB : ‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
      (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
      1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) ≤
      1.36e-13 * W + 0.82068 * W1 + 3.68e-10 * W := by
    have h3 : 1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) ≤
        1.84e-8 * (0.02 * W) :=
      mul_le_mul hεsum hσk1W (hσ (k - 1) (by omega)).2.le (by norm_num)
    have h2 : 0.82056 * ∑ i ∈ Finset.range k, T'.sigmaFlat i * ∑ j ∈ Finset.Ico i k,
        T'.psi0 (j + 1) ≤ 0.82056 * (1.00014 * W1) := by
      rw [hW1def]; exact mul_le_mul_of_nonneg_left hfs (by norm_num)
    linarith [hterm1, hterm2, hW1nn]
  have hL : T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) +
      ∑ i ∈ Finset.range k, (|T'.Omega i u| *
        |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) * inner ℝ (unitVec (T'.xi i u))
            (perp (unitVec (T'.xi k u)))| +
        T'.epsJ Cε i * T'.sigmaFlat i) ≤ 3e-14 * W + 0.82068 * W1 + E := by
    have hNr' : T'.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 := by rw [hNeq]; exact hNr
    have hNr0 : 0 ≤ T'.N k ^ (-(1 / 2 : ℝ)) := by
      rw [hNeq]; exact Real.rpow_nonneg
          (by unfold TowerData.N; rw [ite_eq_right (by omega)]; unfold LayerParams.N;
               exact (Real.exp_pos _).le) _
    have hεσ : T'.epsJ Cε k * T'.sigmaFlat k ≤ 2.7e-4 * T'.psi0 (k + 1) * W := by
      have h1 := mul_le_mul_of_nonneg_right hεk hσkpos.le
      have h2 : 2.7e-4 * T'.psi0 (k + 1) ^ 2 * T'.sigmaFlat k = 2.7e-4 * T'.psi0 (k + 1) * W := by
        rw [hWdef]; ring
      linarith [h1, h2.le]
    have hfac : 1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1) ≤
        1 + 7e-15 / T'.psi0 (k + 1) := by
      have :=
        div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNr' (by norm_num : (0 : ℝ) ≤ 7)) hψ0'.le
      linarith
    have hfac0 : 0 ≤ 1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1) := by positivity
    have h4 : T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) ≤
        2.7e-4 * T'.psi0 (k + 1) * W * (1 + 7e-15 / T'.psi0 (k + 1)) :=
      mul_le_mul hεσ hfac hfac0 (by positivity)
    have h5 : 2.7e-4 * T'.psi0 (k + 1) * W * (1 + 7e-15 / T'.psi0 (k + 1)) =
        2.7e-4 * (T'.psi0 (k + 1) + 7e-15) * W := by
      field_simp
    rw [h5] at h4
    have h6 : 2.7e-4 * (T'.psi0 (k + 1) + 7e-15) * W ≤ 3e-14 * W := by
      have : 2.7e-4 * (T'.psi0 (k + 1) + 7e-15) ≤ 3e-14 := by linarith [hψsmall]
      exact mul_le_mul_of_nonneg_right this hWpos.le
    linarith [hterm5, hW1nn]
  rw [hWdef, hW1def, hEdef] at *
  exact ⟨hB, hL⟩

set_option maxHeartbeats 800000 in
-- 391473 heartbeats: 11 `linarith`, 5 `positivity`, 5 `norm_num`; 141-line proof, 14-line statement
/-- The relative rate of the child's coefficients from the older gradients is at most `2e-5`. -/
private theorem chain_drive_man_budget_aux_rate2 {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U,
      ‖T'.xiN (k + 1) u‖ / inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) *
          ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
            T'.epsJ Cε k * T'.Agrad k u) / T'.Agrad k u
        ≤ 2e-5 := by
  obtain ⟨hκ, hk, _, ht0D, _, _, _, _, _, _, _, _, _, hψ0, _, hεold, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨_, hlev_lo, hlev_hi, _, _, _, _⟩ :=
    chain_drive_man_budget_aux_link NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ :=
    chain_drive_man_budget_aux_link2 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨hV1, hV2, _⟩ := chain_drive_man_budget_aux_Vk T k hD.state hD.base hk
  obtain ⟨-, _⟩ := chain_drive_man_budget_aux_Nk NStar Cg Cε Nrow Kexp T k βnext hD
  obtain ⟨-, _, _⟩ := chain_drive_man_budget_aux_fanSum NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec hms
  obtain ⟨hAρ1, hσk1W⟩ := chain_drive_man_budget_aux_rho NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec hms
  obtain ⟨_, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hSR.t_mono
  obtain ⟨_, _, _, _, _, he999, he123⟩ := chain_drive_man_budget_aux_expnum
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.sigmaFlat k * T'.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.sigmaFlat (k - 1) * T'.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.steerSched k * T.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i := ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi hσk1W
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  intro u hu
  have hut : u ∈ Icc (T.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
  obtain ⟨_, _, hAk, hAi, _, hAsum, _, hAf⟩ :=
    chain_drive_man_budget_aux_windows NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec u hut
  obtain ⟨hfan1, -, _, _, -⟩ :=
    chain_drive_man_budget_aux_fan NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
        hts hrec hms u hut
  have hAkpos : 0 < T'.Agrad k u := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf k le_rfl)) hAk.1
  have hkh := hkhatU u hu
  have hkpos : 0 < T'.khat k u := by linarith
  have hcap := hcapU u hu
  have hxk : T'.xiN k u ≠ 0 := (hfan1 k le_rfl).1
  have hunit : ‖(‖T'.xiN k u‖)⁻¹ • T'.xiN k u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxk)]
  have hpars := chain_drive_man_budget_aux_parseval (T'.xiN (k + 1) u)
      ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) hunit
  have hkdef : inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) =
      T'.khat k u := rfl
  have hC : inner ℝ (T'.xiN (k + 1) u) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) =
      T'.childC k u * T'.khat k u / T'.psi0 (k + 1) := by
    have : T'.childC k u = T'.psi0 (k + 1) * inner ℝ (T'.xiN (k + 1) u)
        ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) / T'.khat k u := rfl
    rw [this]; field_simp
  rw [hkdef]
  rw [hC, hkdef] at hpars
  have hQ0 : 0 ≤ T'.khat k u * (1 + 7 / T'.psi0 (k + 1)) := by positivity
  have hQ : ‖T'.xiN (k + 1) u‖ ≤ T'.khat k u * (1 + 7 / T'.psi0 (k + 1)) := by
    have h1 : (T'.childC k u * T'.khat k u / T'.psi0 (k + 1)) ^ 2 ≤
        (7 * T'.khat k u / T'.psi0 (k + 1)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      have := abs_le.1 hcap
      nlinarith
    have h2 : ‖T'.xiN (k + 1) u‖ ^ 2 ≤ (T'.khat k u * (1 + 7 / T'.psi0 (k + 1))) ^ 2 := by
      rw [hpars]
      have h3 : (T'.khat k u * (1 + 7 / T'.psi0 (k + 1))) ^ 2 =
          T'.khat k u ^ 2 + 2 * T'.khat k u * (7 * T'.khat k u / T'.psi0 (k + 1)) +
            (7 * T'.khat k u / T'.psi0 (k + 1)) ^ 2 := by
        ring
      rw [h3]
      have : 0 ≤ 2 * T'.khat k u * (7 * T'.khat k u / T'.psi0 (k + 1)) := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hQ0 two_ne_zero).1 h2
  have hN : (∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
      T'.epsJ Cε k * T'.Agrad k u ≤
      7.5e-14 * T'.psi0 (k + 1) * T'.Aflat k := by
    have h1 : ∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u ≤
        1.1405 * T'.Aflat (k - 1) := by
      have h1 : ∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u ≤ ∑ i ∈ Finset.range k,
          1.1404 * T'.Aflat i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik := Finset.mem_range.1 hi
        obtain ⟨hA0i, hAi2⟩ := hAi i hik
        obtain ⟨_, hε1⟩ := hεold i hik
        have hAfi := (hAf i hik.le).le
        calc (1 + T'.epsJ Cε i) * T'.Agrad i u ≤ (1 + 2.7e-8) * (Real.exp 0.123 * T'.Aflat i) :=
              mul_le_mul (by linarith) hAi2 hA0i (by norm_num)
          _ ≤ (1 + 2.7e-8) * (1.1403 * T'.Aflat i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he123 hAfi) (by norm_num)
          _ ≤ 1.1404 * T'.Aflat i := by linarith
      rw [← Finset.mul_sum] at h1
      have := hAf (k - 1) (by omega)
      have h2 := mul_le_mul_of_nonneg_left hAsum (by norm_num : (0 : ℝ) ≤ 1.1404)
      linarith
    have h2 : T'.epsJ Cε k * T'.Agrad k u ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2 * (1.1403 * T'.Aflat k) :=
      mul_le_mul hεk (hAk.2.trans (mul_le_mul_of_nonneg_right he123 (hAf k le_rfl).le)) hAkpos.le
        (by positivity)
    have h3 : T'.psi0 (k + 1) ^ 2 ≤ 1.1e-10 * T'.psi0 (k + 1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hψsmall hψ0'.le
    have hAfk := (hAf k le_rfl).le
    have h4 : 2.7e-4 * T'.psi0 (k + 1) ^ 2 * (1.1403 * T'.Aflat k) ≤
        2.7e-4 * (1.1e-10 * T'.psi0 (k + 1)) * (1.1403 * T'.Aflat k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left hAρ1 (by norm_num : (0 : ℝ) ≤ 1.1405)
    linarith [h1, h2, h4, h5, mul_nonneg hψ0'.le hAfk]
  have hN0 : 0 ≤ (∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
      T'.epsJ Cε k * T'.Agrad k u := by
    refine add_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) (mul_nonneg hεk0 hAkpos.le)
    have hik := Finset.mem_range.1 hi
    exact mul_nonneg (by linarith [(hεold i hik).1]) (hAi i hik).1
  have hQ' : ‖T'.xiN (k + 1) u‖ / T'.khat k u ≤ 1 + 7 / T'.psi0 (k + 1) := by
    rw [div_le_iff₀ hkpos]; linarith
  have hprod : (1 + 7 / T'.psi0 (k + 1)) *
      ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) + T'.epsJ Cε k * T'.Agrad k u)
      ≤ 5.3e-13 * T'.Aflat k := by
    have hAfk := (hAf k le_rfl).le
    have h1 : (1 + 7 / T'.psi0 (k + 1)) * (7.5e-14 * T'.psi0 (k + 1) * T'.Aflat k) =
        7.5e-14 * (T'.psi0 (k + 1) + 7) * T'.Aflat k := by field_simp
    calc (1 + 7 / T'.psi0 (k + 1)) * ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
        T'.epsJ Cε k * T'.Agrad k u)
        ≤ (1 + 7 / T'.psi0 (k + 1)) * (7.5e-14 * T'.psi0 (k + 1) * T'.Aflat k) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = 7.5e-14 * (T'.psi0 (k + 1) + 7) * T'.Aflat k := h1
      _ ≤ 5.3e-13 * T'.Aflat k := by
        have : 7.5e-14 * (T'.psi0 (k + 1) + 7) ≤ 5.3e-13 := by linarith [hψsmall]
        have h2 := mul_le_mul_of_nonneg_right this hAfk
        linarith
  calc ‖T'.xiN (k + 1) u‖ / T'.khat k u *
        ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) + T'.epsJ Cε k * T'.Agrad k u) /
          T'.Agrad k u
      = ‖T'.xiN (k + 1) u‖ / T'.khat k u *
        (((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
          T'.epsJ Cε k * T'.Agrad k u) / T'.Agrad k u) := by ring
    _ ≤ (1 + 7 / T'.psi0 (k + 1)) *
        (((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
          T'.epsJ Cε k * T'.Agrad k u) / T'.Agrad k u) :=
        mul_le_mul_of_nonneg_right hQ' (div_nonneg hN0 hAkpos.le)
    _ = (1 + 7 / T'.psi0 (k + 1)) *
        ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) + T'.epsJ Cε k * T'.Agrad k u) /
          T'.Agrad k u := by ring
    _ ≤ 5.3e-13 * T'.Aflat k / T'.Agrad k u := div_le_div_of_nonneg_right hprod hAkpos.le
    _ ≤ 2e-5 := by
        rw [div_le_iff₀ hAkpos]
        have h5 := (mul_le_mul_of_nonneg_right he999 (hAf k le_rfl).le).trans hAk.1
        have := hAf k le_rfl
        linarith

/-- The combined rate bound of the manoeuvre budget. -/
private theorem chain_drive_man_budget_aux_rate {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ)
    (Kexp : ℕ) (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts) (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u) :
    ∀ u ∈ Icc (T'.manStart (k + 1)) U,
      (‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
          (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1)) * (U -
            T'.manStart (k + 1))
        ≤ (if k = 1 then 0.0013 else 0.0007) ∧
      ((‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
          (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1)) +
        (T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.Omega i u| *
              |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
                inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| +
            T'.epsJ Cε i * T'.sigmaFlat i))) * (U - T'.manStart (k + 1))
        ≤ (if k = 1 then 0.0013 else 0.0007) ∧
      ‖T'.xiN (k + 1) u‖ / inner ℝ (perp (T'.xiN (k + 1) u)) ((‖T'.xiN k u‖)⁻¹ • T'.xiN k u) *
          ((∑ i ∈ Finset.range k, (1 + T'.epsJ Cε i) * T'.Agrad i u) +
                  T'.epsJ Cε k * T'.Agrad k u) / T'.Agrad k u
        ≤ 2e-5 := by
  obtain ⟨hκ, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hσsum, hεkσ, hψk,
      hψ0, hσpos1, hεold, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hSR := hD.state.1
  obtain ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσkpos, hσ⟩ :=
    chain_drive_man_budget_aux_link NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ :=
    chain_drive_man_budget_aux_link2 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
  obtain ⟨_, hfloor, hρm, _, hkey1, hkey2⟩ :=
    chain_drive_man_budget_aux_sched T k hD.state hD.base hk
  obtain ⟨hV1, hV2, hσratio⟩ := chain_drive_man_budget_aux_Vk T k hD.state hD.base hk
  obtain ⟨-, hNr⟩ := chain_drive_man_budget_aux_Nk NStar Cg Cε Nrow Kexp T k βnext hD
  obtain ⟨-, hWsum, hfs⟩ :=
    chain_drive_man_budget_aux_fanSum NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
        ts hts hrec hms
  obtain ⟨hAρ1, hσk1W⟩ := chain_drive_man_budget_aux_rho NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec hms
  have herr := chain_drive_classfacts_aux_err0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts hrec
  obtain ⟨hscal1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T T' k hrun.1 hSR.t_mono
  obtain ⟨he4, _, he41, _, _, _, _⟩ := chain_drive_man_budget_aux_expnum
  have hNeq : T'.N k = T.N k := (hscal1 k le_rfl).2.2.2.1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.sigmaFlat k * T'.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.sigmaFlat (k - 1) * T'.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) := ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.steerSched k * T.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJ Cε i * T'.sigmaFlat i := ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi hσk1W
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  have hWpos : 0 < W := by rw [hWdef]; exact mul_pos hσkpos hψ0'
  have hW1le : W1 ≤ Real.exp 4e-7 * Vk1 := by rw [hW1def, hVk1def]; exact (hbuilt k hk le_rfl).1
  have hVkle : Vk ≤ 1.0428 * W := by
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left hlev_lo (Real.exp_pos 0.041).le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right he41 hWpos.le)
  have hE : E ≤ 5e-6 := by rw [hEdef]; exact herr
  have hratio : W1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * (1.000001 * (1.0428 * W)) := by
    have hV : Vk1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * Vk := by
      split_ifs with h1
      · subst h1; rw [hVk1def, hVkdef]; exact hkey1
      · rw [hVk1def, hVkdef]; exact hkey2 k (by omega) le_rfl
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hVk1nn : 0 ≤ Vk1 := by
      rw [hVk1def]
      exact mul_nonneg ((chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c
          T' t₁ hrun ts hts hrec).1 k (by omega)).1
        (Real.rpow_nonneg (by linarith [hfloor (k - 1) (by omega)]) _)
    calc W1 ≤ Real.exp 4e-7 * Vk1 := hW1le
      _ ≤ 1.000001 * Vk1 := mul_le_mul_of_nonneg_right he4 hVk1nn
      _ ≤ 1.000001 * ((if k = 1 then 1.2365e-4 else 1.9e-12) * (1.0428 * W)) :=
          mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hVkle hc)) (by norm_num)
      _ = _ := by ring
  have hWbig : (16286 : ℝ) ≤ W := by linarith
  have hdur0 : 0 ≤ U - T'.manStart (k + 1) := by linarith [hU.1]
  have hdur : (U - T'.manStart (k + 1)) * W ≤ 3.8 := by
    have h := helapsed hms
    rw [hWdef, mul_comm (T'.sigmaFlat k)]
    have : (U - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤
        (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (by linarith [hU.2]) (mul_pos hψ0' hσkpos).le
    linarith
  intro u hu
  obtain ⟨hB, hL⟩ := chain_drive_man_budget_aux_rate1 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁
      hrun ts hts helapsed hrec hms U hU hcapU hkhatU u hu
  have hfeed := chain_drive_man_budget_aux_rate2 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts hrec hms U hU hcapU hkhatU u hu
  rw [← hWdef, ← hW1def] at hB
  rw [← hWdef, ← hW1def, ← hEdef] at hL
  refine ⟨?_, ?_, hfeed⟩
  · have hBW : ‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
        (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1) ≤
          (if k = 1 then 1.0583e-4 else 3.8e-10) * W := by
      split_ifs at hratio with h1
      · rw [ite_eq_left h1]; linarith [hB, hratio]
      · rw [ite_eq_right h1]; linarith [hB, hratio]
    have h := mul_le_mul_of_nonneg_right hBW hdur0
    split_ifs at h with h1
    · rw [ite_eq_left h1]
      have h2 : 1.0583e-4 * W * (U - T'.manStart (k + 1)) =
          1.0583e-4 * ((U - T'.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]
    · rw [ite_eq_right h1]
      have h2 : 3.8e-10 * W * (U - T'.manStart (k + 1)) =
          3.8e-10 * ((U - T'.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]
  · have hBLW : (‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
          (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1)) +
        (T'.epsJ Cε k * T'.sigmaFlat k * (1 + 7 * T'.N k ^ (-(1 / 2 : ℝ)) / T'.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.Omega i u| *
              |inner ℝ (unitVec (T'.xi i u)) (unitVec (T'.xi k u)) *
                inner ℝ (unitVec (T'.xi i u)) (perp (unitVec (T'.xi k u)))| +
            T'.epsJ Cε i * T'.sigmaFlat i)) ≤ (if k = 1 then 2.1165e-4 else 1e-9) * W := by
      have hEW : E ≤ 3.1e-10 * W := by linarith [hE, hWbig]
      split_ifs at hratio with h1
      · rw [ite_eq_left h1]; linarith [hB, hL, hratio, hEW]
      · rw [ite_eq_right h1]; linarith [hB, hL, hratio, hEW]
    have h := mul_le_mul_of_nonneg_right hBLW hdur0
    split_ifs at h with h1
    · rw [ite_eq_left h1]
      have h2 : 2.1165e-4 * W * (U - T'.manStart (k + 1)) =
          2.1165e-4 * ((U - T'.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]
    · rw [ite_eq_right h1]
      have h2 : 1e-9 * W * (U - T'.manStart (k + 1)) =
          1e-9 * ((U - T'.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]

/-- The budget of the drive on the manoeuvre: `ManoeuvreBudget`, `ManoeuvreFan` and `ManoeuvreLevel`
hold on `[manStart, U]`, the parent's tilt stays below `π / 2` and the child's flat value is
positive. -/
theorem chain_drive_man_budget {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext) (c : ControlMember flatScheme)
    (T' : TowerData κ Pr)
    (t₁ : ℝ) (hrun : IsPartialRun T T' k c βnext t₁) (ts : ℝ) (hts : ts ∈ Icc (T.t k) t₁)
    (helapsed : T'.manStart (k + 1) ≤ ts →
      (ts - T'.manStart (k + 1)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.t k) ts, StageCond T T' k s ∧ StagePDE Cg T' k s ∧ StageJets Cε T' k s)
    (hms : T'.manStart (k + 1) ≤ ts)
    (U : ℝ) (hU : U ∈ Icc (T'.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, |T'.childC k u| ≤ 7)
    (hkhatU : ∀ u ∈ Icc (T'.manStart (k + 1)) U, 1 / 2 ≤ T'.khat k u) :
    ManoeuvreBudget Cε T' k (T'.manStart (k + 1)) U ∧ ManoeuvreFan Cε T' k (T'.manStart (k + 1)) U ∧
    ManoeuvreLevel Cε T' k (T'.manStart (k + 1)) U ∧
    (∀ u ∈ Icc (T.t k) U, |T'.tauTilt k u| < Real.pi / 2) ∧ 0 < T'.Aflat4 (k + 1) := by
  have hA4 := chain_drive_man_budget_aux_aflat4 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun
  obtain ⟨_, hk, _, ht0D, _, _, _, _, _, _, _, _, hψk, _, _, hεold, _⟩ :=
    chain_drive_window_aux_consts0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  obtain ⟨-, hfrak, -, -, -⟩ :=
    chain_drive_classfacts_aux_sizes0 NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec
  have hTilt : ∀ u ∈ Icc (T.t k) U, |T'.tauTilt k u| < Real.pi / 2 := fun u hu ↦
    chain_drive_man_budget_aux_tilt NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts hrec hms
      u ⟨hu.1, hu.2.trans hU.2⟩
  have hrate := chain_drive_man_budget_aux_rate NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
      hts helapsed hrec hms U hU hcapU hkhatU
  refine ⟨chain_drive_man_budget_aux_budget NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts hts
      hrec hms U hU hcapU, ⟨fun i hi ↦ ⟨(hεold i hi).1, ?_⟩, fun u hu ↦
        ⟨fun i hi ↦ ?_, (hrate u hu).1⟩⟩,
    fun u hu ↦ ⟨hcapU u hu, (hrate u hu).2.1, (hrate u hu).2.2⟩, hTilt, hA4⟩
  · rw [(hfrak i hi.le).2.1, (hfrak (k - 1) (by omega)).2.1]
    refine Real.sqrt_le_sqrt ?_
    have hmono : ∀ n, i ≤ n → n ≤ k → T.frakA i ≤ T.frakA n := by
      intro n hin hnk
      induction n, hin using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih =>
        have h1 := ih (by omega)
        have h2 := (hfrak (m + 1) hnk).2.2 (by omega)
        rw [Nat.add_sub_cancel] at h2
        have h3 := (hfrak m (by omega)).1
        linarith
    exact hmono (k - 1) (by omega) (by omega)
  · have hut : u ∈ Icc (T.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
    obtain ⟨hfan1, -, hord, -, -⟩ :=
      chain_drive_man_budget_aux_fan NStar Cg Cε Nrow Kexp T k βnext hD c T' t₁ hrun ts
          hts hrec hms u hut
    exact ⟨(hfan1 i hi.le).1, (hfan1 i hi.le).2.2, (hord i hi).1, (hord i hi).2.1, (hord i hi).2.2⟩

end Tower
end BoussinesqBlowup
