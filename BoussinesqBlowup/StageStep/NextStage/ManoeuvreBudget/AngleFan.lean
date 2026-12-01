/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.StageStep.Landing.Prefix.LeverTilt
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.StageStep.NextStage.StageHyps

/-!
# The angle fan on the manoeuvre
`angle_fan_of_stage` gives the angle fan of a stage: nonzero frames, ordered angles, nonnegative
older shear rates and steering angles summing to at most `0.00691` (`psi0Sched_sum_le`). The
schedule lemmas `frakA_steerSched_growth`, `lever_bounds_of_stage` and `psi0_next_small_of_stage`
give the growth of the amplitude and steering scales, the lever bounds at the manoeuvre start and
the smallness of the next steering angle.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- A complex number with tilt below `π / 2` has argument in `(0, π)`, and its tilt is the argument
less `π / 2`. -/
theorem chain_drive_man_budget_aux_arg_tilt (z : ℂ) (hz : z ≠ 0)
    (h : |Complex.arg (z * (starRingEnd ℂ) Complex.I)| < Real.pi / 2) :
    Complex.arg z ∈ Set.Ioo 0 Real.pi ∧ Complex.arg (z * (starRingEnd ℂ) Complex.I) =
      Complex.arg z - Real.pi / 2 := by
  have hI : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  rw [hI] at h ⊢
  have hnI : (-Complex.I) ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
  have hcoe : ((Complex.arg (z * -Complex.I) : ℝ) : Real.Angle) = (Complex.arg z : Real.Angle) +
      (Complex.arg (-Complex.I) : Real.Angle) :=
    Complex.arg_mul_coe_angle hz hnI
  rw [Complex.arg_neg_I] at hcoe
  have hcoe' : ((Complex.arg (z * -Complex.I) : ℝ) : Real.Angle) =
      ((Complex.arg z - Real.pi / 2 : ℝ) : Real.Angle) := by
    cas
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hcoe'
  have hτ := abs_lt.1 h
  have hφ1 := Complex.neg_pi_lt_arg z
  have hφ2 := Complex.arg_le_pi z
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn0 : n = 0 := by
    have h1 : 2 * Real.pi * (n : ℝ) < 2 * Real.pi * 1 := by rw [← hn]; linarith [hτ.2, hφ1]
    have h2 : 2 * Real.pi * (-1 : ℝ) < 2 * Real.pi * n := by rw [← hn]; linarith [hτ.1, hφ2]
    have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_left h1 h2π.le
    have h4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_left h2 h2π.le
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hn
  have heq : Complex.arg (z * -Complex.I) = Complex.arg z - Real.pi / 2 := hn
  refine ⟨⟨by linarith, ?_⟩, heq⟩
  rcases lt_or_eq_of_le hφ2 with hlt | heqπ
  · exact hlt
  · exfalso; rw [heqπ] at heq; linarith

/-- For arguments in `(0, π)`, `arg (z conj w) = arg z - arg w`. -/
private theorem chain_drive_man_budget_aux_arg_rel (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hza : Complex.arg z ∈ Set.Ioo 0 Real.pi)
    (hwa : Complex.arg w ∈ Set.Ioo 0 Real.pi) :
    Complex.arg (z * (starRingEnd ℂ) w) = Complex.arg z - Complex.arg w := by
  have hcw : (starRingEnd ℂ) w ≠ 0 := (map_ne_zero _).2 hw
  have hcoe : ((Complex.arg (z * (starRingEnd ℂ) w) : ℝ) : Real.Angle) =
      (Complex.arg z : Real.Angle) + (Complex.arg ((starRingEnd ℂ) w) : Real.Angle) :=
    Complex.arg_mul_coe_angle hz hcw
  have hconj : Complex.arg ((starRingEnd ℂ) w) = -Complex.arg w := by
    rw [Complex.arg_conj, ite_eq_right hwa.2.ne]
  rw [hconj] at hcoe
  have hcoe' : ((Complex.arg (z * (starRingEnd ℂ) w) : ℝ) : Real.Angle) =
      ((Complex.arg z - Complex.arg w : ℝ) : Real.Angle) := by
    cas
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hcoe'
  have h1 := Complex.neg_pi_lt_arg (z * (starRingEnd ℂ) w)
  have h2 := Complex.arg_le_pi (z * (starRingEnd ℂ) w)
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn0 : n = 0 := by
    have h1' : 2 * Real.pi * (n : ℝ) < 2 * Real.pi * 1 := by
      rw [← hn]; linarith [hza.1, hza.2, hwa.1, hwa.2]
    have h2' : 2 * Real.pi * (-1 : ℝ) < 2 * Real.pi * n := by
      rw [← hn]; linarith [hza.1, hza.2, hwa.1, hwa.2]
    have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_left h1' h2π.le
    have h4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_left h2' h2π.le
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero, mul_zero, sub_eq_zero] at hn
  exact hn

/-- The scheduled steering angles of the first `k + 1` stages sum to at most `0.00691`. -/
private theorem psi0Sched_sum_le {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (h2 : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069)
    (h3 : ∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m) :
    ∀ n, n ≤ k + 1 → ∑ j ∈ Finset.Icc 1 n, T.psi0Sched j ≤ 0.00691 := by
  have key : ∀ n, 1 ≤ n → n ≤ k + 1 →
      ∑ j ∈ Finset.Icc 1 n, T.psi0Sched j ≤ 0.00691 - 0.0005 * T.psi0Sched n := by
    intro n hn1 hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · subst hm0
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
        have := (h2 1 le_rfl (by omega)).2
        linarith
      · have ih' := ih hm1 (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hr := h3 m hm1 (by omega)
        have hp := (h2 (m + 1) (by omega) hn).1
        linarith
  intro n hn
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp; norm_num
  · have := key n hn1 hn
    have := (h2 n hn1 hn).1
    linarith

/-- The base gradient size is `A0` at every time. -/
theorem chain_drive_man_budget_aux_Agrad0 {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (t' : ℝ) :
    T.Agrad 0 t' = T.base.A0 := by
  have hf : ‖frameE2 (T.ψ t')‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [frameE2, Real.norm_eq_abs, sq_abs]
    simp [e, Real.sin_sq_add_cos_sq]
  have hN0 : 0 < T.base.N0 := T.base.N0_pos
  have hA0p : 0 < T.base.A0 := lt_of_lt_of_le one_pos T.base.A0_ge
  unfold TowerData.Agrad
  simp only [TowerData.Theta, TowerData.xi, TowerData.xiN, TowerData.N, ite_true, norm_smul,
      Real.norm_eq_abs, hf,
    mul_one, BaseParams.Theta0, abs_neg, abs_div, abs_of_pos hN0, abs_of_pos hA0p]
  field_simp

/-- A vector with `v_1 > 0` has argument in `(0, π)`. -/
private theorem chain_drive_man_budget_aux_arg_up (v : R2) (hv : 0 < v 1) :
    Complex.arg (⟨v 0, v 1⟩ : ℂ) ∈
    Ioo 0 Real.pi := by
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge 0 (Complex.arg (⟨v 0, v 1⟩ : ℂ)) with h | h
    · exact h
    · exfalso
      rcases lt_or_eq_of_le h with hlt | heq
      · have := (Complex.arg_neg_iff.1 hlt); simp at this; linarith
      · have := (Complex.arg_eq_zero_iff.1 heq).2; simp at this; linarith
  · rcases lt_or_eq_of_le (Complex.arg_le_pi (⟨v 0, v 1⟩ : ℂ)) with h | h
    · exact h
    · exfalso; have := (Complex.arg_eq_pi_iff.1 h).2; simp at this; linarith

/-- The angle fan of `T'` at a time `u` of stage `k`: nonzero frames, ordered angles, nonnegative
older shear rates and the sum of the steering angles. -/
theorem angle_fan_of_stage {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (u : ℝ)
    (hSR : T.StateCore k) (hlay : ∀ i ≤ k, 0 < T'.Aflat i ∧ T'.t i = T.t i) (hu : T.t k ≤ u)
    (hSC : StageCond T T' k u) (hxi : ∀ i ≤ k, T'.xi i u ≠ 0) (hxiN : ∀ i ≤ k, T'.xiN i u ≠ 0)
    (hψold : ∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069 ∧
      T'.sigmaFlat i * T'.psi0 (i + 1) ^ 2 ≤ 0.1014 * T.frakA i ^ (-(1 / 6 : ℝ)))
    (hsz1 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m)
    (hsz2 : ∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069)
    (hsz3 : ∀ m, 1 ≤ m → m ≤ k → T.psi0Sched (m + 1) ≤ 4.65e-4 * T.psi0Sched m)
    (hψeq : ∀ m ≤ k, T'.psi0 m = T.psi0 m) (hSeq : ∀ m ≤ k + 1, T'.psi0Sched m = T.psi0Sched m)
    (hτk : |T'.tauTilt k u| < Real.pi / 2) :
    (∀ i, i ≤ k → T'.xiN i u ≠ 0 ∧ T'.xi i u ≠ 0 ∧ T'.phiAng i u ∈ Ioo 0 Real.pi) ∧
    (∀ j, j < k → T'.delta j u = T'.phiAng j u - T'.phiAng (j + 1) u ∧
      T'.delta j u ∈ Icc (0.1538 * T'.psi0 (j + 1)) (0.312 * T'.psi0 (j + 1))) ∧
    (∀ i, i < k → T'.phiAng k u ≤ T'.phiAng i u ∧ T'.phiAng i u - T'.phiAng k u ≤
      Real.pi / 2 ∧ 0 ≤ T'.Omega i u) ∧
    (∀ i, i < k → 0 < T'.psi0 (i + 1) ∧ T'.psi0 (i + 1) ≤ 0.0069) ∧
    (∑ j ∈ Finset.range k, T'.psi0 (j + 1)) ≤ 0.007 := by
  have hκ : 0 < κ := hSR.kappa_pos
  have hti : ∀ i, i ≤ k → T.t i ≤ T.t k := fun i hi ↦ by
    rcases eq_or_lt_of_le hi with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} from hi) (show k ∈
          {i | i ≤ k} by change k ≤ k; exact le_rfl) h).le
  have ht'le : ∀ i, i ≤ k → T'.t i ≤ u := fun i hi ↦ by
    rw [(hlay i hi).2]; exact (hti i hi).trans hu
  have htIn'le : ∀ i, i ≤ k + 1 → T'.tIn i ≤ u := fun i hi ↦ by
    change T'.t (i - 1) ≤ u; exact ht'le (i - 1) (by omega)
  have hz : ∀ i, i ≤ k → T'.zc i u ≠ 0 :=
    fun i hi ↦ TowerEstimates.lab_angle_of_tilt_aux_ne (T'.xiN i u) (hxiN i hi)
  have hψsum : ∑ j ∈ Finset.range k, T'.psi0 (j + 1) ≤ 0.007 := by
    have h1 : ∑ j ∈ Finset.range k, T'.psi0 (j + 1) ≤ ∑ j ∈ Finset.range k,
        Real.exp 4e-7 * T.psi0Sched (j + 1) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [hψeq (j + 1) (by omega)]
      exact (hsz1 (j + 1) (by omega) (by omega)).2.2.2
    have h2 : ∑ j ∈ Finset.range k, Real.exp 4e-7 * T.psi0Sched (j + 1) =
        Real.exp 4e-7 * ∑ j ∈ Finset.Icc 1 k, T.psi0Sched j := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun j ↦ T.psi0Sched j) 0 k 1, zero_add,
        show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from Finset.Ico_succ_right_eq_Icc 1 k]
    have h3 := psi0Sched_sum_le T k hsz2 hsz3 k (by omega)
    have he : Real.exp 4e-7 ≤ 1.000001 := by cega
    have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 k, T.psi0Sched j := by
      exact Finset.sum_nonneg fun j hj ↦
          (hsz2 j (Finset.mem_Icc.1 hj).1 (by have := (Finset.mem_Icc.1 hj).2; omega)).1.le
    rw [h2] at h1
    nlinarith
  have hψabs : |T'.ψ u| ≤ 0.264 := by
    have h := hSC.2.2.2.2.2 u ⟨hu, le_rfl⟩
    have hs : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T'.psi0Sched j = 2 * ∑ j ∈ Finset.Icc 1 (k + 1),
        T.psi0Sched j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hSeq j (Finset.mem_Icc.1 hj).2]
    have h3 := psi0Sched_sum_le T k hsz2 hsz3 (k + 1) le_rfl
    rw [hs] at h
    linarith
  have hφ : ∀ i, i ≤ k → T'.phiAng i u ∈ Ioo 0 Real.pi := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hi1
    · subst h0
      have hcos : 0 < Real.cos (T'.ψ u) := by cas
      have h1 : 0 < T'.xiN 0 u 1 := by
        simp only [TowerData.xiN, ite_true, frameE2]
        simp only [e, Fin.isValue, neg_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, ne_eq,
            one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, neg_zero,
            PiLp.single_eq_same, mul_one, zero_add]
        exact hcos
      exact chain_drive_man_budget_aux_arg_up _ h1
    · rcases lt_or_eq_of_le hi with hlt | heq
      · have hab := ((hSC.2.2.1 i hi1 hi).2 (by omega)).tilt u
            ⟨by rw [← (hlay (i + 1) (by omega)).2]; exact ht'le (i + 1) (by omega), le_rfl⟩
        have hψi := hψold i hlt
        have hτ : |T'.tauTilt i u| < Real.pi / 2 := by
          rw [abs_of_nonneg hab.1]; have := Real.pi_gt_three; nlinarith [hab.2, hψi.2.1, hψi.1]
        exact (chain_drive_man_budget_aux_arg_tilt (T'.zc i u) (hz i hi) hτ).1
      · rw [heq]
        exact (chain_drive_man_budget_aux_arg_tilt (T'.zc k u) (hz k le_rfl) hτk).1
  have hδ : ∀ j, j < k → T'.delta j u = T'.phiAng j u - T'.phiAng (j + 1) u ∧
      T'.delta j u ∈ Icc (0.1538 * T'.psi0 (j + 1)) (0.312 * T'.psi0 (j + 1)) := by
    intro j hj
    refine ⟨chain_drive_man_budget_aux_arg_rel _ _ (hz j hj.le) (hz (j + 1) hj)
        (hφ j hj.le) (hφ (j + 1) hj), ?_⟩
    rcases Nat.lt_or_ge (j + 1) k with hj2 | hj1
    · exact (hSC.1 j hj2).angle u ⟨htIn'le j (by omega), le_rfl⟩ (ht'le (j + 1) hj2.le)
    · have hjk : j + 1 = k := by omega
      exact (hSC.2.1 j hjk).angle u ⟨htIn'le j (by omega), le_rfl⟩ (ht'le (j + 1) (by omega))
  have htel : ∀ i, i ≤ k → T'.phiAng i u - T'.phiAng k u = ∑ j ∈ Finset.Ico i k, T'.delta j u := by
    intro i hi
    have key : ∀ n, i ≤ n → n ≤ k → T'.phiAng i u - T'.phiAng n u = ∑ j ∈ Finset.Ico i n,
        T'.delta j u := by
      intro n hin hnk
      induction n, hin using Nat.le_induction with
      | base => simp
      | succ m him ih =>
        rw [Finset.sum_Ico_succ_top him, ← ih (by omega), (hδ m (by omega)).1]; ring
    exact key k hi le_rfl
  have hshear : ∀ i, i < k → 0 ≤ T'.Omega i u := by
    intro i hi
    have hAg : 0 < T'.Agrad i (T'.t (i + 1)) := by
      rcases Nat.eq_zero_or_pos i with h0 | hi1
      · subst h0; rw [chain_drive_man_budget_aux_Agrad0]; exact lt_of_lt_of_le one_pos T'.base.A0_ge
      · have hIL := (hSC.2.2.1 i hi1 hi.le).1
        have ht1 : T'.tIn i ≤ T'.t (i + 1) := by
          change T'.t (i - 1) ≤ T'.t (i + 1)
          rw [(hlay (i - 1) (by omega)).2, (hlay (i + 1) (by omega)).2]
          have := hSR.t_mono (show i - 1 ∈ {i | i ≤ k} by change i - 1 ≤ k; omega)
            (show i + 1 ∈ {i | i ≤ k} by change i + 1 ≤ k; omega) (by omega)
          exact this.le
        have hti1 : T'.t i ≤ T'.t (i + 1) := by
          rw [(hlay i (by omega)).2, (hlay (i + 1) (by omega)).2]
          exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
            (show i + 1 ∈ {i | i ≤ k} by change i + 1 ≤ k; omega) (by omega)).le
        have hw := hIL.A_window (T'.t (i + 1)) ⟨ht1, ht'le (i + 1) (by omega)⟩ hti1
        have := (hlay i hi.le).1
        linarith [hw.1]
    have hσ : 0 < T'.sigmaS2 i := Real.sqrt_pos.2 (mul_pos hκ hAg)
    have hcl : T'.clock i u ∈ Icc (2.12 : ℝ) 2.467 := by
      rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
      · exact (hSC.1 i hi2).clock u ⟨htIn'le i (by omega), le_rfl⟩ (ht'le (i + 1) hi2.le)
      · exact (hSC.2.1 i (by omega)).clock u ⟨htIn'le i (by omega), le_rfl⟩
            (ht'le (i + 1) (by omega))
    have heq : T'.Omega i u = T'.clock i u * T'.sigmaS2 i := by
      unfold TowerData.clock; rw [div_mul_cancel₀ _ hσ.ne']
    rw [heq]; exact mul_nonneg (by linarith [hcl.1]) hσ.le
  refine ⟨fun i hi ↦ ⟨hxiN i hi, hxi i hi, hφ i hi⟩, hδ, fun i hi ↦ ⟨?_, ?_, hshear i hi⟩,
    fun i hi ↦ ⟨(hψold i hi).1, (hψold i hi).2.1⟩, hψsum⟩
  · have h := htel i hi.le
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico i k, T'.delta j u :=
      Finset.sum_nonneg fun j hj ↦ by
        have hjk : j < k := (Finset.mem_Ico.1 hj).2
        have hψ : 0 ≤ T'.psi0 (j + 1) := (hψold j hjk).1.le
        exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.1538) hψ).trans (hδ j hjk).2.1
    linarith
  · have h := htel i hi.le
    have hle : ∑ j ∈ Finset.Ico i k, T'.delta j u ≤ ∑ j ∈ Finset.range k,
        0.312 * T'.psi0 (j + 1) := by
      calc ∑ j ∈ Finset.Ico i k, T'.delta j u ≤ ∑ j ∈ Finset.Ico i k, 0.312 * T'.psi0 (j + 1) :=
            Finset.sum_le_sum fun j hj ↦ (hδ j (Finset.mem_Ico.1 hj).2).2.2
        _ ≤ ∑ j ∈ Finset.range k, 0.312 * T'.psi0 (j + 1) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j hj _ ↦ ?_
            · intro j hj; exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
            · have := (hψold j (Finset.mem_range.1 hj)).1; positivity
    rw [← Finset.mul_sum] at hle
    have := Real.pi_gt_three
    linarith

/-- `3.036e9 ≤ 2.8e28^(1/3)`. -/
private theorem chain_drive_man_budget_aux_num3 :
    (3.036e9 : ℝ) ≤ (2.8e28 : ℝ) ^ (1 / 3 : ℝ) := by cega

/-- `2.8e23^(-1/2) ≤ 1.8904e-12`. -/
private theorem chain_drive_man_budget_aux_num2 : (2.8e23 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
    1.8904e-12 := by cega

/-- `0.45 / sqrt 2 ∈ [0.3181, 0.3183]`. -/
theorem chain_drive_man_budget_aux_sqrt2 : (0.3181 : ℝ) ≤ 0.45 / Real.sqrt 2 ∧
    0.45 / Real.sqrt 2 ≤ 0.3183 := by
  cega

/-- The amplitude and steering scales grow geometrically when every stage ratio is large. -/
theorem frakA_steerSched_growth {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n)
    (hnorm : κ * T.base.A0 = 1e5) (hk : 1 ≤ k) :
    T.frakA 0 = 1e5 ∧
    (∀ n, n ≤ k → (1e5 : ℝ) ≤ T.frakA n) ∧
    (∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n ∧ T.frakA n = T.frakA (n - 1) * T.rho n) ∧
    (2.8e28 : ℝ) ≤ T.frakA 1 ∧
    T.steerSched 1 * T.frakA 0 ^ (1 / 6 : ℝ) ≤
      1.2365e-4 * (T.steerSched 2 * T.frakA 1 ^ (1 / 6 : ℝ)) ∧
    (∀ m, 2 ≤ m → m ≤ k →
      T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) ≤
        1.9e-12 * (T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) := by
  have hA0 : T.frakA 0 = 1e5 := by
    unfold TowerData.frakA TowerData.Aflat; rw [chain_drive_man_budget_aux_Agrad0]; exact hnorm
  have hmult : ∀ n, 1 ≤ n → n ≤ k → T.frakA n = T.frakA (n - 1) * T.rho n := by
    intro n hn1 hn
    unfold TowerData.frakA TowerData.rho
    have := hApos (n - 1) (by omega)
    field_simp
  have hρ : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n := hρ28
  have hfloor : ∀ n, n ≤ k → (1e5 : ℝ) ≤ T.frakA n := by
    intro n
    induction n with
    | zero => intro _; rw [hA0]
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      rw [hmult (m + 1) (by omega) hm, Nat.add_sub_cancel]
      have := hρ (m + 1) (by omega) hm
      nlinarith
  have hA1 : (2.8e28 : ℝ) ≤ T.frakA 1 := by
    rw [hmult 1 le_rfl hk, Nat.sub_self, hA0]
    have := hρ 1 le_rfl hk
    nlinarith
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  have hθ1 : T.steerSched 1 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left (by norm_num)]
  have hθ2 : T.steerSched 2 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left le_rfl]
  have hθge3 : ∀ m, 3 ≤ m → T.steerSched m = 55.2 * T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.rho (m - 1) ^
      (-(1 / 2 : ℝ)) := by
    intro m hm; unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_right (by omega)]
  obtain ⟨hθlo, hθhi⟩ := chain_drive_man_budget_aux_sqrt2
  refine ⟨hA0, hfloor, fun n hn1 hn ↦ ⟨hρ n hn1 hn, hmult n hn1 hn⟩, hA1, ?_, ?_⟩
  · rw [hθ1, hθ2]
    have h16 : T.frakA 1 ^ (1 / 6 : ℝ) = T.frakA 0 ^ (1 / 6 : ℝ) * T.rho 1 ^ (1 / 6 : ℝ) := by
      rw [hmult 1 le_rfl hk, Nat.sub_self]
      exact Real.mul_rpow (by rw [hA0]; norm_num) (by linarith [hρ 1 le_rfl hk])
    have hρ6 : (8088 : ℝ) ≤ T.rho 1 ^ (1 / 6 : ℝ) := by
      have h2 : (8088 : ℝ) ≤ (2.8e23 : ℝ) ^ (1 / 6 : ℝ) := by cega
      exact h2.trans (Real.rpow_le_rpow (by norm_num) (hρ 1 le_rfl hk) (by norm_num))
    rw [h16]
    have ha0 : 0 < T.frakA 0 ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (hfpos 0 (by omega)) _
    have : T.frakA 0 ^ (1 / 6 : ℝ) * 1 ≤
        T.frakA 0 ^ (1 / 6 : ℝ) * (1.2365e-4 * T.rho 1 ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha0.le
    nlinarith
  · intro m hm2 hmk
    have hamm : 0 < T.frakA (m - 1) := hfpos (m - 1) (by omega)
    have ham : 0 < T.frakA m := hfpos m (by omega)
    have hρm : 0 < T.rho m := lt_of_lt_of_le (by norm_num) (hρ m (by omega) hmk)
    have hVm : T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ) =
        55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by
      rw [hθge3 (m + 1) (by omega), Nat.add_sub_cancel]
      have h1 : T.frakA m ^ (1 / 3 : ℝ) * T.frakA m ^ (1 / 6 : ℝ) = T.frakA m ^ (1 / 2 : ℝ) := by
        cas
      have h2 : T.frakA m ^ (1 / 2 : ℝ) = T.frakA (m - 1) ^ (1 / 2 : ℝ) * T.rho m ^
          (1 / 2 : ℝ) := by
        rw [hmult m (by omega) hmk]; exact Real.mul_rpow hamm.le hρm.le
      have h3 : T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ)) = 1 := by cas
      calc 55.2 * T.frakA m ^ (1 / 3 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ)) * T.frakA m ^ (1 / 6 : ℝ)
          = 55.2 * (T.frakA m ^ (1 / 3 : ℝ) * T.frakA m ^ (1 / 6 : ℝ)) * T.rho m ^
            (-(1 / 2 : ℝ)) := by ring
        _ = 55.2 * (T.frakA (m - 1) ^ (1 / 2 : ℝ) * T.rho m ^ (1 / 2 : ℝ)) * T.rho m ^
            (-(1 / 2 : ℝ)) := by rw [h1, h2]
        _ = 55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) *
            (T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (-(1 / 2 : ℝ))) := by ring
        _ = 55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by rw [h3, mul_one]
    rw [hVm]
    rcases Nat.lt_or_ge m 3 with hm3 | hm3
    · have hm : m = 2 := by omega
      subst hm
      rw [hθ2]
      change 0.45 / Real.sqrt 2 * T.frakA 1 ^ (1 / 6 : ℝ) ≤
          1.9e-12 * (55.2 * T.frakA 1 ^ (1 / 2 : ℝ))
      have ha16 : 0 < T.frakA 1 ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos (hfpos 1 hk) _
      have h12 : T.frakA 1 ^ (1 / 2 : ℝ) = T.frakA 1 ^ (1 / 6 : ℝ) * T.frakA 1 ^ (1 / 3 : ℝ) := by
        cas
      have h13 : (3.036e9 : ℝ) ≤ T.frakA 1 ^ (1 / 3 : ℝ) :=
        chain_drive_man_budget_aux_num3.trans (Real.rpow_le_rpow (by norm_num) hA1 (by norm_num))
      rw [h12]
      have : T.frakA 1 ^ (1 / 6 : ℝ) * 0.3183 ≤
          T.frakA 1 ^ (1 / 6 : ℝ) * (1.9e-12 * 55.2 * T.frakA 1 ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) ha16.le
      nlinarith
    · have hρm1 : (2.8e23 : ℝ) ≤ T.rho (m - 1) := hρ (m - 1) (by omega) (by omega)
      have hVm1 : T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) =
          55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) * T.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
        rw [hθge3 m hm3]
        have h1 : T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.frakA (m - 1) ^ (1 / 6 : ℝ) =
            T.frakA (m - 1) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hamm]; norm_num
        calc 55.2 * T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.rho (m - 1) ^ (-(1 / 2 : ℝ)) *
              T.frakA (m - 1) ^ (1 / 6 : ℝ)
            = 55.2 * (T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.frakA (m - 1) ^ (1 / 6 : ℝ)) *
              T.rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
              linarith
          _ = _ := by rw [h1]
      rw [hVm1]
      have hr : T.rho (m - 1) ^ (-(1 / 2 : ℝ)) ≤ 1.8904e-12 :=
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hρm1 (by norm_num)).trans
          chain_drive_man_budget_aux_num2
      have ha12 : 0 < 55.2 * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by positivity
      nlinarith

/-- Numerical bounds on the exponentials used in the budget. -/
theorem chain_drive_man_budget_aux_expnum :
    Real.exp 4e-7 ≤ 1.000001 ∧ Real.exp 0.042 ≤ 1.0439 ∧ Real.exp 0.041 ≤ 1.0428 ∧
    Real.exp 0.0615 ≤ 1.0656 ∧
    Real.exp 5e-7 ≤ 1.000001 ∧ (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) ∧ Real.exp 0.123 ≤ 1.1403 := by
  have key : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.exp x ≤ 1 / (1 - x) := by
    intro x hx hx1
    have h := Real.add_one_le_exp (-x)
    have hpos : 0 < 1 - x := by linarith
    rw [le_div_iff₀ hpos]
    have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos x]
  refine ⟨(key _ (by norm_num) (by norm_num)).trans (by norm_num),
      (key _ (by norm_num) (by norm_num)).trans (by norm_num),
    (key _ (by norm_num) (by norm_num)).trans (by norm_num),
      (key _ (by norm_num) (by norm_num)).trans (by norm_num),
    (key _ (by norm_num) (by norm_num)).trans (by norm_num), ?_, ?_⟩
  · have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
  · have h := (key 0.0615 (by norm_num) (by norm_num)).trans
        (by norm_num : (1 : ℝ) / (1 - 0.0615) ≤ 1.0656)
    have h2 : Real.exp 0.123 = Real.exp 0.0615 * Real.exp 0.0615 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith [Real.exp_pos (0.0615 : ℝ)]

/-- The lever bounds of the built layers and of stage `k + 1` at its manoeuvre start. -/
theorem lever_bounds_of_stage {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (hκ : 0 < κ)
    (hApos : ∀ n, n ≤ k → 0 < T.Aflat n) (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n)
    (hnorm : κ * T.base.A0 = 1e5)
    (hsz1 : ∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m)
    (hθk : 0 ≤ T.steerSched (k + 1)) (hσ' : ∀ i ≤ k, T'.sigmaFlat i = Real.sqrt (T.frakA i))
    (hAk : 0 < T'.Aflat k ∧ T'.Aflat k = T.Aflat k) (hψeq' : ∀ m ≤ k, T'.psi0 m = T.psi0 m)
    (hψ0' : 0 < T'.psi0 (k + 1))
    (hman : (Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
        T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) ∧
      T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ))) :
    (∀ m, 1 ≤ m → m ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤
        Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.sigmaFlat (m - 1) * T'.psi0 m) ∧
    Real.exp (-0.041) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.sigmaFlat k * T'.psi0 (k + 1) ∧
    T'.sigmaFlat k * T'.psi0 (k + 1) ≤
      Real.exp 4e-7 * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.exp (-(5e-7 : ℝ)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ T'.varpiS k ∧
    Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤ Real.exp 0.0615 * T'.sigmaFlat k ∧
    (0 < T'.sigmaFlat k ∧ ∀ i, i ≤ k →
      T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧ 0 < T'.sigmaFlat i) := by
  obtain ⟨_, hfloor, _, _, -, -⟩ := frakA_steerSched_growth T k hApos hρ28 hnorm hk
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  have hσ : ∀ i, i ≤ k → T'.sigmaFlat i = Real.sqrt (T.frakA i) ∧ 0 < T'.sigmaFlat i := fun i hi ↦
    ⟨hσ' i hi, by rw [hσ' i hi]; exact Real.sqrt_pos.2 (hfpos i hi)⟩
  have halg : ∀ n, n ≤ k → Real.sqrt (T.frakA n) * T.frakA n ^ (-(1 / 3 : ℝ)) =
      T.frakA n ^ (1 / 6 : ℝ) := by
    intro n hn
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hfpos n hn)]; norm_num
  have hbuilt : ∀ m, 1 ≤ m → m ≤ k →
      T'.sigmaFlat (m - 1) * T'.psi0 m ≤
        Real.exp 4e-7 * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.sigmaFlat (m - 1) * T'.psi0 m := by
    intro m hm1 hmk
    have hψ : T'.psi0 m = T.psi0 m := hψeq' m hmk
    obtain ⟨-, -, hlo, hhi⟩ := hsz1 m hm1 hmk
    have hS : T.psi0Sched m = T.steerSched m * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) := rfl
    rw [(hσ (m - 1) (by omega)).1, hψ]
    have hsq : 0 ≤ Real.sqrt (T.frakA (m - 1)) := Real.sqrt_nonneg _
    have e1 : Real.sqrt (T.frakA (m - 1)) * T.psi0Sched m =
        T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) := by
      grind
    constructor
    · calc Real.sqrt (T.frakA (m - 1)) * T.psi0 m ≤
            Real.sqrt (T.frakA (m - 1)) * (Real.exp 4e-7 * T.psi0Sched m) :=
            mul_le_mul_of_nonneg_left hhi hsq
        _ = _ := by rw [← e1]; ring
    · calc Real.exp (-0.042) * (T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ))
          = Real.sqrt (T.frakA (m - 1)) * (Real.exp (-0.042) * T.psi0Sched m) := by rw [← e1]; ring
        _ ≤ Real.sqrt (T.frakA (m - 1)) * T.psi0 m := mul_le_mul_of_nonneg_left hlo hsq
  obtain ⟨⟨hA1w, hA2w⟩, hψeq⟩ := hman
  rw [le_div_iff₀ hAk.1] at hA1w
  rw [div_le_iff₀ hAk.1] at hA2w
  have hfr : T.frakA k = κ * T'.Aflat k := by rw [hAk.2]; rfl
  have ham_lo : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA1w hκ.le; linarith
  have ham_hi : κ * T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.123 * T.frakA k := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA2w hκ.le; linarith
  have hfk : 0 < T.frakA k := hfpos k le_rfl
  have hampos : 0 < κ * T'.Agrad k (T'.manStart (k + 1)) := lt_of_lt_of_le (by positivity) ham_lo
  have hσk := hσ k le_rfl
  have hlo3 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
      (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hampos ham_hi (by norm_num)
  have hhi3 : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
      (Real.exp (-(1e-6 : ℝ)) * T.frakA k) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) ham_lo (by norm_num)
  have hsplit1 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) =
      Real.exp (-0.041) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]; norm_num
  have hsplit2 : (Real.exp (-(1e-6 : ℝ)) * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
      Real.exp 4e-7 * T.frakA k ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (Real.rpow_nonneg hfk.le _)
  have hV : T'.sigmaFlat k * (T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ))) =
      T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ) := by grind
  have hlev_lo : Real.exp (-0.041) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.sigmaFlat k * T'.psi0 (k + 1) := by
    rw [hψeq, ← hV]
    have h := mul_le_mul_of_nonneg_left (hlo3.trans' le_rfl) hθk
    rw [hsplit1] at h
    have h2 := mul_le_mul_of_nonneg_left h hσk.2.le
    linarith [h2]
  have hlev_hi : T'.sigmaFlat k * T'.psi0 (k + 1) ≤
      Real.exp 4e-7 * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) := by
    rw [hψeq, ← hV]
    have h := mul_le_mul_of_nonneg_left (hhi3.trans hsplit2) hθk
    have h2 := mul_le_mul_of_nonneg_left h hσk.2.le
    linarith [h2]
  have hsq_lo : Real.exp (-(5e-7 : ℝ)) * T'.sigmaFlat k ≤
      Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) := by
    have h := Real.sqrt_le_sqrt ham_lo
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← hσk.1,
      show (-(1e-6 : ℝ)) * (1 / 2) = -(5e-7 : ℝ) by norm_num] at h
    exact h
  have hsq_hi : Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1))) ≤
      Real.exp 0.0615 * T'.sigmaFlat k := by
    have h := Real.sqrt_le_sqrt ham_hi
    rw [Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, ← hσk.1,
      show (0.123 : ℝ) * (1 / 2) = 0.0615 by norm_num] at h
    exact h
  have hϖ : Real.exp (-(5e-7 : ℝ)) * (T'.psi0 (k + 1) * T'.sigmaFlat k) ≤ T'.varpiS k := by
    change _ ≤ T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))
    have := mul_le_mul_of_nonneg_left hsq_lo hψ0'.le
    linarith
  refine ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσk.2, hσ⟩

/-- The steering angle of stage `k + 1` is tiny and its jet error `e` fits under it. -/
theorem psi0_next_small_of_stage {κ : ℝ} {Pr : Profiles} (Cε : ℝ → ℝ) (T T' : TowerData κ Pr)
    (k : ℕ) (e : ℝ)
    (hk : 1 ≤ k) (hSR : T.StateCore k) (hApos : ∀ n, n ≤ k → 0 < T.Aflat n)
    (hρ28 : ∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.rho n) (hnorm : κ * T.base.A0 = 1e5)
    (hgrow : ∀ i ≤ k, 1 ≤ i → (1e10 : ℝ) * T.frakA (i - 1) ≤ T.frakA i)
    (hθk : 0 ≤ T.steerSched (k + 1))
    (hAk : 0 < T'.Aflat k ∧ T'.Aflat k = T.Aflat k) (hψ0' : 0 < T'.psi0 (k + 1))
    (hman : (Real.exp (-(1e-6 : ℝ)) ≤ T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ∧
        T'.Agrad k (T'.manStart (k + 1)) / T'.Aflat k ≤ Real.exp 0.123) ∧
      T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
        (-(1 / 3 : ℝ)))
    (habs : T.Abs10Sched Cε (k + 1)) (he : e = T.epsJ Cε k) :
    (0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1.1e-10) ∧ (0 ≤ e ∧ e ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2) ∧
    T'.psi0 (k + 1) = T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^
      (-(1 / 3 : ℝ)) := by
  have hκ : 0 < κ := hSR.kappa_pos
  obtain ⟨_, hfloor, -, hA1, -, -⟩ := frakA_steerSched_growth T k hApos hρ28 hnorm hk
  obtain ⟨_, _, _, _, _, he999, _⟩ := chain_drive_man_budget_aux_expnum
  have hfpos : ∀ n, n ≤ k → 0 < T.frakA n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (hfloor n hn)
  obtain ⟨⟨hA1w, hA2w⟩, hψeq⟩ := hman
  rw [le_div_iff₀ hAk.1] at hA1w
  rw [div_le_iff₀ hAk.1] at hA2w
  have hfr : T.frakA k = κ * T'.Aflat k := by rw [hAk.2]; rfl
  have ham_lo : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA1w hκ.le; linarith
  have ham_hi : κ * T'.Agrad k (T'.manStart (k + 1)) ≤ Real.exp 0.123 * T.frakA k := by
    rw [hfr]; have := mul_le_mul_of_nonneg_left hA2w hκ.le; linarith
  have hfk : 0 < T.frakA k := hfpos k le_rfl
  have hampos : 0 < κ * T'.Agrad k (T'.manStart (k + 1)) := lt_of_lt_of_le (by positivity) ham_lo
  have hlo3 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) ≤
      (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hampos ham_hi (by norm_num)
  have hsplit1 : (Real.exp 0.123 * T.frakA k) ^ (-(1 / 3 : ℝ)) =
      Real.exp (-0.041) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]; norm_num
  have hψsmall : T'.psi0 (k + 1) ≤ 1.1e-10 := by
    have hθle : T.steerSched (k + 1) ≤ 0.3183 := by
      rcases Nat.lt_or_ge k 2 with h1 | h2
      · have : k = 1 := by omega
        subst this
        have : T.steerSched 2 = 0.45 / Real.sqrt 2 := by
          unfold TowerData.steerSched Schedule.steerR; rw [ite_eq_left le_rfl]
        rw [this]; exact chain_drive_man_budget_aux_sqrt2.2
      · obtain ⟨fA, ρ, hG, -, -, hθ⟩ := TowerEstimates.TowerData.schedule_prefix T k hSR
        obtain ⟨-, -, -, -, h5, -⟩ := Schedule.steer_small_facts_aux fA ρ hG
        rw [← hθ (k + 1) le_rfl]; exact (h5 k h2).trans (by norm_num)
    have hak : (2.8e28 : ℝ) ≤ T.frakA k := by
      have hmono : ∀ n, 1 ≤ n → n ≤ k → T.frakA 1 ≤ T.frakA n := by
        intro n hn1 hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases Nat.eq_zero_or_pos m with hm0 | hm1
          · subst hm0; exact le_rfl
          · have hprev := ih hm1 (by omega)
            have hstep := hgrow (m + 1) hn (by omega)
            rw [Nat.add_sub_cancel] at hstep
            have hmpos := hfpos m (by omega)
            nlinarith only [hprev, hstep, hmpos]
      exact hA1.trans (hmono k hk le_rfl)
    have h3 : (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ)) ≤
        (0.999 * 2.8e28 : ℝ) ^ (-(1 / 3 : ℝ)) := by
      refine Real.rpow_le_rpow_of_nonpos (by norm_num) ?_ (by norm_num)
      have : 0.999 * T.frakA k ≤ κ * T'.Agrad k (T'.manStart (k + 1)) := by
        have := mul_le_mul_of_nonneg_right he999 hfk.le; linarith
      nlinarith
    have hnum : (0.999 * 2.8e28 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 3.3e-10 := by cega
    rw [hψeq]
    calc T.steerSched (k + 1) * (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ))
        ≤ 0.3183 * 3.3e-10 :=
          mul_le_mul hθle (h3.trans hnum) (Real.rpow_nonneg hampos.le _) (by norm_num)
      _ ≤ 1.1e-10 := by norm_num
  obtain ⟨hab1, -⟩ := habs
  obtain ⟨hε0, hε1⟩ := hab1 k le_rfl
  have hSched : T.psi0Sched (k + 1) ≤ Real.exp 0.041 * T'.psi0 (k + 1) := by
    have hS : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) := by rfl
    rw [hS, hψeq]
    have h := mul_le_mul_of_nonneg_left hlo3 hθk
    rw [hsplit1] at h
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h0 : 0 ≤ T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) :=
      mul_nonneg hθk (Real.rpow_nonneg hfk.le _)
    calc T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ))
        = Real.exp 0.041 * (T.steerSched (k + 1) *
          (Real.exp (-0.041) * T.frakA k ^ (-(1 / 3 : ℝ)))) := by
          grind
      _ ≤ Real.exp 0.041 * (T.steerSched (k + 1) *
          (κ * T'.Agrad k (T'.manStart (k + 1))) ^ (-(1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hεk : e ≤ 2.7e-4 * T'.psi0 (k + 1) ^ 2 := by
    rw [he]
    refine hε1.trans ?_
    have h1 : Real.exp (-0.05) * T.psi0Sched (k + 1) ≤
        Real.exp (-0.05) * (Real.exp 0.041 * T'.psi0 (k + 1)) :=
      mul_le_mul_of_nonneg_left hSched (Real.exp_pos _).le
    have h2 : Real.exp (-0.05) * (Real.exp 0.041 * T'.psi0 (k + 1)) ≤ T'.psi0 (k + 1) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : Real.exp (-0.05 + 0.041) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      exact mul_le_of_le_one_left hψ0'.le this
    have h0 : 0 ≤ Real.exp (-0.05) * T.psi0Sched (k + 1) := by
      have hS : T.psi0Sched (k + 1) = T.steerSched (k + 1) * T.frakA k ^ (-(1 / 3 : ℝ)) := by rfl
      rw [hS]; exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hθk (Real.rpow_nonneg hfk.le _))
    have h3 := h1.trans h2
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h3 2) (by norm_num)
  exact ⟨⟨hψ0', hψsmall⟩, ⟨by rw [he]; exact hε0, hεk⟩, hψeq⟩

end Tower
end BoussinesqBlowup
