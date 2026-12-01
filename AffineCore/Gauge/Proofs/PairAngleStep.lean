/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06

/-!
# Proposition 4.11, row E7θ: the angles between layers

The step of Proposition 4.11 for row E7θ, given row E1 at order `n + 1`: the angle `θ_{p,k}` between
layers is a constant (`s_*` for `p = 0`) plus a sum of gaps `ϑ_q` (Lemma 4.17 (i)), so it is
laddered with the summed E1 weights, which are at most `(1 + 2ε) cSharpTheta ŝ`
(`PairAngleStepStatement.proof`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

open Ladders TimeRegularity

namespace PairAngleStepStatement

/-- The first gap index `max(p + 1, 2)` in the angle `θ_{p,k}`. -/
private def v7t_m0 (p : ℕ) : ℕ := max (p + 1) 2

/-- The constant part of the angle: `s_*` for `p = 0`, zero otherwise. -/
def v7tC0 (run : MasterRun) (p : ℕ) : ℝ := if p = 0 then run.P.sStar else 0

/-- On the stage, `θ_{p,k} = c₀ + ∑_{m₀ ≤ q ≤ k} ϑ_q`. -/
private theorem v7t_theta_eq {run : MasterRun} (H : run.Facts) {l p k : ℕ} (hpk : p < k)
    (hkl : k ≤ l) {t : ℝ} (ht : t ∈ Icc (run.tIn l) (run.tB l)) :
    run.theta p k t = v7tC0 run p + ∑ q ∈ Finset.Icc (v7t_m0 p) k, run.vartheta q t := by
  unfold v7tC0 v7t_m0
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [ite_eq_left rfl]
    exact H.theta0_sum l k (by omega) hkl t ht
  · rw [ite_eq_right (by omega), zero_add, max_eq_left (by omega)]
    exact H.theta_sum l p k hp hpk hkl t ht

/-- Row E1 gives the ladder of the gap `ϑ_q` on the stage. -/
private theorem v7t_memE1 {run : MasterRun} (H : run.Facts) {K : CSeq} {m l q : ℕ}
    (hE1 : (run.rowSystem H).Row .E1 K m) (hq : 2 ≤ q) (hql : q ≤ l) :
    LadderMem K m (run.tIn l) (run.tB l) (run.vartheta q) (run.W.Cvth * run.s q)
      (Ladder.ofFn run.X (run.ampE1 q) l) :=
  have hl : 1 ≤ l := by omega
  (hE1 l hl q hq hql).ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE1_nonneg H q j)
    (fun j _ ↦ H.X_pos j)

/-- Reindexing `∑_{2 ≤ q ≤ m+1} f q = ∑_{1 ≤ p ≤ m} f (p + 1)`. -/
private theorem v7t_sum_Icc_two (f : ℕ → ℝ) (m : ℕ) :
    ∑ q ∈ Finset.Icc 2 (m + 1), f q = ∑ p ∈ Finset.Icc 1 m, f (p + 1) := by
  change ∑ q ∈ Finset.Icc (1 + 1) (m + 1), f q = _
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  rfl

/-- `∑_{2 ≤ q ≤ m} s_q σ_{q-1} ≤ (1 + 2ε) s_m σ_{m-1}`. -/
private theorem v7t_sum_s_sig_le {run : MasterRun} (H : run.Facts) {m : ℕ} (hm : 2 ≤ m) :
    ∑ q ∈ Finset.Icc 2 m, run.s q * run.sig (q - 1) ≤
      (1 + 2 * run.eps) * (run.s m * run.sig (m - 1)) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h := H.sig_s_sum_le (m' + 2) (by omega)
  rw [show m' + 2 - 2 = m' by omega, show m' + 2 - 1 = m' + 1 by omega] at h
  rw [v7t_sum_Icc_two, Nat.add_sub_cancel]
  calc ∑ p ∈ Finset.Icc 1 m', run.s (p + 1) * run.sig (p + 1 - 1)
      = ∑ p ∈ Finset.Icc 1 m', run.sig p * run.s (p + 1) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [Nat.add_sub_cancel, mul_comm]
    _ ≤ (1 + 2 * run.eps) * (run.s (m' + 1) * run.sig m') := h

/-- The summed E1 weights are at most `(1 + 2ε) cSharpTheta ŝ_{k,j}` from stage `max(p + 1, 2)` on.
-/
private theorem v7t_amp_le {run : MasterRun} (H : run.Facts) (p k j : ℕ) :
    ∑ q ∈ Finset.Icc (v7t_m0 p) k, run.ampE1 q j ≤
      (1 + 2 * run.eps) *
        (if max (p + 1) 2 ≤ j then cSharpTheta run.W * sHat run.s run.sig k j else 0) := by
  have heps : 0 ≤ run.eps := H.eps_nonneg
  have hm0 : 2 ≤ v7t_m0 p := le_max_right _ _
  unfold MasterRun.ampE1
  by_cases hj : max (p + 1) 2 ≤ j
  · rw [ite_eq_left hj]
    have hj' : v7t_m0 p ≤ j := hj
    rw [← Finset.sum_filter]
    have hfilter :
        (Finset.Icc (v7t_m0 p) k).filter (fun q ↦ q ≤ j) = Finset.Icc (v7t_m0 p) (min j k) := by
      grind
    rw [hfilter]
    by_cases hk : v7t_m0 p ≤ k
    · have hm : 2 ≤ min j k := le_min (hm0.trans hj') (hm0.trans hk)
      have hsigj : 0 < run.sig (j - 1) := H.sig_pos _
      calc ∑ q ∈ Finset.Icc (v7t_m0 p) (min j k), run.s q * clockQuot run.sig (q - 1) j
          = (∑ q ∈ Finset.Icc (v7t_m0 p) (min j k), run.s q * run.sig (q - 1)) /
              run.sig (j - 1) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [clockQuot, mul_div_assoc]
        _ ≤ (∑ q ∈ Finset.Icc 2 (min j k), run.s q * run.sig (q - 1)) / run.sig (j - 1) := by
            refine div_le_div_of_nonneg_right ?_ hsigj.le
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc hm0 le_rfl) ?_
            exact fun q _ _ ↦ mul_nonneg (H.s_nonneg q) (H.sig_pos _).le
        _ ≤ (1 + 2 * run.eps) * (run.s (min j k) * run.sig (min j k - 1)) / run.sig (j - 1) :=
            div_le_div_of_nonneg_right (v7t_sum_s_sig_le H hm) hsigj.le
        _ = (1 + 2 * run.eps) * sHat run.s run.sig k j := by
            rw [sHat, clockQuot, mul_div_assoc, mul_div_assoc]
        _ ≤ (1 + 2 * run.eps) * (cSharpTheta run.W * sHat run.s run.sig k j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            refine le_mul_of_one_le_left (run.sHat_nonneg H k j) H.one_le_cSharpTheta
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      exact mul_nonneg (by linarith)
        (mul_nonneg (zero_le_one.trans H.one_le_cSharpTheta) (run.sHat_nonneg H k j))
  · rw [ite_eq_right hj, mul_zero]
    refine (Finset.sum_eq_zero fun q hq ↦ ?_).le
    rw [ite_eq_right]
    have := (Finset.mem_Icc.mp hq).1
    unfold v7t_m0 at this
    omega

/-- `(1 + 2ε)` times the step constant of E1 is at most the step constant of E7θ. -/
private theorem v7t_closing {run : MasterRun} (H : run.Facts) (C : CSeq) (n : ℕ) :
    (1 + 2 * run.eps) * stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C) (n + 1) ≤
      stepSeq C n (MasterPhi.Phi run.phiEnv .E7theta n C) (n + 1) := by
  rw [stepSeq_apply_succ, stepSeq_apply_succ]
  refine le_trans ?_ (le_max_right _ _)
  change _ ≤ MasterPhi.PhiE7theta run.phiEnv n C
  unfold MasterPhi.PhiE7theta
  have hrho : 1 + 2 * run.eps ≤ MasterPhi.rho run.phiEnv := by
    have h2 : (2 : ℝ) ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
    have : MasterPhi.gauge run.phiEnv ≤ MasterPhi.rho run.phiEnv :=
      le_self_pow₀ (by linarith) (by norm_num)
    linarith [MasterRun.Facts.eps_le_half run H]
  have hD : max 1 (MasterPhi.Phi run.phiEnv .E1 n C) ≤
      MasterPhi.E run.phiEnv (MasterPhi.spliced (MasterPhi.PhiPrimary run.phiEnv n C) n C)
        (n + 1) := by
    refine le_trans ?_ (((MasterPhi.le_B run.phiEnv _ (n + 1)).trans
      (MasterPhi.B_le_E run.phiEnv _ (n + 1))) (n + 1) le_rfl)
    rw [MasterPhi.spliced, stepSeq_apply_succ]
    refine max_le_max le_rfl ?_
    change MasterPhi.PhiE1 run.phiEnv n C ≤ _
    unfold MasterPhi.PhiPrimary
    exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  exact mul_le_mul hrho hD (le_trans zero_le_one (le_max_left _ _)) (MasterPhi.rho_nonneg _)

end PairAngleStepStatement

open AffineCore.PairAngleStepStatement in
/-- The induction step for row E7θ of Proposition 4.11. -/
theorem PairAngleStepStatement.proof : PairAngleStepStatement := by
  intro run H C n hI hE1 l hl p k hpk hkl
  have hab : run.tIn l < run.tB l := run.tIn_lt_tB H hl
  have hlow : LadderMem C n (run.tIn l) (run.tB l) (run.theta p k)
      (if p = 0 then (1 + run.eps) * run.P.sStar else (1 + run.eps) * run.W.Cvth * run.s (p + 1))
      (Ladder.ofFn run.X
        (fun j ↦ if max (p + 1) 2 ≤ j then cSharpTheta run.W * sHat run.s run.sig k j else 0)
        l) :=
    (hI .E7theta l hl p k hpk hkl).ladderMem hab
      (fun j _ ↦ MasterRun.ite_nonneg
        (mul_nonneg (zero_le_one.trans H.one_le_cSharpTheta) (run.sHat_nonneg H k j)))
      (fun j _ ↦ H.X_pos j)
  have hsum := LadderMem.sum (s := Finset.Icc (v7t_m0 p) k)
    (Cs := fun _ ↦ stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C))
    (fs := fun q t ↦ run.vartheta q t) (Ss := fun q ↦ run.W.Cvth * run.s q)
    (Lams := fun q ↦ Ladder.ofFn run.X (run.ampE1 q) l)
    (Cmax := stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) hab
    (fun q hq ↦ by
      obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
      exact v7t_memE1 H hE1 ((le_max_right _ _).trans hq1) (hq2.trans hkl))
    (fun _ _ _ _ _ ↦ le_rfl)
  have hhigh := ((LadderMem.const (stepSeq C n (MasterPhi.Phi run.phiEnv .E1 n C)) (n + 1) hab
    (v7tC0 run p) le_rfl).add_same hsum).congr (g := run.theta p k)
    fun t ht ↦ v7t_theta_eq H hpk hkl ht
  refine IsLaddered.of_ladderMem (hlow.splice hhigh (rho := 1 + 2 * run.eps)
    ?_ (fun k' _ hk'n ↦ ?_) (v7t_closing H C n))
  · rw [Ladder.L_append, Ladder.L_nil, zero_add, Ladder.L_lsum_ofFn, ← Ladder.L_ofFn_const_mul]
    exact Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦ v7t_amp_le H p k j) (n + 1)
  · rw [stepSeq_apply_of_le _ _ hk'n]

end AffineCore

end
