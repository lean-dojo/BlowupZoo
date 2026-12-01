/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Framework.Ladder.RowV2

/-!
# Proposition 4.11, row E2: the covector lengths

From the step for `ρ_q = log |ζ_q|`, the lengths `|ζ_q| = e^(ρ_q)` and their inverses are laddered
to order `n + 1` with bounds `ζ_hi` and `ζ_lo⁻¹` and the same weights
(`CovectorLengthStepStatement.proof`). Composing with the exponential costs the factor
`e^(ρ_+) (2T)^(r-1)`, which the step constant `PhiE2zeta` absorbs.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace CovectorLengthStepStatement

open Ladders TimeRegularity MasterPhi MasterRun

/-- The constants of `exp ∘ ρ` are at most the step constant `PhiE2zeta`, when `0 ≤ T` and
`2 T ≤ 1`. -/
private theorem V2zeta_exp_const_le_PhiE2zeta (env : Env) (C : CSeq) (n : ℕ) {T : ℝ}
    (hT0 : 0 ≤ T) (h2T : 2 * T ≤ 1) :
    (stepSeq C n (PhiE2rho env n C)).compWith (fun r ↦
      Real.exp env.W.rhoPlus * (2 * T) ^ (r - 1)) (n + 1) ≤
      PhiE2zeta env n C := by
  have hg : 1 ≤ 2 * MasterPhi.gauge env := by linarith [two_le_gauge env]
  have hK : ∀ r, r ≤ n + 1 → Real.exp env.W.rhoPlus * (2 * T) ^ (r - 1) ≤ Kout env r := fun r _ ↦
    (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (by linarith) h2T)).trans <|
      ((le_max_right _ _).trans (le_max_right _ _)).trans
        (le_mul_of_one_le_left ((Real.exp_pos _).le.trans
          ((le_max_right _ _).trans (le_max_right _ _)))
          (one_le_pow₀ hg))
  unfold PhiE2zeta spliced
  rw [seq_coe]
  calc (stepSeq C n (PhiE2rho env n C)).compWith (fun r ↦
        Real.exp env.W.rhoPlus * (2 * T) ^ (r - 1)) (n + 1)
      ≤ (stepSeq C n (PhiE2rho env n C)).compWith (Kout env) (n + 1) := CSeq.compWith_mono _ hK
    _ ≤ (base env.nu (stepSeq C n (PhiE2rho env n C))).compWith (Kout env) (n + 1) :=
        (le_base_left env.nu _ (n + 1)).compWith (Kout env) (n + 1) le_rfl
    _ ≤ B env (stepSeq C n (PhiE2rho env n C)) (n + 1) :=
      compWith_base_le_B env _ (n + 1) (n + 1) le_rfl
    _ ≤ E env (stepSeq C n (PhiE2rho env n C)) (n + 1) := B_le_E env _ (n + 1) (n + 1) le_rfl
    _ ≤ MasterPhi.rho env * E env (stepSeq C n (PhiE2rho env n C)) (n + 1) :=
        le_mul_of_one_le_left ((E env _).nonneg _) (one_le_rho env)

/-- From the ladder of `ρ_q` at order `n + 1`, the ladder of `|ζ_q|` with bound `ζ_hi`. -/
private theorem V2zeta_abs_succ {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 2 ≤ q) (hql : q ≤ l)
    (hr : LadderMem (stepSeq C n (PhiE2rho run.phiEnv n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.rho q) run.W.rhoPlus (Ladder.ofFn run.X (run.ampE2 q) l)) :
    LadderMem (stepSeq C n (PhiE2zeta run.phiEnv n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.zetaAbs q)
      run.W.zetaHi (Ladder.ofFn run.X (run.ampE2 q) l) := by
  have hl : 1 ≤ l := by omega
  have hlow := (memE2zeta hI hl hq hql).1
  have hT0 : 0 ≤ (Ladder.ofFn run.X (run.ampE2 q) l).ampSum := hlow.wf.ampSum_nonneg
  have h2T : 2 * (Ladder.ofFn run.X (run.ampE2 q) l).ampSum ≤ 1 := by
    rw [Ladder.ampSum_ofFn]; exact H.ampE2_sum_small l q hq hql
  have hexp := hr.exp le_rfl (SF := run.W.zetaHi) fun t ht ↦ by
    rw [← H.zetaAbs_eq_exp l q hq hql t ht]; exact hlow.size_abs ht
  have hhigh : LadderMem _ (n + 1) (run.tIn l) (run.tB l) (run.zetaAbs q) run.W.zetaHi
      (Ladder.ofFn run.X (run.ampE2 q) l) := hexp.congr fun t ht ↦ H.zetaAbs_eq_exp l q hq hql t ht
  refine hlow.splice hhigh (rho := 1) (by rw [one_mul]) (fun k _ hkn ↦
      (stepSeq_apply_of_le C _ hkn).ge) ?_
  rw [one_mul, stepSeq_apply_succ]
  exact (V2zeta_exp_const_le_PhiE2zeta run.phiEnv C n hT0 h2T).trans (le_max_right _ _)

/-- From the ladder of `ρ_q` at order `n + 1`, the ladder of `|ζ_q|⁻¹` with bound `ζ_lo⁻¹`. -/
private theorem V2zeta_inv_succ {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 2 ≤ q) (hql : q ≤ l)
    (hr : LadderMem (stepSeq C n (PhiE2rho run.phiEnv n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.rho q) run.W.rhoPlus (Ladder.ofFn run.X (run.ampE2 q) l)) :
    LadderMem (stepSeq C n (PhiE2zeta run.phiEnv n C)) (n + 1) (run.tIn l) (run.tB l)
      (fun t ↦ (run.zetaAbs q t)⁻¹) run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 q) l) := by
  have hl : 1 ≤ l := by omega
  have hlow := (memE2zeta hI hl hq hql).2
  have hT0 : 0 ≤ (Ladder.ofFn run.X (run.ampE2 q) l).ampSum := hlow.wf.ampSum_nonneg
  have h2T : 2 * (Ladder.ofFn run.X (run.ampE2 q) l).ampSum ≤ 1 := by
    rw [Ladder.ampSum_ofFn]; exact H.ampE2_sum_small l q hq hql
  have hid : ∀ t ∈ Icc (run.tIn l) (run.tB l), (run.zetaAbs q t)⁻¹ = Real.exp (-run.rho q t) :=
    fun t ht ↦ by rw [H.zetaAbs_eq_exp l q hq hql t ht, Real.exp_neg]
  have hexp := hr.exp_neg le_rfl (SF := run.W.zetaLo⁻¹) fun t ht ↦ by
    rw [← hid t ht]; exact hlow.size_abs ht
  have hhigh : LadderMem _ (n + 1) (run.tIn l) (run.tB l)
      (fun t ↦ (run.zetaAbs q t)⁻¹) run.W.zetaLo⁻¹
      (Ladder.ofFn run.X (run.ampE2 q) l) := hexp.congr hid
  refine hlow.splice hhigh (rho := 1) (by rw [one_mul]) (fun k _ hkn ↦
      (stepSeq_apply_of_le C _ hkn).ge) ?_
  rw [one_mul, stepSeq_apply_succ]
  exact (V2zeta_exp_const_le_PhiE2zeta run.phiEnv C n hT0 h2T).trans (le_max_right _ _)

/-- The statement `V2_5_stmt`: both ladders together. -/
private theorem V2zeta_V2_5 (run : MasterRun) (H : run.Facts) (C : CSeq) (n l q : ℕ) :
    run.V2_5_stmt H C n l q := fun hl hq hql hI hrho ↦
  have hr : LadderMem (stepSeq C n (PhiE2rho run.phiEnv n C)) (n + 1) (run.tIn l) (run.tB l)
      (run.rho q) run.W.rhoPlus (Ladder.ofFn run.X (run.ampE2 q) l) :=
    hrho.ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ run.ampE2_nonneg H q j) (fun j _ ↦ H.X_pos j)
  ⟨IsLaddered.of_ladderMem (V2zeta_abs_succ hI hq hql hr),
    IsLaddered.of_ladderMem (V2zeta_inv_succ hI hq hql hr)⟩

end CovectorLengthStepStatement

/-- The induction step for the covector lengths in row E2 of Proposition 4.11. -/
theorem CovectorLengthStepStatement.proof : CovectorLengthStepStatement :=
  fun run H C n hI hrho l hl q hq hql ↦
  AffineCore.CovectorLengthStepStatement.V2zeta_V2_5 run H C n l q hl hq hql hI (hrho l hl q hq hql)

end AffineCore

end
