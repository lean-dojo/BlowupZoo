/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.CovectorLogHighStage

/-!
# Proposition 4.11, row E7A: the gradient amplitudes

For a landed layer `q < l`, the gradient amplitude `A_q = N_q |ζ_q| P_q` is laddered to order
`n + 1` with bound `(1 + ε) σ_q²` and the E7A weights, given rows E2 (for `|ζ_q|`) and E3 (for the
amplitude `P_q = -Θ_q`) at order `n + 1` (`GradientAmplitudeRowStatement.proof`). It is the product
rule for two ladders, with ratio `(1 + 2ε) ζ_hi ζ_lo⁻¹ ≤ ρ`.
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace GradientAmplitudeRowStatement

open MasterRun Ladders TimeRegularity

/-- `∏_{s : Fin 2} ![f, g] s t = f t g t`. -/
private theorem v7a_prod_fin_two_apply (f g : ℝ → ℝ) (t : ℝ) :
    ∏ s : Fin 2, ![f, g] s t = f t * g t := by
  norm_num

/-- `stepSeq C n` is monotone in the step value. -/
private theorem v7a_stepSeq_le_stepSeq (C : CSeq) (n : ℕ) {x y : ℝ} (h : x ≤ y) (k : ℕ) :
    stepSeq C n x k ≤ stepSeq C n y k := by
  unfold stepSeq
  rcases lt_or_ge k (n + 1) with hk | hk
  · rw [CSeq.splice_apply_of_lt _ _ hk, CSeq.splice_apply_of_lt _ _ hk]
  · rw [CSeq.splice_apply_of_le _ _ hk, CSeq.splice_apply_of_le _ _ hk, CSeq.ofBounds_apply,
      CSeq.ofBounds_apply]
    exact max_le_max le_rfl h

/-- The primary step constants `stepSeq C n Φ_primary`. -/
def v7aCp (run : MasterRun) (C : CSeq) (n : ℕ) : CSeq :=
  stepSeq C n (MasterPhi.PhiPrimary run.phiEnv n C)

/-- The step constants of E2 are below the primary ones. -/
private theorem v7a_stepSeq_E2zeta_le_Cp (run : MasterRun) (C : CSeq) (n k : ℕ) :
    stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C) k ≤ v7aCp run C n k := by
  refine v7a_stepSeq_le_stepSeq C n ?_ k
  change MasterPhi.PhiE2zeta run.phiEnv n C ≤ _
  unfold MasterPhi.PhiPrimary
  exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))

/-- The step constants of E3 are below the primary ones. -/
private theorem v7a_stepSeq_E3_le_Cp (run : MasterRun) (C : CSeq) (n k : ℕ) :
    stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C) k ≤ v7aCp run C n k := by
  refine v7a_stepSeq_le_stepSeq C n ?_ k
  change MasterPhi.PhiE3 run.phiEnv n C ≤ _
  unfold MasterPhi.PhiPrimary
  exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))

/-- `ρ` times the product constants at order `n + 1` is at most the step constant of E7A. -/
private theorem v7a_closing (run : MasterRun) (C : CSeq) (n : ℕ) :
    MasterPhi.rho run.phiEnv * CSeq.convN ![v7aCp run C n, v7aCp run C n] (n + 1) ≤
      stepSeq C n (MasterPhi.Phi run.phiEnv .E7A n C) (n + 1) := by
  rw [stepSeq_apply_succ]
  refine le_trans ?_ (le_max_right _ _)
  change _ ≤ MasterPhi.rho run.phiEnv *
    MasterPhi.E run.phiEnv (MasterPhi.spliced (MasterPhi.PhiPrimary run.phiEnv n C) n C) (n + 1)
  rw [MasterPhi.spliced, MasterPhi.seq_coe]
  have hD : MasterPhi.LeUpTo (CSeq.convN ![v7aCp run C n, v7aCp run C n])
      (MasterPhi.E run.phiEnv (v7aCp run C n)) (n + 1) :=
    MasterPhi.convN2_ingredients_le_E run.phiEnv fun s ↦ by
      fin_cases s <;> exact MasterPhi.le_B run.phiEnv (v7aCp run C n) (n + 1)
  exact mul_le_mul_of_nonneg_left (hD (n + 1) le_rfl) (MasterPhi.rho_nonneg _)

/-- The gauge of the run is the letter gauge. -/
private theorem v7a_gauge_eq (run : MasterRun) :
    MasterPhi.gauge run.phiEnv = letterGauge run.W run.A run.P := rfl

/-- `1 + ζ_hi² + (ζ_lo⁻¹)² ≤` gauge. -/
private theorem v7a_one_add_sq_add_sq_le_gauge (run : MasterRun) :
    1 + run.W.zetaHi ^ 2 + run.W.zetaLo⁻¹ ^ 2 ≤ MasterPhi.gauge run.phiEnv := by
  have h : 0 ≤ letterGauge run.W run.A run.P - 1 - run.W.zetaHi ^ 2 -
      run.W.zetaLo⁻¹ ^ 2 := by
    dsimp only [AffineCore.letterGauge, TimeRegularity.letterGauge]; ring_nf; positivity
  rw [v7a_gauge_eq]
  linarith

/-- `ζ_hi ≤` gauge. -/
private theorem v7a_zetaHi_le_gauge (run : MasterRun) : run.W.zetaHi ≤ MasterPhi.gauge run.phiEnv :=
  (MasterPhi.le_one_add_sq _).trans
    (by linarith [v7a_one_add_sq_add_sq_le_gauge run, sq_nonneg run.W.zetaLo⁻¹])

/-- `ζ_lo⁻¹ ≤` gauge. -/
private theorem v7a_zetaLoInv_le_gauge (run : MasterRun) :
    run.W.zetaLo⁻¹ ≤ MasterPhi.gauge run.phiEnv :=
  (MasterPhi.le_one_add_sq _).trans
    (by linarith [v7a_one_add_sq_add_sq_le_gauge run, sq_nonneg run.W.zetaHi])

/-- `(1 + 2ε) ζ_hi ζ_lo⁻¹ ≤ ρ`. -/
private theorem v7a_ratio_le_rho (run : MasterRun) (H : run.Facts) :
    (1 + 2 * run.eps) * run.W.zetaHi * run.W.zetaLo⁻¹ ≤ MasterPhi.rho run.phiEnv := by
  have hG := MasterPhi.two_le_gauge run.phiEnv
  have hG1 : 1 ≤ MasterPhi.gauge run.phiEnv := one_le_two.trans hG
  have h1 : 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv := by linarith [H.eps_le_half]
  have h10 : 0 ≤ 1 + 2 * run.eps := by linarith [H.eps_nonneg]
  have hHi := v7a_zetaHi_le_gauge run
  have hHi0 : 0 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  have hLo := v7a_zetaLoInv_le_gauge run
  have hLo0 : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  calc (1 + 2 * run.eps) * run.W.zetaHi * run.W.zetaLo⁻¹
      ≤ MasterPhi.gauge run.phiEnv * MasterPhi.gauge run.phiEnv * MasterPhi.gauge run.phiEnv :=
        mul_le_mul (mul_le_mul h1 hHi hHi0 (h10.trans h1)) hLo hLo0
          (mul_nonneg (h10.trans h1) (hHi0.trans hHi))
    _ = MasterPhi.gauge run.phiEnv ^ 3 := by ring
    _ ≤ MasterPhi.rho run.phiEnv := pow_le_pow_right₀ hG1 (by omega)

/-- The weights of `|ζ_q|`: the E2 weights for `q ≥ 2`, none for `q = 1`. -/
def v7aZAmp (run : MasterRun) (q j : ℕ) : ℝ := if 2 ≤ q then run.ampE2 q j else 0

/-- `v7aZAmp` is nonnegative. -/
private theorem v7a_zAmp_nonneg (run : MasterRun) (H : run.Facts) (q j : ℕ) :
    0 ≤ v7aZAmp run q j := by
  unfold v7aZAmp
  split_ifs
  · exact run.ampE2_nonneg H q j
  · exact le_rfl

/-- The E3 weights are nonnegative. -/
private theorem v7a_ampE3_nonneg (run : MasterRun) (H : run.Facts) {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    0 ≤ run.ampE3 q j :=
  ite_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)) (H.P_end_nonneg q hq))
    (div_nonneg (H.sig_pos _).le (H.sig_pos _).le)) (run.clockQuotPlus_nonneg H _ _))

/-- Row E2 at order `n + 1` gives the ladder of `|ζ_q|` on the stage. -/
private theorem v7a_memZ {run : MasterRun} (H : run.Facts) {C : CSeq} {n l q : ℕ} (hl : 1 ≤ l)
    (hq : 1 ≤ q) (hql : q + 1 ≤ l)
    (h2 : RowE2zeta run.W (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.Gam run.zetaAbs) :
    LadderMem (v7aCp run C n) (n + 1) (run.tIn l) (run.tB l) (run.zetaAbs q) run.W.zetaHi
      (Ladder.ofFn run.X (v7aZAmp run q) l) := by
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq1' : q = 1 := by omega
    subst hq1'
    have hz : ∀ j, v7aZAmp run 1 j = 0 := fun j ↦ by unfold v7aZAmp; rw [ite_eq_right (by omega)]
    have h1 : ‖(1 : ℝ)‖ ≤ run.W.zetaHi := by rw [norm_one]; linarith [H.hW.zetaHi_gt]
    have hc := LadderMem.of_eqOn_const (v7aCp run C n) (n + 1) (run.tIn_lt_tB H hl) (1 : ℝ)
      (H.zetaAbs_one l hl) h1
    refine hc.ladder_congrL (Ladder.WF_ofFn (fun j _ ↦ v7a_zAmp_nonneg run H 1 j)
      (fun j _ ↦ H.X_pos j)) fun k ↦ ?_
    rw [Ladder.L_nil, Ladder.L_ofFn]
    exact (Finset.sum_eq_zero fun j _ ↦ by rw [hz, zero_mul]).symm
  · have hz : v7aZAmp run q = run.ampE2 q := funext fun j ↦ by
     unfold v7aZAmp; rw [ite_eq_left hq2]
    rw [hz]
    exact ((h2 q hq2 (by omega)).1.ladderMem (run.tIn_lt_tB H hl)
      (fun j _ ↦ run.ampE2_nonneg H q j) (fun j _ ↦ H.X_pos j)).const_mono
      fun k _ _ ↦ v7a_stepSeq_E2zeta_le_Cp run C n k

/-- Row E3 at order `n + 1` gives the ladder of `P_q` on the stage. -/
private theorem v7a_memP {run : MasterRun} (H : run.Facts) {C : CSeq} {n l q : ℕ} (hl : 1 ≤ l)
    (hq : 1 ≤ q) (hql : q + 1 ≤ l)
    (h3 : RowE3 run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.tB run.Pamp) :
    LadderMem (v7aCp run C n) (n + 1) (run.tIn l) (run.tB l) (run.Pamp q)
      ((1 + 2 * run.eps) * run.Pamp q (run.tB q)) (Ladder.ofFn run.X (run.ampE3 q) l) :=
  ((h3 q hq hql).ladderMem (run.tIn_lt_tB H hl) (fun j _ ↦ v7a_ampE3_nonneg run H hq j)
    (fun j _ ↦ H.X_pos j)).const_mono fun k _ _ ↦ v7a_stepSeq_E3_le_Cp run C n k

/-- The weights of `|ζ_q|` sum to at most `ζ_hi`. -/
private theorem v7a_zAmp_sum_le {run : MasterRun} (H : run.Facts) {l q : ℕ} (hql : q ≤ l) :
    ∑ j ∈ Finset.range (l + 1), v7aZAmp run q j ≤ run.W.zetaHi := by
  unfold v7aZAmp
  split_ifs with hq
  · have h := H.ampE2_sum_small l q hq hql
    have he : ∑ j ∈ Finset.range (l + 1), run.ampE2 q j = ∑ j ∈ Finset.range (l + 1),
        (if q ≤ j then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0) := rfl
    rw [he]
    linarith [H.hW.zetaHi_gt]
  · rw [Finset.sum_const_zero]
    linarith [H.hW.zetaHi_gt]

/-- The clock quotients from stage `q` on sum to at most `2 + 2ε`. -/
theorem v7a_clockQuotPlus_sum_le {run : MasterRun} (H : run.Facts) (q l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), (if q ≤ j then clockQuotPlus run.sig q j else 0) ≤
      2 + 2 * run.eps := by
  have hk := H.kap_sum_le q l
  have hpt : ∀ j, (if q ≤ j then clockQuotPlus run.sig q j else 0) =
      (if q = j then (1 : ℝ) else 0) + (if q + 1 ≤ j then clockQuot run.sig q j else 0) := by
    intro j
    unfold clockQuotPlus
    rcases lt_trichotomy j q with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · subst h; rw [ite_eq_left le_rfl, ite_eq_left rfl, ite_eq_left rfl,
          ite_eq_right (by omega), add_zero]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), zero_add]
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  have : (if q ∈ Finset.range (l + 1) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  linarith

/-- `ε (2 + 2ε) ≤ 1`. -/
private theorem v7a_eps_two_add_eps_le (run : MasterRun) (H : run.Facts) :
    run.eps * (2 + 2 * run.eps) ≤ 1 := by
  have hG := MasterPhi.two_le_gauge run.phiEnv
  have hG1 : 1 ≤ MasterPhi.gauge run.phiEnv := one_le_two.trans hG
  have h8 : run.eps * MasterPhi.gauge run.phiEnv ^ 8 ≤ 1 := H.eps_gauge
  have h2 : 2 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ^ 2 := by nlinarith [H.eps_le_one]
  have h28 : MasterPhi.gauge run.phiEnv ^ 2 ≤ MasterPhi.gauge run.phiEnv ^ 8 :=
    pow_le_pow_right₀ hG1 (by omega)
  nlinarith [H.eps_nonneg]

/-- The E3 weights sum to at most `(1 + 2ε) P_q(t_b(q))`. -/
private theorem v7a_ampE3_sum_le {run : MasterRun} (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q) :
    ∑ j ∈ Finset.range (l + 1), run.ampE3 q j ≤ (1 + 2 * run.eps) * run.Pamp q (run.tB q) := by
  have hSP : 0 ≤ (1 + 2 * run.eps) * run.Pamp q (run.tB q) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)) (H.P_end_nonneg q hq)
  have hsum : ∑ j ∈ Finset.range (l + 1), run.ampE3 q j =
      (1 + 2 * run.eps) * run.Pamp q (run.tB q) * (run.sig (q - 1) / run.sig q) *
        ∑ j ∈ Finset.range (l + 1), (if q ≤ j then clockQuotPlus run.sig q j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold ampE3
    split_ifs
    · rfl
    · exact (mul_zero _).symm
  have hrat : run.sig (q - 1) / run.sig q ≤ run.eps := by
    rw [div_le_iff₀ (H.sig_pos q)]
    have h := H.sig_le_eps_sig_succ (q - 1)
    rwa [Nat.sub_add_cancel hq] at h
  have hk0 : 0 ≤ ∑ j ∈ Finset.range (l + 1), (if q ≤ j then clockQuotPlus run.sig q j else 0) :=
    Finset.sum_nonneg fun j _ ↦ ite_nonneg (run.clockQuotPlus_nonneg H _ _)
  rw [hsum, mul_assoc]
  refine mul_le_of_le_one_right hSP ?_
  exact (mul_le_mul hrat (v7a_clockQuotPlus_sum_le H q l) hk0 H.eps_nonneg).trans
    (v7a_eps_two_add_eps_le run H)

/-- The product weights of `|ζ_q| P_q`. -/
def v7aProdAmp (run : MasterRun) (q j : ℕ) : ℝ :=
  ∑ s : Fin 2,
    (∏ s' ∈ Finset.univ.erase s, ![run.W.zetaHi, (1 + 2 * run.eps) * run.Pamp q (run.tB q)] s') *
      ![v7aZAmp run q, run.ampE3 q] s j

/-- The ladder of `A_q` for a landed layer by the product rule. -/
private theorem v7a_memA_high {run : MasterRun} (H : run.Facts) {C : CSeq} {n l q : ℕ}
    (hq : 1 ≤ q) (hql : q + 1 ≤ l)
    (h2 : RowE2zeta run.W (stepSeq C n (MasterPhi.Phi run.phiEnv .E2zeta n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.Gam run.zetaAbs)
    (h3 : RowE3 run.eps (stepSeq C n (MasterPhi.Phi run.phiEnv .E3 n C)) (n + 1) l
      (run.tIn l) (run.tB l) run.X run.sig run.tB run.Pamp) :
    LadderMem (CSeq.convN ![v7aCp run C n, v7aCp run C n]) (n + 1) (run.tIn l) (run.tB l)
      (run.Aamp q)
      (run.Nsch q * (run.W.zetaHi * ((1 + 2 * run.eps) * run.Pamp q (run.tB q))))
      ((Ladder.ofFn run.X (v7aProdAmp run q) l).scale (run.Nsch q)) := by
  have hl : 1 ≤ l := by omega
  have hZ := v7a_memZ H hl hq hql h2
  have hP := v7a_memP H hl hq hql h3
  have hprod := LadderMem.prod_ofFn (Cs := ![v7aCp run C n, v7aCp run C n])
    (fs := ![run.zetaAbs q, run.Pamp q])
    (Ss := ![run.W.zetaHi, (1 + 2 * run.eps) * run.Pamp q (run.tB q)])
    (Ts := ![run.W.zetaHi, (1 + 2 * run.eps) * run.Pamp q (run.tB q)])
    (as := ![v7aZAmp run q, run.ampE3 q]) (n := n + 1) (a := run.tIn l) (b := run.tB l)
    (X := run.X) (l := l) ?_ (fun j _ ↦ H.X_pos j) ?_
  · refine ((hprod.const_mul_nonneg (H.Nsch_nonneg q)).congr fun t ht ↦ ?_).size_mono ?_
    · rw [v7a_prod_fin_two_apply, H.A_eq l q hq hql t ht, mul_assoc]
    · rw [Fin.prod_univ_two]; exact le_rfl
  · intro s; fin_cases s
    · exact hZ
    · exact hP
  · intro s; fin_cases s
    · exact hatS_le le_rfl (by rw [Ladder.ampSum_ofFn]; exact v7a_zAmp_sum_le H (by omega))
    · exact hatS_le le_rfl (by rw [Ladder.ampSum_ofFn]; exact v7a_ampE3_sum_le H hq)

/-- `N_q v7aProdAmp ≤ ρ ampE7A`. -/
private theorem v7a_prodAmp_le {run : MasterRun} (H : run.Facts) {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    run.Nsch q * v7aProdAmp run q j ≤ MasterPhi.rho run.phiEnv * run.ampE7A q j := by
  unfold v7aProdAmp
  rw [AffineCore.CovectorLogHighStageStatement.fin_two_sum]
  have hSP0 : 0 ≤ (1 + 2 * run.eps) * run.Pamp q (run.tB q) :=
    mul_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)) (H.P_end_nonneg q hq)
  have hHi1 : 1 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  have hNP : run.Nsch q * run.Pamp q (run.tB q) ≤ run.sig q ^ 2 / run.W.zetaLo := H.NP_le q hq
  have hrho := v7a_ratio_le_rho run H
  have hA1 : 1 ≤ TimeRegularity.cSharpA run.W := H.one_le_cSharpA
  have he0 := H.eps_nonneg
  have hLo := H.hW.zetaLo_pos
  unfold v7aZAmp ampE2 ampE3 ampE7A
  by_cases hqj : q ≤ j
  · simp only [ite_eq_left hqj]
    have hZ0 : 0 ≤ (if 2 ≤ q then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0) :=
      ite_nonneg (mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le)
        (run.clockQuot_nonneg H _ _))
    have hR0 : 0 ≤ run.sig (q - 1) / run.sig q * clockQuotPlus run.sig q j :=
      mul_nonneg (div_nonneg (H.sig_pos _).le (H.sig_pos _).le) (run.clockQuotPlus_nonneg H _ _)
    set Z := (if 2 ≤ q then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0)
    set R := run.sig (q - 1) / run.sig q * clockQuotPlus run.sig q j with hRdef
    set SP := (1 + 2 * run.eps) * run.Pamp q (run.tB q) with hSPdef
    have hstep1 : run.Nsch q * (SP * Z + run.W.zetaHi * (SP * (run.sig (q - 1) / run.sig q) *
        clockQuotPlus run.sig q j)) = (1 + 2 * run.eps) * (run.Nsch q * run.Pamp q (run.tB q)) *
          (Z + run.W.zetaHi * R) := by linarith
    rw [hstep1]
    have hNP' : (1 + 2 * run.eps) * (run.Nsch q * run.Pamp q (run.tB q)) * (Z + run.W.zetaHi * R) ≤
        (1 + 2 * run.eps) * (run.sig q ^ 2 / run.W.zetaLo) * (Z + run.W.zetaHi * R) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNP (by linarith))
        (add_nonneg hZ0 (mul_nonneg (by linarith) hR0))
    refine hNP'.trans ?_
    have hZR : Z + run.W.zetaHi * R ≤ run.W.zetaHi * (Z + R) := by nlinarith
    have hσ0 : 0 ≤ (1 + 2 * run.eps) * (run.sig q ^ 2 / run.W.zetaLo) :=
      mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) hLo.le)
    refine (mul_le_mul_of_nonneg_left hZR hσ0).trans ?_
    have hfin : (1 + 2 * run.eps) * (run.sig q ^ 2 / run.W.zetaLo) * (run.W.zetaHi * (Z + R)) =
        ((1 + 2 * run.eps) * run.W.zetaHi * run.W.zetaLo⁻¹) * (run.sig q ^ 2 * (Z + R)) := by ring
    rw [hfin]
    have hT0 : 0 ≤ run.sig q ^ 2 * (Z + R) := mul_nonneg (sq_nonneg _) (add_nonneg hZ0 hR0)
    calc (1 + 2 * run.eps) * run.W.zetaHi * run.W.zetaLo⁻¹ * (run.sig q ^ 2 * (Z + R))
        ≤ MasterPhi.rho run.phiEnv * (run.sig q ^ 2 * (Z + R)) :=
          mul_le_mul_of_nonneg_right hrho hT0
      _ ≤ MasterPhi.rho run.phiEnv * (TimeRegularity.cSharpA run.W * run.sig q ^ 2 * (Z + R)) := by
          refine mul_le_mul_of_nonneg_left ?_ (MasterPhi.rho_nonneg _)
          rw [mul_assoc]
          exact le_mul_of_one_le_left hT0 hA1
  · simp only [ite_eq_right hqj]
    split_ifs <;> simp

end GradientAmplitudeRowStatement

/-- The leaf `V7_A` of Proposition 4.11 for every readout run. -/
theorem GradientAmplitudeRowStatement.proof : GradientAmplitudeRowStatement := by
  intro run H C n l hI hl h2 h3 q hq hql
  have hlow := MasterRun.memE7A hI hq hql
  have hX := GradientAmplitudeRowStatement.v7a_memA_high H hq hql h2 h3
  refine Ladders.IsLaddered.of_ladderMem (hlow.splice hX (rho := MasterPhi.rho run.phiEnv) ?_
    (fun k _ hkn ↦ (stepSeq_apply_of_le C _ hkn).ge)
      (GradientAmplitudeRowStatement.v7a_closing run C n))
  rw [Ladder.L_scale, ← Ladder.L_ofFn_const_mul, ← Ladder.L_ofFn_const_mul]
  exact Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦
      GradientAmplitudeRowStatement.v7a_prodAmp_le H hq j)
    (n + 1)

end AffineCore

end
