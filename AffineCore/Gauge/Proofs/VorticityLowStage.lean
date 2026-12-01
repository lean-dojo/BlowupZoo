/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.VorticitySmallness

/-!
# Proposition 4.11, row E4: the weights on the diagonal

At `j = p + 1`, the size `(1 + ε) σ_p² S_φ` plus the weights `∑_{j ≤ p+1}` of the vorticity
equation, divided by `X_{p+1}`, is at most `ρ` times the E4 weight `ampE4 p (p+1) = σ_p`, on both
phases (`VorticityLowStageStatement.proof`). Each numerator is at most `v38_K σ_p X_{p+1}` and
`v38_K ≤ ρ`.
-/

public section

noncomputable section
open Set Finset

namespace AffineCore

namespace VorticityLowStageStatement

open MasterRun Ladders TimeRegularity

/-- `1 + ε ≤ 2`. -/
private theorem v38_one_add_eps_le_two {run : MasterRun} (H : run.Facts) : 1 + run.eps ≤ 2 := by
  linarith [H.eps_le_one]

/-- `1 + ε ≥ 0`. -/
private theorem v38_one_add_eps_nonneg {run : MasterRun} (H : run.Facts) : 0 ≤ 1 + run.eps := by
  linarith [H.eps_nonneg]

/-- `1 + 2ε ≤ 2`. -/
private theorem v38_one_add_two_eps_le_two {run : MasterRun} (H : run.Facts) :
    1 + 2 * run.eps ≤ 2 := by
  linarith [H.eps_le_half]

/-- `1 + 2ε ≥ 0`. -/
private theorem v38_one_add_two_eps_nonneg {run : MasterRun} (H : run.Facts) :
    0 ≤ 1 + 2 * run.eps := by
  linarith [H.eps_nonneg]

/-- `1 + 4ε ≤ 2`. -/
private theorem v38_one_add_four_eps_le_two {run : MasterRun} (H : run.Facts) :
    1 + 4 * run.eps ≤ 2 := by
  linarith [H.eps_le_inv]

/-- `σ_p s_{p+1} ≤ 2 X_{p+1}`. -/
private theorem v38_sig_s_succ_le {run : MasterRun} (H : run.Facts) {p : ℕ} (hp : 1 ≤ p) :
    run.sig p * run.s (p + 1) ≤ 2 * run.X (p + 1) := by
  have h1 := H.s_sig_le_Gam (p + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  have h2 := H.Gam_le_eps_X (p + 1) (by omega)
  have hX := (H.X_pos (p + 1)).le
  calc run.sig p * run.s (p + 1) = run.s (p + 1) * run.sig p := mul_comm _ _
    _ ≤ (1 + 2 * run.eps) * run.Gam (p + 1) := h1
    _ ≤ (1 + 2 * run.eps) * (run.eps * run.X (p + 1)) :=
        mul_le_mul_of_nonneg_left h2 (v38_one_add_two_eps_nonneg H)
    _ ≤ 2 * (1 * run.X (p + 1)) := by
        gcongr
        · exact mul_nonneg H.eps_nonneg hX
        · exact v38_one_add_two_eps_le_two H
        · exact H.eps_le_one
    _ = 2 * run.X (p + 1) := by rw [one_mul]

/-- `σ_p s_j ≤ 2 X_{p+1}` for `j ≥ p + 1`. -/
private theorem v38_sig_s_le {run : MasterRun} (H : run.Facts) {p j : ℕ} (hp : 1 ≤ p)
    (hj : p + 1 ≤ j) :
    run.sig p * run.s j ≤ 2 * run.X (p + 1) := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · exact v38_sig_s_succ_le H hp
  · have htail := H.s_tail_le (p + 1) j (by omega)
    have hsj : run.s j ≤ run.s (p + 1) := by
      calc run.s j ≤ ∑ i ∈ Icc (p + 1 + 1) j, run.s i :=
            single_le_sum (f := run.s) (fun i _ ↦ H.s_nonneg i) (mem_Icc.2 ⟨by omega, le_rfl⟩)
        _ ≤ run.eps * run.s (p + 1) := htail
        _ ≤ 1 * run.s (p + 1) := mul_le_mul_of_nonneg_right H.eps_le_one (H.s_nonneg _)
        _ = run.s (p + 1) := one_mul _
    calc run.sig p * run.s j ≤ run.sig p * run.s (p + 1) :=
          mul_le_mul_of_nonneg_left hsj (H.sig_pos p).le
      _ ≤ 2 * run.X (p + 1) := v38_sig_s_succ_le H hp

/-- `σ_p ϖ_l ≤ 2 X_{p+1}` for the steering weight of a later stage `l`. -/
private theorem v38_sig_steer_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hl : 2 ≤ l)
    (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    run.sig p * steerWeight run.P.cLam run.P.sStar run.varpi l ≤ 2 * run.X (p + 1) :=
  (H.sig_steer_le_X l p hl hp hpl).trans
    (mul_le_mul_of_nonneg_right (v38_one_add_two_eps_le_two H) (H.X_pos _).le)

/-- The same bound for `ϖ_l` itself. -/
private theorem v38_sig_varpi_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hl : 2 ≤ l)
    (hp : 1 ≤ p) (hpl : p + 1 ≤ l) : run.sig p * run.varpi l ≤ 2 * run.X (p + 1) := by
  have h := v38_sig_steer_le H hl hp hpl
  simpa [steerWeight, show l ≠ 1 by omega] using h

/-- The E7A weights sum to at most `4 cSharpA σ_p²`. -/
private theorem v38_sum_ampE7A_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    ∑ j ∈ range (l + 1), run.ampE7A p j ≤ 4 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 := by
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := (run.cSharpA_nonneg H)
  have hs2 : 0 ≤ run.sig p ^ 2 := sq_nonneg _
  have hterm : ∀ j ∈ range (l + 1), run.ampE7A p j ≤ TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
      ((if 2 ≤ p then (if p ≤ j then run.Gam p / run.X j * clockQuot run.sig (p - 1) j else 0)
          else 0) +
        ((if j = p then (1 : ℝ) else 0) + (if p + 1 ≤ j then clockQuot run.sig p j else 0))) := by
    intro j _
    unfold ampE7A
    by_cases hj : p ≤ j
    · rw [ite_eq_left hj]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg hcA hs2)
      · simp only [ite_eq_left hj, le_refl]
      · have hratio : run.sig (p - 1) / run.sig p ≤ 1 :=
          (div_le_one (H.sig_pos p)).2 (H.sig_pred_le hp)
        calc run.sig (p - 1) / run.sig p * clockQuotPlus run.sig p j
            ≤ 1 * clockQuotPlus run.sig p j :=
              mul_le_mul_of_nonneg_right hratio (run.clockQuotPlus_nonneg H p j)
          _ = (if j = p then (1 : ℝ) else 0) +
                (if p + 1 ≤ j then clockQuot run.sig p j else 0) := by
              rw [one_mul]
              unfold clockQuotPlus
              by_cases hjp : j = p
              · rw [ite_eq_left hjp, ite_eq_left hjp, ite_eq_right (by omega), add_zero]
              · rw [ite_eq_right hjp, ite_eq_right hjp, ite_eq_left (by omega), zero_add]
    · rw [ite_eq_right hj]
      have h1 : ¬ (p + 1 ≤ j) := by omega
      have h2 : j ≠ p := by omega
      simp only [ite_eq_right hj, ite_eq_right h1, ite_eq_right h2, ite_self,
          add_zero, mul_zero, le_refl]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib]
  have hA : ∑ j ∈ range (l + 1), (if 2 ≤ p then
      (if p ≤ j then run.Gam p / run.X j * clockQuot run.sig (p - 1) j else 0) else 0) ≤ 1 := by
    by_cases h2 : 2 ≤ p
    · simp only [ite_eq_left h2]
      have := H.ampE2_sum_small l p h2 (by omega)
      linarith
    · simp only [ite_eq_right h2, sum_const_zero]
      exact zero_le_one
  have hB : ∑ j ∈ range (l + 1), (if j = p then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  have hC := H.kap_sum_le p l
  have hsum : (∑ j ∈ range (l + 1), (if 2 ≤ p then
      (if p ≤ j then run.Gam p / run.X j * clockQuot run.sig (p - 1) j else 0) else 0)) +
      ((∑ j ∈ range (l + 1), (if j = p then (1 : ℝ) else 0)) +
        ∑ j ∈ range (l + 1), (if p + 1 ≤ j then clockQuot run.sig p j else 0)) ≤ 4 := by
    linarith [H.eps_le_half]
  have := mul_le_mul_of_nonneg_left hsum (mul_nonneg hcA hs2)
  linarith

/-- `TA l p ≤ (2 + 4 cSharpA) σ_p²`. -/
private theorem v38_TA_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    run.TA l p ≤ (2 + 4 * TimeRegularity.cSharpA run.W) * run.sig p ^ 2 := by
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := (run.cSharpA_nonneg H)
  unfold TA hatS
  refine max_le ?_ ?_
  · nlinarith [v38_one_add_eps_le_two H]
  · rw [Ladder.ampSum_ofFn]
    nlinarith [v38_sum_ampE7A_le H hp hpl]

/-- `σ_p ∑_j ampPhiS l p j ≤ (2 + 4 cSharpTheta) X_{p+1}`. -/
private theorem v38_sig_sum_ampPhiS_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hl : 2 ≤ l)
    (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    run.sig p * ∑ j ∈ range (l + 1), run.ampPhiS l p j ≤
      (2 + 4 * TimeRegularity.cSharpTheta run.W) * run.X (p + 1) := by
  unfold ampPhiS
  rw [sum_add_distrib, AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt, mul_add]
  have h1 := v38_sig_steer_le H hl hp hpl
  have h2 : run.sig p * ∑ j ∈ range (l + 1), run.ampE7theta p l j ≤
      4 * TimeRegularity.cSharpTheta run.W * run.X (p + 1) := by
    calc run.sig p * ∑ j ∈ range (l + 1), run.ampE7theta p l j
        ≤ run.sig p * (TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1))) :=
          mul_le_mul_of_nonneg_left (run.sum_ampE7theta_le H hp (by omega))
            (H.sig_pos p).le
      _ = TimeRegularity.cSharpTheta run.W * (1 + 4 * run.eps) *
          (run.sig p * run.s (p + 1)) := by ring
      _ ≤ TimeRegularity.cSharpTheta run.W * 2 * (2 * run.X (p + 1)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (v38_one_add_four_eps_le_two H) (run.cSharpTheta_nonneg H))
            (v38_sig_s_succ_le H hp) (mul_nonneg (H.sig_pos p).le (H.s_nonneg _))
            (mul_nonneg (run.cSharpTheta_nonneg H) zero_le_two)
      _ = 4 * TimeRegularity.cSharpTheta run.W * run.X (p + 1) := by ring
  linarith

/-- `σ_p sizePhiS l p ≤ (2 |C_φ| + 4 C_ϑ) X_{p+1}`. -/
private theorem v38_sig_sizePhiS_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hl : 2 ≤ l)
    (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    run.sig p * run.sizePhiS l p ≤ (2 * |run.W.Cphi| + 4 * run.W.Cvth) * run.X (p + 1) := by
  unfold sizePhiS
  have h1 : run.sig p * (run.W.Cphi * run.varpi l) ≤ 2 * |run.W.Cphi| * run.X (p + 1) := by
    calc run.sig p * (run.W.Cphi * run.varpi l) = run.W.Cphi * (run.sig p * run.varpi l) := by ring
      _ ≤ |run.W.Cphi| * (run.sig p * run.varpi l) :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (mul_nonneg (H.sig_pos p).le (H.varpi_nonneg l))
      _ ≤ |run.W.Cphi| * (2 * run.X (p + 1)) :=
          mul_le_mul_of_nonneg_left (v38_sig_varpi_le H hl hp hpl) (abs_nonneg _)
      _ = 2 * |run.W.Cphi| * run.X (p + 1) := by ring
  have h2 : run.sig p * ((1 + run.eps) * run.W.Cvth * run.s (p + 1)) ≤
      4 * run.W.Cvth * run.X (p + 1) := by
    calc run.sig p * ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
        = (1 + run.eps) * run.W.Cvth * (run.sig p * run.s (p + 1)) := by ring
      _ ≤ 2 * run.W.Cvth * (2 * run.X (p + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (v38_one_add_eps_le_two H) (run.Cvth_nonneg H))
            (v38_sig_s_succ_le H hp) (mul_nonneg (H.sig_pos p).le (H.s_nonneg _))
            (mul_nonneg zero_le_two (run.Cvth_nonneg H))
      _ = 4 * run.W.Cvth * run.X (p + 1) := by ring
  rw [mul_add]
  linarith

/-- `σ_p TphiS l p` is at most a letter constant times `X_{p+1}`. -/
private theorem v38_sig_TphiS_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hl : 2 ≤ l)
    (hp : 1 ≤ p) (hpl : p + 1 ≤ l) :
    run.sig p * run.TphiS l p ≤
      (2 * |run.W.Cphi| + 4 * run.W.Cvth + 2 + 4 * TimeRegularity.cSharpTheta run.W) *
          run.X (p + 1) := by
  unfold TphiS hatS
  rw [mul_max_of_nonneg _ _ (H.sig_pos p).le, Ladder.ampSum_ofFn]
  have hX := (H.X_pos (p + 1)).le
  have hc1 : 0 ≤ 2 * |run.W.Cphi| + 4 * run.W.Cvth :=
    add_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
      (mul_nonneg (by norm_num) (run.Cvth_nonneg H))
  have hc2 : 0 ≤ 2 + 4 * TimeRegularity.cSharpTheta run.W :=
    add_nonneg zero_le_two (mul_nonneg (by norm_num) (run.cSharpTheta_nonneg H))
  refine max_le ?_ ?_
  · have := v38_sig_sizePhiS_le H hl hp hpl
    nlinarith
  · have := v38_sig_sum_ampPhiS_le H hl hp hpl
    nlinarith

/-- `σ_p ∑_j ampPhiGB l p j ≤ (2 + 4 cSharpTheta) X_{p+1}`. -/
private theorem v38_sig_sum_ampPhiGB_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    run.sig p * ∑ j ∈ range (l + 1), run.ampPhiGB l p j ≤
      (2 + 4 * TimeRegularity.cSharpTheta run.W) * run.X (p + 1) := by
  unfold ampPhiGB
  simp only [sum_add_distrib, sum_ite_irrel,
      AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt,
      sum_const_zero, mul_add]
  have hX := (H.X_pos (p + 1)).le
  have h1 : run.sig p * (if 3 ≤ l then run.s l else 0) ≤ 2 * run.X (p + 1) := by
    split_ifs
    · exact v38_sig_s_le H hp hpl
    · rw [mul_zero]; exact mul_nonneg zero_le_two hX
  have h2 : run.sig p * (if p + 1 < l then ∑ j ∈ range (l + 1), run.ampE7theta p (l - 1) j else 0)
      ≤ 4 * TimeRegularity.cSharpTheta run.W * run.X (p + 1) := by
    split_ifs with h
    · calc run.sig p * ∑ j ∈ range (l + 1), run.ampE7theta p (l - 1) j
          ≤ run.sig p * (TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1))) :=
            mul_le_mul_of_nonneg_left (run.sum_ampE7theta_le H hp (by omega))
              (H.sig_pos p).le
        _ = TimeRegularity.cSharpTheta run.W * (1 + 4 * run.eps) *
            (run.sig p * run.s (p + 1)) := by ring
        _ ≤ TimeRegularity.cSharpTheta run.W * 2 * (2 * run.X (p + 1)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (v38_one_add_four_eps_le_two H) (run.cSharpTheta_nonneg H))
              (v38_sig_s_succ_le H hp) (mul_nonneg (H.sig_pos p).le (H.s_nonneg _))
              (mul_nonneg (run.cSharpTheta_nonneg H) zero_le_two)
        _ = 4 * TimeRegularity.cSharpTheta run.W * run.X (p + 1) := by ring
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (run.cSharpTheta_nonneg H)) hX
  linarith

/-- `σ_p sizePhiGB l p ≤ (2 + 4 C_ϑ) X_{p+1}`. -/
private theorem v38_sig_sizePhiGB_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    run.sig p * run.sizePhiGB l p ≤ (2 + 4 * run.W.Cvth) * run.X (p + 1) := by
  unfold sizePhiGB
  have hX := (H.X_pos (p + 1)).le
  have h1 : run.sig p * (if 3 ≤ l then run.eps * run.s l else 0) ≤ 2 * run.X (p + 1) := by
    split_ifs
    · calc run.sig p * (run.eps * run.s l) = run.eps * (run.sig p * run.s l) := by ring
        _ ≤ 1 * (2 * run.X (p + 1)) :=
            mul_le_mul H.eps_le_one (v38_sig_s_le H hp hpl)
              (mul_nonneg (H.sig_pos p).le (H.s_nonneg _)) zero_le_one
        _ = 2 * run.X (p + 1) := one_mul _
    · rw [mul_zero]; exact mul_nonneg zero_le_two hX
  have h2 : run.sig p * (if p + 1 < l then (1 + run.eps) * run.W.Cvth * run.s (p + 1) else 0) ≤
      4 * run.W.Cvth * run.X (p + 1) := by
    split_ifs
    · calc run.sig p * ((1 + run.eps) * run.W.Cvth * run.s (p + 1))
          = (1 + run.eps) * run.W.Cvth * (run.sig p * run.s (p + 1)) := by ring
        _ ≤ 2 * run.W.Cvth * (2 * run.X (p + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (v38_one_add_eps_le_two H) (run.Cvth_nonneg H))
              (v38_sig_s_succ_le H hp) (mul_nonneg (H.sig_pos p).le (H.s_nonneg _))
              (mul_nonneg zero_le_two (run.Cvth_nonneg H))
        _ = 4 * run.W.Cvth * run.X (p + 1) := by ring
    · rw [mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (run.Cvth_nonneg H)) hX
  rw [mul_add]
  linarith

/-- `σ_p TphiGB l p` is at most a letter constant times `X_{p+1}`. -/
private theorem v38_sig_TphiGB_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    run.sig p * run.TphiGB l p ≤
      (2 + 4 * run.W.Cvth + 2 + 4 * TimeRegularity.cSharpTheta run.W) * run.X (p + 1) := by
  unfold TphiGB hatS
  rw [mul_max_of_nonneg _ _ (H.sig_pos p).le, Ladder.ampSum_ofFn]
  have hX := (H.X_pos (p + 1)).le
  have hc1 : 0 ≤ 2 + 4 * run.W.Cvth :=
    add_nonneg zero_le_two (mul_nonneg (by norm_num) (run.Cvth_nonneg H))
  have hc2 : 0 ≤ 2 + 4 * TimeRegularity.cSharpTheta run.W :=
    add_nonneg zero_le_two (mul_nonneg (by norm_num) (run.cSharpTheta_nonneg H))
  refine max_le ?_ ?_
  · have := v38_sig_sizePhiGB_le H hp hpl
    nlinarith
  · have := v38_sig_sum_ampPhiGB_le H hp hpl
    nlinarith

/-- `ampPhiS` is nonnegative. -/
private theorem v38_ampPhiS_nonneg {run : MasterRun} (H : run.Facts) (l p j : ℕ) :
    0 ≤ run.ampPhiS l p j :=
  add_nonneg (MasterRun.ite_nonneg (run.steerWeight_nonneg H l)) (run.ampE7theta_nonneg H p l j)

/-- `ampPhiGB` is nonnegative. -/
private theorem v38_ampPhiGB_nonneg {run : MasterRun} (H : run.Facts) (l p j : ℕ) :
    0 ≤ run.ampPhiGB l p j :=
  add_nonneg (MasterRun.ite_nonneg (MasterRun.ite_nonneg (H.s_nonneg l)))
    (MasterRun.ite_nonneg (run.ampE7theta_nonneg H p (l - 1) j))

/-- `TphiS` is nonnegative. -/
private theorem v38_TphiS_nonneg {run : MasterRun} (H : run.Facts) (l p : ℕ) : 0 ≤ run.TphiS l p :=
  le_trans (by rw [Ladder.ampSum_ofFn]; exact sum_nonneg fun j _ ↦ v38_ampPhiS_nonneg H l p j)
    (le_hatS_right _ _)

/-- `TphiGB` is nonnegative. -/
private theorem v38_TphiGB_nonneg {run : MasterRun} (H : run.Facts) (l p : ℕ) :
    0 ≤ run.TphiGB l p :=
  le_trans (by rw [Ladder.ampSum_ofFn]; exact sum_nonneg fun j _ ↦ v38_ampPhiGB_nonneg H l p j)
    (le_hatS_right _ _)

/-- The letter constant `v38K` bounding both diagonal numerators. -/
def v38K (run : MasterRun) : ℝ :=
  2 * (2 + 2 * |run.W.Cphi| + 4 * run.W.Cvth) +
    4 * TimeRegularity.cSharpA run.W *
        (2 + 2 * |run.W.Cphi| + 4 * run.W.Cvth + 2 + 4 * TimeRegularity.cSharpTheta run.W) +
    (2 + 4 * TimeRegularity.cSharpA run.W) * (2 + 4 * TimeRegularity.cSharpTheta run.W)

/-- Abstract diagonal bound: from bounds on `σ_p` times the size, the ladder size and the weights,
the numerator is at most `K σ_p X_{p+1}`. -/
private theorem v38_part_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) {size Tphi B Kphi Kamp : ℝ} {amp : ℕ → ℝ} (hB : 0 ≤ B)
    (hsize : run.sig p * size ≤ B * run.X (p + 1))
    (hT : run.sig p * Tphi ≤ Kphi * run.X (p + 1)) (hT0 : 0 ≤ Tphi) (hamp0 : ∀ j, 0 ≤ amp j)
    (hamp : run.sig p * ∑ j ∈ range (l + 1), amp j ≤ Kamp * run.X (p + 1)) :
    (1 + run.eps) * run.sig p ^ 2 * size +
        ∑ j ∈ range (p + 2), (Tphi * run.ampE7A p j + run.TA l p * amp j) ≤
      (2 * B + 4 * TimeRegularity.cSharpA run.W * Kphi +
          (2 + 4 * TimeRegularity.cSharpA run.W) * Kamp) *
        (run.sig p * run.X (p + 1)) := by
  have hσ := (H.sig_pos p).le
  have hX := (H.X_pos (p + 1)).le
  have hcA : 0 ≤ TimeRegularity.cSharpA run.W := (run.cSharpA_nonneg H)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsub : range (p + 2) ⊆ range (l + 1) := range_subset_range.2 (by omega)
  have hE : ∑ j ∈ range (p + 2), run.ampE7A p j ≤ 4 * TimeRegularity.cSharpA run.W *
      run.sig p ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ run.ampE7A_nonneg H p j).trans
      (v38_sum_ampE7A_le H hp hpl)
  have hA0 : 0 ≤ ∑ j ∈ range (p + 2), amp j := sum_nonneg fun j _ ↦ hamp0 j
  have hA : run.sig p * ∑ j ∈ range (p + 2), amp j ≤ Kamp * run.X (p + 1) :=
    (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hamp0 j) hσ).trans hamp
  have t1 : (1 + run.eps) * run.sig p ^ 2 * size ≤ 2 * B * (run.sig p * run.X (p + 1)) := by
    calc (1 + run.eps) * run.sig p ^ 2 * size
        = ((1 + run.eps) * run.sig p) * (run.sig p * size) := by ring
      _ ≤ ((1 + run.eps) * run.sig p) * (B * run.X (p + 1)) :=
          mul_le_mul_of_nonneg_left hsize (mul_nonneg (v38_one_add_eps_nonneg H) hσ)
      _ ≤ (2 * run.sig p) * (B * run.X (p + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (v38_one_add_eps_le_two H) hσ)
            (mul_nonneg hB hX)
      _ = 2 * B * (run.sig p * run.X (p + 1)) := by ring
  have t2 : Tphi * ∑ j ∈ range (p + 2), run.ampE7A p j ≤
      4 * TimeRegularity.cSharpA run.W * Kphi * (run.sig p * run.X (p + 1)) := by
    calc Tphi * ∑ j ∈ range (p + 2), run.ampE7A p j
        ≤ Tphi * (4 * TimeRegularity.cSharpA run.W * run.sig p ^ 2) :=
            mul_le_mul_of_nonneg_left hE hT0
      _ = 4 * TimeRegularity.cSharpA run.W * run.sig p * (run.sig p * Tphi) := by ring
      _ ≤ 4 * TimeRegularity.cSharpA run.W * run.sig p * (Kphi * run.X (p + 1)) :=
          mul_le_mul_of_nonneg_left hT (mul_nonneg (mul_nonneg (by norm_num) hcA) hσ)
      _ = 4 * TimeRegularity.cSharpA run.W * Kphi * (run.sig p * run.X (p + 1)) := by ring
  have t3 : run.TA l p * ∑ j ∈ range (p + 2), amp j ≤
      (2 + 4 * TimeRegularity.cSharpA run.W) * Kamp * (run.sig p * run.X (p + 1)) := by
    calc run.TA l p * ∑ j ∈ range (p + 2), amp j
        ≤ (2 + 4 * TimeRegularity.cSharpA run.W) * run.sig p ^ 2 * ∑ j ∈ range (p + 2), amp j :=
          mul_le_mul_of_nonneg_right (v38_TA_le H hp hpl) hA0
      _ = (2 + 4 * TimeRegularity.cSharpA run.W) * run.sig p *
          (run.sig p * ∑ j ∈ range (p + 2), amp j) := by linarith
      _ ≤ (2 + 4 * TimeRegularity.cSharpA run.W) * run.sig p * (Kamp * run.X (p + 1)) :=
          mul_le_mul_of_nonneg_left hA
            (mul_nonneg (add_nonneg zero_le_two (mul_nonneg (by norm_num) hcA)) hσ)
      _ = (2 + 4 * TimeRegularity.cSharpA run.W) * Kamp * (run.sig p * run.X (p + 1)) := by ring
  linarith

/-- The steer numerator is at most `v38_K σ_p X_{p+1}`. -/
private theorem v38_partS_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    (1 + run.eps) * run.sig p ^ 2 * run.sizePhiS l p + ∑ j ∈ range (p + 2), run.ampVOmS l p j ≤
      v38K run * (run.sig p * run.X (p + 1)) := by
  have hl : 2 ≤ l := by omega
  have hX := (H.X_pos (p + 1)).le
  have hϑ := run.Cvth_nonneg H
  simp only [ampVOmS]
  refine v38_part_le H hp hpl (by positivity) ?_ ?_ (v38_TphiS_nonneg H l p)
    (v38_ampPhiS_nonneg H l p)
    (v38_sig_sum_ampPhiS_le H hl hp hpl)
  · exact (v38_sig_sizePhiS_le H hl hp hpl).trans (by nlinarith)
  · exact (v38_sig_TphiS_le H hl hp hpl).trans (by nlinarith)

/-- The growth and blend numerator is at most `v38_K σ_p X_{p+1}`. -/
private theorem v38_partGB_le {run : MasterRun} (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    (1 + run.eps) * run.sig p ^ 2 * run.sizePhiGB l p +
        ∑ j ∈ range (p + 2), run.ampVOmGB l p j ≤
      v38K run * (run.sig p * run.X (p + 1)) := by
  have hX := (H.X_pos (p + 1)).le
  have hφ := abs_nonneg run.W.Cphi
  have hϑ := run.Cvth_nonneg H
  simp only [ampVOmGB]
  refine v38_part_le H hp hpl (by positivity) ?_ ?_ (v38_TphiGB_nonneg H l p)
    (v38_ampPhiGB_nonneg H l p)
    (v38_sig_sum_ampPhiGB_le H hp hpl)
  · exact (v38_sig_sizePhiGB_le H hp hpl).trans (by nlinarith)
  · exact (v38_sig_TphiGB_le H hp hpl).trans (by nlinarith)

/-- `|x| ≤ 1 + x²`. -/
private theorem v38_abs_le_one_add_sq (x : ℝ) : |x| ≤ 1 + x ^ 2 :=
  abs_le.2 ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩

/-- `v38_K ≤ ρ`. -/
private theorem v38_K_le_rho {run : MasterRun} (H : run.Facts) :
    v38K run ≤ MasterPhi.rho run.phiEnv := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 + (run.W.Cphi ^ 2 + run.W.Cvth ^ 2 + run.W.zetaHi ^ 2) :=
    ⟨_, rfl⟩
  have hsq := sq_nonneg run.W.Cphi
  have hsq2 := sq_nonneg run.W.Cvth
  have hsq3 := sq_nonneg run.W.zetaHi
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have ha : |run.W.Cphi| ≤ u := (v38_abs_le_one_add_sq _).trans (by rw [hu]; linarith)
  have hb : run.W.Cvth ≤ u :=
    ((le_abs_self _).trans (v38_abs_le_one_add_sq _)).trans (by rw [hu]; linarith)
  have hc : TimeRegularity.cSharpA run.W ≤ u := by
    have h2 : 2 * run.W.zetaHi ≤ 1 + run.W.zetaHi ^ 2 := by nlinarith [sq_nonneg (run.W.zetaHi - 1)]
    unfold TimeRegularity.cSharpA
    rw [hu]; linarith
  have hd : TimeRegularity.cSharpTheta run.W ≤ u := by unfold TimeRegularity.cSharpTheta; exact hb
  have hb0 := run.Cvth_nonneg H
  have hcT0 : 0 ≤ TimeRegularity.cSharpTheta run.W := hb0
  have hB : 2 + 2 * |run.W.Cphi| + 4 * run.W.Cvth ≤ 8 * u := by linarith
  have hKphi :
      2 + 2 * |run.W.Cphi| + 4 * run.W.Cvth + 2 + 4 * TimeRegularity.cSharpTheta
          run.W ≤ 14 * u := by
    linarith
  have hKA : 2 + 4 * TimeRegularity.cSharpA run.W ≤ 6 * u := by linarith
  have hKamp : 2 + 4 * TimeRegularity.cSharpTheta run.W ≤ 6 * u := by linarith
  have h2 : 4 * TimeRegularity.cSharpA run.W *
        (2 + 2 * |run.W.Cphi| + 4 * run.W.Cvth + 2 + 4 * TimeRegularity.cSharpTheta run.W)
      ≤ 4 * u * (14 * u) :=
    mul_le_mul (by linarith) hKphi (by positivity) (by positivity)
  have h3 : (2 + 4 * TimeRegularity.cSharpA run.W) * (2 + 4 * TimeRegularity.cSharpTheta run.W) ≤
      (6 * u) * (6 * u) :=
    mul_le_mul hKA hKamp (by positivity) (by positivity)
  have huu : u ≤ u ^ 2 := by nlinarith
  have hK : v38K run ≤ 108 * u ^ 2 := by
    unfold v38K
    nlinarith [hB, h2, h3, huu]
  have h4u : 4 * u ≤ (u + 1) ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have h256 : 256 * u ^ 4 ≤ (u + 1) ^ 8 := by
    calc 256 * u ^ 4 = (4 * u) ^ 4 := by ring
      _ ≤ ((u + 1) ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h4u 4
      _ = (u + 1) ^ 8 := by ring
  have hu2 : 108 * u ^ 2 ≤ 256 * u ^ 4 := by
    have h1 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h2 : u ^ 2 * 1 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    have h3 : u ^ 2 * u ^ 2 = u ^ 4 := by ring
    rw [h3, mul_one] at h2
    linarith
  have hg : u + 1 ≤ letterGauge run.W run.A run.P := by
    have h0 : 0 ≤ letterGauge run.W run.A run.P - (u + 1) := by
      rw [hu]
      simp only [letterGauge, TimeRegularity.letterGauge]
      ring_nf
      positivity
    linarith
  have hrho : MasterPhi.rho run.phiEnv = letterGauge run.W run.A run.P ^ 8 := rfl
  rw [hrho]
  exact hK.trans (hu2.trans (h256.trans (pow_le_pow_left₀ (by positivity) hg 8)))

/-- `ampE4 p (p + 1) = σ_p`. -/
private theorem v38_ampE4_succ {run : MasterRun} (H : run.Facts) (p : ℕ) :
    run.ampE4 p (p + 1) = run.sig p := by
  unfold ampE4 clockQuot
  rw [ite_eq_left le_rfl, Nat.add_sub_cancel, div_self (H.sig_pos p).ne', mul_one]

end VorticityLowStageStatement

open AffineCore.VorticityLowStageStatement in
/-- The leaf `V3_8` of Proposition 4.11 for every readout run. -/
theorem VorticityLowStageStatement.proof : VorticityLowStageStatement := by
  intro run H l p hl hp hpl
  have hX := H.X_pos (p + 1)
  have hσX : 0 ≤ run.sig p * run.X (p + 1) := mul_nonneg (H.sig_pos p).le hX.le
  have hK := mul_le_mul_of_nonneg_right (v38_K_le_rho H) hσX
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hX, v38_ampE4_succ H p]
    exact ((v38_partGB_le H hp hpl).trans hK).trans_eq (by ring)
  · rw [div_le_iff₀ hX, v38_ampE4_succ H p]
    exact ((v38_partS_le H hp hpl).trans hK).trans_eq (by ring)

end AffineCore

end
