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
# Proposition 4.11, row E3: the weights on the diagonal

For every profile `e` of the effective gradient, the size `SVP q` plus the weights
`∑_{j ≤ q} ampVP l q e j`, divided by `X_q`, is at most `ρ` times the E3 weight `ampE3 q q`
(`AmplitudeLowStageStatement.proof`). The ratio is `2 ζ_hi V4_8_KB`, which is below `ρ`.
-/

public section

noncomputable section

namespace AffineCore

open TimeRegularity

namespace AmplitudeLowStageStatement

/-- The gauge of the run is the letter gauge. -/
private theorem V4_8_gauge_eq (run : MasterRun) : MasterPhi.gauge run.phiEnv =
    TimeRegularity.letterGauge run.W run.A run.P := rfl

/-- The letter gauge is at least `4`. -/
private theorem V4_8_four_le_gauge (run : MasterRun) (H : run.Facts) :
    4 ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  have hz : 3 / 2 < run.W.zetaHi := H.hW.zetaHi_gt
  have hz2 : 2 ≤ run.W.zetaHi ^ 2 := by nlinarith
  have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - (2 + run.W.zetaHi ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  linarith

/-- `2 ε ≤ 1`. -/
private theorem V4_8_two_eps_le_one (run : MasterRun) (H : run.Facts) : 2 * run.eps ≤ 1 := by
  have := H.eps_le_half
  linarith

/-- `ζ_hi ≤` the letter gauge. -/
private theorem V4_8_zetaHi_le (run : MasterRun) :
    run.W.zetaHi ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - (1 + run.W.zetaHi ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  linarith [MasterPhi.le_one_add_sq run.W.zetaHi]

/-- `ζ_lo⁻¹ ≤` the letter gauge. -/
private theorem V4_8_zetaLoInv_le (run : MasterRun) :
    run.W.zetaLo⁻¹ ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - (1 + run.W.zetaLo⁻¹ ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  linarith [MasterPhi.le_one_add_sq run.W.zetaLo⁻¹]

/-- `C_W ≤` the letter gauge. -/
private theorem V4_8_CW_le (run : MasterRun) :
    run.W.CW ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - (1 + run.W.CW ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  linarith [MasterPhi.le_one_add_sq run.W.CW]

/-- `C_ϑ ≤` the letter gauge. -/
private theorem V4_8_Cvth_le (run : MasterRun) :
    run.W.Cvth ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - (1 + run.W.Cvth ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  linarith [MasterPhi.le_one_add_sq run.W.Cvth]

/-- `cSharpG ≤` the letter gauge. -/
private theorem V4_8_cSharpG_le (run : MasterRun) (H : run.Facts) :
    TimeRegularity.cSharpG run.W run.eps ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  have h : 0 ≤ TimeRegularity.letterGauge run.W run.A run.P - (1 + run.W.Cvth ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  have hε := H.eps_le_one; have hε0 := H.eps_nonneg
  change (1 + run.eps) * run.W.Cvth ≤ _
  nlinarith [sq_nonneg (run.W.Cvth - 1), H.hW.Cvth_gt]

/-- `ε_prev ≤` the letter gauge. -/
private theorem V4_8_epsGPrev_le (run : MasterRun) (H : run.Facts) :
    TimeRegularity.epsGPrev run.eps ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  change run.eps ≤ _
  linarith [H.eps_le_one, V4_8_four_le_gauge run H]

/-- `ε_old ≤` the letter gauge. -/
private theorem V4_8_epsGOld_le (run : MasterRun) (H : run.Facts) :
    TimeRegularity.epsGOld run.eps ≤ TimeRegularity.letterGauge run.W run.A run.P := by
  change run.eps ≤ _
  linarith [H.eps_le_one, V4_8_four_le_gauge run H]

/-- The E4 weights of layer `q` vanish up to `q`. -/
private theorem V4_8_sum_ampE4_low (run : MasterRun) (q : ℕ) : ∑ j ∈ Finset.range (q + 1),
    run.ampE4 q j = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  unfold MasterRun.ampE4
  rw [ite_eq_right (by omega)]

/-- The E2 weights up to `q` are nonnegative and sum to at most `1/2`. -/
private theorem V4_8_sum_E2part (run : MasterRun) (H : run.Facts) {l q : ℕ} (hql : q + 1 ≤ l) :
    0 ≤ ∑ j ∈ Finset.range (q + 1), (if 2 ≤ q then run.ampE2 q j else 0) ∧
      ∑ j ∈ Finset.range (q + 1), (if 2 ≤ q then run.ampE2 q j else 0) ≤ 1 / 2 := by
  by_cases hq2 : 2 ≤ q
  · simp only [ite_eq_left hq2]
    refine ⟨Finset.sum_nonneg fun j _ ↦ run.ampE2_nonneg H q j, ?_⟩
    have hsub : Finset.range (q + 1) ⊆ Finset.range (l + 1) :=
      Finset.range_mono (show q + 1 ≤ l + 1 by omega)
    have h1 : ∑ j ∈ Finset.range (q + 1), run.ampE2 q j ≤ ∑ j ∈ Finset.range (l + 1),
        run.ampE2 q j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ run.ampE2_nonneg H q j
    have h2 := H.ampE2_sum_small l q hq2 (by omega)
    unfold MasterRun.ampE2 at h1 ⊢
    linarith
  · simp only [ite_eq_right hq2, Finset.sum_const_zero]
    norm_num

/-- A profile summed up to `q` is at most `ε_old + ε_prev + cSharpG`. -/
private theorem V4_8_sum_e_low_le (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q)
    {e : ℕ → ℝ} (he : run.IsGProfile q l e) (hql : q ≤ l) :
    ∑ j ∈ Finset.range (q + 1), e j ≤ TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev
        run.eps +
      TimeRegularity.cSharpG run.W run.eps := by
  obtain ⟨_, heG, hePrev, heOld, he1⟩ := he
  have hO : (0 : ℝ) ≤ TimeRegularity.epsGOld run.eps := H.eps_nonneg; have hP :
      (0 : ℝ) ≤ TimeRegularity.epsGPrev run.eps := H.eps_nonneg; have hG := run.cSharpG_nonneg H
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq1' : q = 1 := by omega
    rw [Finset.sum_eq_zero fun j _ ↦ he1 hq1' j]
    linarith
  · rw [show q + 1 = q - 1 + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      show q - 1 + 1 = q by omega]
    have h3 : e q ≤ TimeRegularity.cSharpG run.W run.eps := by
      have := heG q le_rfl hql
      have hk : clockQuot run.sig (q - 1) q = 1 := by
        unfold clockQuot; exact div_self (H.sig_pos _).ne'
      rw [hk, mul_one] at this
      exact this
    linarith [hePrev hq2]

/-- `T_Ω l p ≤ (C_W + 1 + 2ε) σ_p`. -/
theorem V4_8_TOm_le (run : MasterRun) (H : run.Facts) (l p : ℕ) :
    run.TOm l p ≤ (run.W.CW + (1 + 2 * run.eps)) * run.sig p := by
  have hs := (H.sig_pos p).le
  have he := H.eps_nonneg
  have hsum : ∑ j ∈ Finset.range (l + 1), run.ampE4 p j =
      run.sig p * ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j then clockQuot run.sig p j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold MasterRun.ampE4
    split_ifs <;> simp
  unfold MasterRun.TOm hatS
  rw [Ladder.ampSum_ofFn, hsum]
  refine max_le ?_ ?_
  · nlinarith [run.CW_nonneg H]
  · calc run.sig p * ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j then clockQuot run.sig p j else 0)
        ≤ run.sig p * (1 + 2 * run.eps) := mul_le_mul_of_nonneg_left (H.kap_sum_le p l) hs
      _ ≤ (run.W.CW + (1 + 2 * run.eps)) * run.sig p := by nlinarith [run.CW_nonneg H]

/-- `TzInv l q ≤ ζ_lo⁻¹ + 1/2` for `q ≥ 2`. -/
private theorem V4_8_TzInv_le (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq2 : 2 ≤ q)
    (hql : q ≤ l) :
    run.TzInv l q ≤ run.W.zetaLo⁻¹ + 1 / 2 := by
  have hz : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  have h2 := H.ampE2_sum_small l q hq2 hql
  unfold MasterRun.TzInv hatS
  rw [Ladder.ampSum_ofFn]
  refine max_le (by linarith) ?_
  unfold MasterRun.ampE2
  linarith

/-- The size of the effective gradient ladder is at most the unit `σ_{q-1} Γ_q` times a letter
constant. -/
private theorem V4_8_TG_le (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q)
    (hql : q ≤ l) {e : ℕ → ℝ}
    (he : run.IsGProfile q l e) :
    run.TG l q e ≤ unitU run.sig run.Gam q *
      ((1 + run.eps) + 2 * run.W.Cvth +
        (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
          TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps))) := by
  have hU := run.unitU_nonneg H q
  have hε := H.eps_nonneg
  have hcv := run.Cvth_nonneg H
  have hO : (0 : ℝ) ≤ TimeRegularity.epsGOld run.eps := H.eps_nonneg; have hP :
      (0 : ℝ) ≤ TimeRegularity.epsGPrev run.eps := H.eps_nonneg; have hG := run.cSharpG_nonneg H
  have hall := he.sum_le H hq hql
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (l + 1), e j := Finset.sum_nonneg fun j _ ↦ he.1 j
  unfold MasterRun.TG hatS
  rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
  refine max_le ?_ ?_
  · have : 0 ≤ TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
        TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps) := by positivity
    nlinarith
  · have := mul_le_mul_of_nonneg_left hall hU
    nlinarith

/-- The letter constant bounding the diagonal numerator. -/
def V4_8_KB (run : MasterRun) : ℝ :=
  ((1 + run.eps) + 2 * run.W.Cvth) * run.W.zetaLo⁻¹ * run.W.CW +
    (run.W.zetaLo⁻¹ + 1 / 2) * (run.W.CW + (1 + 2 * run.eps)) *
      (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps + TimeRegularity.cSharpG
          run.W run.eps) +
    ((1 + run.eps) + 2 * run.W.Cvth +
      (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
        TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps))) *
      (run.W.CW + (1 + 2 * run.eps)) * (1 / 2)

/-- The ratio `2 ζ_hi V4_8_KB`. -/
def V4_8_ratio (run : MasterRun) : ℝ := 2 * run.W.zetaHi * V4_8_KB run

/-- `V4_8_KB` is nonnegative. -/
private theorem V4_8_KB_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V4_8_KB run := by
  have hz : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  have hcv := run.Cvth_nonneg H
  have hε := H.eps_nonneg; have hCW := run.CW_nonneg H
  have hO : (0 : ℝ) ≤ TimeRegularity.epsGOld run.eps := H.eps_nonneg; have hP :
      (0 : ℝ) ≤ TimeRegularity.epsGPrev run.eps := H.eps_nonneg; have hG := run.cSharpG_nonneg H
  unfold V4_8_KB
  positivity

/-- The ratio is nonnegative. -/
private theorem V4_8_ratio_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ V4_8_ratio run := by
  unfold V4_8_ratio
  have := V4_8_KB_nonneg run H
  have hz : 0 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  positivity

/-- The ratio is at most `ρ`. -/
private theorem V4_8_ratio_le_rho (run : MasterRun) (H : run.Facts) :
    V4_8_ratio run ≤ MasterPhi.rho run.phiEnv := by
  unfold MasterPhi.rho
  rw [V4_8_gauge_eq]
  set G := TimeRegularity.letterGauge run.W run.A run.P
  have hG4 : 4 ≤ G := V4_8_four_le_gauge run H
  have hz : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  have hε := H.eps_nonneg; have hε1 := H.eps_le_one; have hCW := run.CW_nonneg H
  have hO : (0 : ℝ) ≤ TimeRegularity.epsGOld run.eps := H.eps_nonneg; have hP :
      (0 : ℝ) ≤ TimeRegularity.epsGPrev run.eps := H.eps_nonneg; have hcG := run.cSharpG_nonneg H
  have a1 : run.W.zetaHi ≤ G := V4_8_zetaHi_le run
  have a2 : run.W.zetaLo⁻¹ ≤ G := V4_8_zetaLoInv_le run
  have a3 : run.W.CW ≤ G := V4_8_CW_le run
  have a4 : TimeRegularity.cSharpG run.W run.eps ≤ G := V4_8_cSharpG_le run H
  have a5 : TimeRegularity.epsGPrev run.eps ≤ G := V4_8_epsGPrev_le run H
  have a6 : TimeRegularity.epsGOld run.eps ≤ G := V4_8_epsGOld_le run H
  have a7 : run.W.Cvth ≤ G := V4_8_Cvth_le run
  have b1 : ((1 + run.eps) + 2 * run.W.Cvth) * run.W.zetaLo⁻¹ * run.W.CW ≤ 3 * G * G * G := by
    have t : ((1 + run.eps) + 2 * run.W.Cvth) * run.W.zetaLo⁻¹ ≤ 3 * G * G :=
      mul_le_mul (by linarith) a2 hz (by linarith)
    exact mul_le_mul t a3 hCW (by positivity)
  have b2 : (run.W.zetaLo⁻¹ + 1 / 2) * (run.W.CW + (1 + 2 * run.eps)) *
      (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
          TimeRegularity.cSharpG run.W run.eps)
      ≤ (2 * G) * (2 * G) * (3 * G) := by
    have t1 : run.W.zetaLo⁻¹ + 1 / 2 ≤ 2 * G := by linarith
    have t2 : run.W.CW + (1 + 2 * run.eps) ≤ 2 * G := by linarith
    have t3 : TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
        TimeRegularity.cSharpG run.W run.eps ≤ 3 * G := by linarith
    exact mul_le_mul (mul_le_mul t1 t2 (by linarith) (by linarith)) t3 (by linarith) (by positivity)
  have b3 :
      ((1 + run.eps) + 2 * run.W.Cvth +
        (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
          TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps))) *
      (run.W.CW + (1 + 2 * run.eps)) * (1 / 2) ≤ (8 * G) * (2 * G) * (1 / 2) := by
    have t1 : (1 + run.eps) + 2 * run.W.Cvth +
        (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
          TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps)) ≤ 8 * G := by
      nlinarith
    have t2 : run.W.CW + (1 + 2 * run.eps) ≤ 2 * G := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul t1 t2 (by linarith) (by linarith)) (by norm_num)
  have hKB : V4_8_KB run ≤ 3 * G ^ 3 + 12 * G ^ 3 + 8 * G ^ 2 := by
    unfold V4_8_KB
    nlinarith
  have hKB3 : V4_8_KB run ≤ 17 * G ^ 3 := by nlinarith
  have hr : V4_8_ratio run ≤ 34 * G ^ 4 := by
    unfold V4_8_ratio
    have := V4_8_KB_nonneg run H
    calc 2 * run.W.zetaHi * V4_8_KB run ≤
          2 * G * (17 * G ^ 3) := mul_le_mul (by linarith) hKB3 this (by positivity)
      _ = 34 * G ^ 4 := by ring
  have hpow : 34 * G ^ 4 ≤ G ^ 8 := by
    have h4 : (4 : ℝ) ^ 4 ≤ G ^ 4 := pow_le_pow_left₀ (by norm_num) hG4 4
    have h0 : 0 ≤ G ^ 4 := by positivity
    calc 34 * G ^ 4 ≤ 4 ^ 4 * G ^ 4 := by nlinarith
      _ ≤ G ^ 4 * G ^ 4 := mul_le_mul_of_nonneg_right h4 h0
      _ = G ^ 8 := by ring
  linarith

/-- `V4_8_stmt l q` with the ratio `V4_8_ratio`. -/
private theorem V4_8_with_ratio (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q)
    (hql : q + 1 ≤ l) : run.V4_8_stmt l q (V4_8_ratio run) := by
  intro e he
  have hσ : 0 < run.sig q := H.sig_pos q
  have hσ' : 0 ≤ run.sig (q - 1) := (H.sig_pos _).le
  have hX : 0 < run.X q := H.X_pos q
  have hU : 0 ≤ unitU run.sig run.Gam q := run.unitU_nonneg H q
  have hPb : 0 ≤ run.Pamp q (run.tB q) := H.P_end_nonneg q hq
  have hN : 0 ≤ run.Ninv q := H.Ninv_nonneg q
  have hz : 0 ≤ run.W.zetaLo⁻¹ := inv_nonneg.2 H.hW.zetaLo_pos.le
  have hzH : 0 ≤ run.W.zetaHi := by linarith [H.hW.zetaHi_gt]
  have hε := H.eps_nonneg; have hCW := run.CW_nonneg H
  have hO : (0 : ℝ) ≤ TimeRegularity.epsGOld run.eps := H.eps_nonneg; have hP :
      (0 : ℝ) ≤ TimeRegularity.epsGPrev run.eps := H.eps_nonneg; have hcG := run.cSharpG_nonneg H
  have h2ε := V4_8_two_eps_le_one run H
  have hTOm0 := run.TOm_nonneg H l q
  have hTOm := V4_8_TOm_le run H l q
  have hcv := run.Cvth_nonneg H
  have hTG := V4_8_TG_le run H hq (by omega) he
  obtain ⟨hE20, hE2⟩ := V4_8_sum_E2part run H hql
  have hesum0 : 0 ≤ ∑ j ∈ Finset.range (q + 1), e j := Finset.sum_nonneg fun j _ ↦ he.1 j
  have hesum := V4_8_sum_e_low_le run H hq he (by omega)
  have hsum : ∑ j ∈ Finset.range (q + 1), run.ampVP l q e j =
      run.Ninv q * (run.TzInv l q * run.TOm l q *
        (unitU run.sig run.Gam q * ∑ j ∈ Finset.range (q + 1), e j) +
        run.TG l q e * run.TOm l q * ∑ j ∈ Finset.range (q + 1),
          (if 2 ≤ q then run.ampE2 q j else 0) +
        run.TG l q e * run.TzInv l q * ∑ j ∈ Finset.range (q + 1), run.ampE4 q j) := by
    unfold MasterRun.ampVP
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hT2 : run.TzInv l q * run.TOm l q *
      (unitU run.sig run.Gam q * ∑ j ∈ Finset.range (q + 1), e j) ≤
      (run.W.zetaLo⁻¹ + 1 / 2) * ((run.W.CW + (1 + 2 * run.eps)) * run.sig q) *
        (unitU run.sig run.Gam q *
            (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
          TimeRegularity.cSharpG run.W run.eps)) := by
    rcases Nat.lt_or_ge q 2 with hq1 | hq2
    · have hq1' : q = 1 := by omega
      rw [Finset.sum_eq_zero fun j _ ↦ he.2.2.2.2 hq1' j, mul_zero, mul_zero]
      positivity
    · exact mul_le_mul (mul_le_mul (V4_8_TzInv_le run H hq2 (by omega)) hTOm hTOm0 (by linarith))
        (mul_le_mul_of_nonneg_left hesum hU) (mul_nonneg hU hesum0) (by positivity)
  have hT3 : run.TG l q e * run.TOm l q * ∑ j ∈ Finset.range (q + 1),
      (if 2 ≤ q then run.ampE2 q j else 0) ≤
      (unitU run.sig run.Gam q *
        ((1 + run.eps) + 2 * run.W.Cvth +
          (TimeRegularity.epsGOld run.eps + TimeRegularity.epsGPrev run.eps +
            TimeRegularity.cSharpG run.W run.eps * (1 + 2 * run.eps)))) *
        ((run.W.CW + (1 + 2 * run.eps)) * run.sig q) * (1 / 2) :=
    mul_le_mul (mul_le_mul hTG hTOm hTOm0 (by positivity)) hE2 hE20 (by positivity)
  have hSVP : run.SVP q ≤ run.Ninv q *
      (((1 + run.eps) + 2 * run.W.Cvth) * unitU run.sig run.Gam q * run.W.zetaLo⁻¹ *
        (run.W.CW * run.sig q)) := by
    unfold MasterRun.SVP
    refine mul_le_mul_of_nonneg_left ?_ hN
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hCW hσ.le)
    refine mul_le_mul_of_nonneg_right ?_ hz
    refine mul_le_mul_of_nonneg_right ?_ hU
    linarith
  have hnum : run.SVP q + ∑ j ∈ Finset.range (q + 1), run.ampVP l q e j ≤
      run.Ninv q * (unitU run.sig run.Gam q * run.sig q * V4_8_KB run) := by
    rw [hsum, V4_8_sum_ampE4_low, mul_zero, add_zero]
    have hrest := mul_le_mul_of_nonneg_left (add_le_add hT2 hT3) hN
    refine (add_le_add hSVP hrest).trans (le_of_eq ?_)
    unfold V4_8_KB
    ring
  have hNin : run.Ninv q ≤ 2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) /
      run.sig q ^ 2 := by
    have h := H.Ninv_le q hq
    have ha : 0 ≤ run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q) := by positivity
    have hden : run.sig q ^ 2 / 2 ≤ (1 - run.eps) * run.sig q ^ 2 := by
      nlinarith [sq_nonneg (run.sig q)]
    have hpos : 0 < run.sig q ^ 2 / 2 := by positivity
    calc run.Ninv q ≤ run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q) /
          ((1 - run.eps) * run.sig q ^ 2) := h
      _ ≤ run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q) / (run.sig q ^ 2 / 2) :=
          div_le_div_of_nonneg_left ha hpos hden
      _ = 2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) / run.sig q ^ 2 := by ring
  have hKB0 := V4_8_KB_nonneg run H
  have hprod : run.Ninv q * (unitU run.sig run.Gam q * run.sig q * V4_8_KB run) ≤
      2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) * run.sig (q - 1) * run.Gam q *
        V4_8_KB run / run.sig q := by
    calc run.Ninv q * (unitU run.sig run.Gam q * run.sig q * V4_8_KB run)
        ≤ (2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) / run.sig q ^ 2) *
            (unitU run.sig run.Gam q * run.sig q * V4_8_KB run) :=
          mul_le_mul_of_nonneg_right hNin (mul_nonneg (mul_nonneg hU hσ.le) hKB0)
      _ = 2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) * run.sig (q - 1) * run.Gam q *
          V4_8_KB run / run.sig q := by
          unfold unitU
          field_simp
  have hΓX : run.Gam q ≤ run.X q := H.Gam_le_X q hq
  have htarget : run.ampE3 q q = (1 + 2 * run.eps) * run.Pamp q (run.tB q) *
      (run.sig (q - 1) / run.sig q) := by
    unfold MasterRun.ampE3 clockQuotPlus
    rw [ite_eq_left le_rfl, ite_eq_left rfl, mul_one]
  rw [div_le_iff₀ hX, htarget]
  calc run.SVP q + ∑ j ∈ Finset.range (q + 1), run.ampVP l q e j
      ≤ 2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) * run.sig (q - 1) * run.Gam q *
        V4_8_KB run / run.sig q :=
        hnum.trans hprod
    _ ≤ 2 * (run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q)) * run.sig (q - 1) * run.X q *
        V4_8_KB run / run.sig q := by
        gcongr
    _ = V4_8_ratio run * ((1 + run.eps) * run.Pamp q (run.tB q) * (run.sig (q - 1) / run.sig q)) *
        run.X q := by
        unfold V4_8_ratio
        field_simp
    _ ≤ V4_8_ratio run * ((1 + 2 * run.eps) * run.Pamp q (run.tB q) *
        (run.sig (q - 1) / run.sig q)) * run.X q := by
        have hr0 := V4_8_ratio_nonneg run H
        have hq0 : 0 ≤ run.sig (q - 1) / run.sig q := div_nonneg hσ' hσ.le
        have h12 : (1 + run.eps) ≤ 1 + 2 * run.eps := by linarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hPb) hq0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hr0) hX.le

/-- The diagonal E3 weight is nonnegative. -/
private theorem V4_8_ampE3_self_nonneg (run : MasterRun) (H : run.Facts) {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ run.ampE3 q q := by
  unfold MasterRun.ampE3 clockQuotPlus
  rw [ite_eq_left le_rfl, ite_eq_left rfl, mul_one]
  exact mul_nonneg (mul_nonneg (by linarith [H.eps_nonneg]) (H.P_end_nonneg q hq))
    (div_nonneg (H.sig_pos _).le (H.sig_pos _).le)

end AmplitudeLowStageStatement

open AffineCore.AmplitudeLowStageStatement in
/-- The leaf `V4_8` of Proposition 4.11 for every readout run. -/
theorem AmplitudeLowStageStatement.proof : AmplitudeLowStageStatement := by
  intro run H l q hl hq hql e he
  exact (V4_8_with_ratio run H hq hql e he).trans
    (mul_le_mul_of_nonneg_right (V4_8_ratio_le_rho run H) (V4_8_ampE3_self_nonneg run H hq))

end AffineCore

end
