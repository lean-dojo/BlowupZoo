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
# Proposition 4.11, row E2: the weights off the diagonal

For `q < j ≤ l`, the weight `ampVrho l q j` divided by `X_j` is at most `ρ = gauge^8` times the E2
weight `ampE2 q j` (`CovectorLogHighStageStatement.proof`). The proof writes every weight through
clock quotients and bounds the sizes `T21`, `T_Ω`, `T22` by tilt sizes, scales and window letters.
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace CovectorLogHighStageStatement

open Ladders TimeRegularity MasterRun

/-- Expansion of the two-term sum of products `∑_s (∏_{s' ≠ s} a_{s'}) f_s`. -/
theorem fin_two_sum (a b : ℝ) (f g : ℕ → ℝ) (j : ℕ) :
    ∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s, ![a, b] s') * ![f, g] s j = b * f j + a * g j := by
  have e0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [Fin.sum_univ_two, e0, e1]

/-- The E4 weight for `j ≥ p + 1` is `σ_p (σ_p / σ_{j-1})`. -/
private theorem ampE4_eq (run : MasterRun) {p j : ℕ} (h : p + 1 ≤ j) :
    run.ampE4 p j = run.sig p * (run.sig p / run.sig (j - 1)) := by
  simp only [MasterRun.ampE4, clockQuot, ite_eq_left h]

/-- The E1 weight for `j ≥ q` is `s_q (σ_{q-1} / σ_{j-1})`. -/
private theorem ampE1_eq (run : MasterRun) {q j : ℕ} (h : q ≤ j) :
    run.ampE1 q j = run.s q * (run.sig (q - 1) / run.sig (j - 1)) := by
  simp only [MasterRun.ampE1, clockQuot, ite_eq_left h]

/-- The E2 weight for `j ≥ q` is `(Γ_q / X_j)(σ_{q-1} / σ_{j-1})`. -/
private theorem ampE2_eq (run : MasterRun) {q j : ℕ} (h : q ≤ j) :
    run.ampE2 q j = run.Gam q / run.X j * (run.sig (q - 1) / run.sig (j - 1)) := by
  simp only [MasterRun.ampE2, clockQuot, ite_eq_left h]

/-- The E7 weight of `θ_{p,q}` for `j ≥ p + 1` and `j ≥ q` is `cSharpTheta s_q (σ_{q-1} / σ_{j-1})`.
-/
private theorem ampE7theta_eq (run : MasterRun) {p q j : ℕ} (hp : 1 ≤ p) (h : p + 1 ≤ j)
    (hqj : q ≤ j) :
    run.ampE7theta p q j = TimeRegularity.cSharpTheta run.W *
      (run.s q * (run.sig (q - 1) / run.sig (j - 1))) := by
  have hmax : max (p + 1) 2 ≤ j := max_le h (by omega)
  simp only [MasterRun.ampE7theta, sHat, clockQuot, ite_eq_left hmax, min_eq_right hqj]

/-- The E4 weights sum to at most `(1 + 2ε) σ_p`. -/
theorem sum_ampE4_le (run : MasterRun) (H : run.Facts) (p l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE4 p j ≤ (1 + 2 * run.eps) * run.sig p := by
  calc ∑ j ∈ Finset.range (l + 1), run.ampE4 p j
      = ∑ j ∈ Finset.range (l + 1), run.sig p * (if p + 1 ≤ j then clockQuot run.sig p j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by unfold MasterRun.ampE4; split_ifs <;> simp
    _ = run.sig p * ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j then clockQuot run.sig p j else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ run.sig p * (1 + 2 * run.eps) :=
      mul_le_mul_of_nonneg_left (H.kap_sum_le p l) (H.sig_pos p).le
    _ = (1 + 2 * run.eps) * run.sig p := mul_comm _ _

/-- The theta amplitude sum is at most the head mass plus the last scale times the clock budget. -/
theorem sum_ampE7theta_le_of_lt (run : MasterRun) (H : run.Facts) {p q : ℕ}
    (hp : 1 ≤ p) (hpq : p < q)
    (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7theta p q j ≤
      TimeRegularity.cSharpTheta run.W * ((run.s (p + 1) + run.eps * run.s (p + 1)) +
        run.s q * (1 + 2 * run.eps)) := by
  have hc0 : 0 ≤ TimeRegularity.cSharpTheta run.W := run.cSharpTheta_nonneg H
  have hpt : ∀ j ∈ Finset.range (l + 1), run.ampE7theta p q j ≤
      TimeRegularity.cSharpTheta run.W * ((if j ∈ Finset.Icc (p + 1) q then run.s j else 0) +
        run.s q * (if q ≤ j then clockQuot run.sig (q - 1) j else 0)) := by
    intro j _
    have hι : 0 ≤ run.s q * (if q ≤ j then clockQuot run.sig (q - 1) j else 0) :=
      mul_nonneg (H.s_nonneg q) (ite_nonneg (run.clockQuot_nonneg H _ _))
    by_cases h1 : p + 1 ≤ j
    · have hmax : max (p + 1) 2 ≤ j := max_le h1 (by omega)
      by_cases h2 : j ≤ q
      · have hsHat : sHat run.s run.sig q j = run.s j := by
          simp only [sHat, min_eq_left h2, clockQuot, div_self (H.sig_pos (j - 1)).ne', mul_one]
        rw [MasterRun.ampE7theta, ite_eq_left hmax, hsHat, ite_eq_left (Finset.mem_Icc.2 ⟨h1, h2⟩)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hι) hc0
      · have hqj : q ≤ j := by omega
        rw [MasterRun.ampE7theta, ite_eq_left hmax,
            ite_eq_right (fun h ↦ h2 (Finset.mem_Icc.1 h).2), ite_eq_left hqj,
          zero_add, sHat, min_eq_right hqj]
    · have hmax : ¬ max (p + 1) 2 ≤ j := fun h ↦ h1 ((le_max_left _ _).trans h)
      have hnot : j ∉ Finset.Icc (p + 1) q := fun h ↦ h1 (Finset.mem_Icc.1 h).1
      rw [MasterRun.ampE7theta, ite_eq_right hmax, ite_eq_right hnot, zero_add]
      exact mul_nonneg hc0 hι
  have hk := H.kap_sum_le (q - 1) l
  rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hk
  have htail : ∑ j ∈ Finset.Icc (p + 2) q, run.s j ≤ run.eps * run.s (p + 1) :=
    H.s_tail_le (p + 1) q (by omega)
  have hhead : ∑ j ∈ Finset.range (l + 1), (if j ∈ Finset.Icc (p + 1) q then run.s j else 0) ≤
      run.s (p + 1) + run.eps * run.s (p + 1) := by
    rw [Finset.sum_ite_mem]
    calc ∑ j ∈ Finset.range (l + 1) ∩ Finset.Icc (p + 1) q, run.s j
        ≤ ∑ j ∈ Finset.Icc (p + 1) q, run.s j :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ H.s_nonneg j
      _ = run.s (p + 1) + ∑ j ∈ Finset.Icc (p + 2) q, run.s j := by
          rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega : p + 1 ≤ q),
              ← Finset.Icc_add_one_left_eq_Ioc,
            show p + 1 + 1 = p + 2 by omega]
      _ ≤ run.s (p + 1) + run.eps * run.s (p + 1) := add_le_add le_rfl htail
  calc ∑ j ∈ Finset.range (l + 1), run.ampE7theta p q j
      ≤ ∑ j ∈ Finset.range (l + 1), TimeRegularity.cSharpTheta run.W *
          ((if j ∈ Finset.Icc (p + 1) q then run.s j else 0) +
            run.s q * (if q ≤ j then clockQuot run.sig (q - 1) j else 0)) := Finset.sum_le_sum hpt
    _ = TimeRegularity.cSharpTheta run.W * (∑ j ∈ Finset.range (l + 1),
        (if j ∈ Finset.Icc (p + 1) q then run.s j else 0) +
          run.s q * ∑ j ∈ Finset.range (l + 1),
            (if q ≤ j then clockQuot run.sig (q - 1) j else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ TimeRegularity.cSharpTheta run.W * ((run.s (p + 1) + run.eps * run.s (p + 1)) +
        run.s q * (1 + 2 * run.eps)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hhead (mul_le_mul_of_nonneg_left hk (H.s_nonneg q))) hc0

/-- For `p + 2 ≤ q` the E7 weights sum to at most `cSharpTheta (1 + 2ε)² s_{p+1}`. -/
theorem sum_ampE7theta_le (run : MasterRun) (H : run.Facts) {p q : ℕ} (hp : 1 ≤ p) (hpq : p + 2 ≤ q)
    (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7theta p q j ≤
      TimeRegularity.cSharpTheta run.W *
          (run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps))) := by
  have hsq : run.s q ≤ run.eps * run.s (p + 1) :=
    (Finset.single_le_sum (fun j _ ↦ H.s_nonneg j) (Finset.mem_Icc.2 ⟨hpq, le_rfl⟩)).trans
      (H.s_tail_le (p + 1) q (by omega))
  refine (sum_ampE7theta_le_of_lt run H hp (by omega) l).trans
    (mul_le_mul_of_nonneg_left ?_ (run.cSharpTheta_nonneg H))
  have h1 := mul_le_mul_of_nonneg_right hsq (by linarith [H.eps_nonneg] : 0 ≤ 1 + 2 * run.eps)
  have h2 := mul_nonneg (H.s_nonneg (p + 1)) H.eps_nonneg
  nlinarith [mul_nonneg h2 H.eps_nonneg]

/-- The size `T21 l q` is at most `2 s_q (C_ϑ + 1 + 2ε)`. -/
private theorem T21_le (run : MasterRun) (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q) :
    run.T21 l q ≤ 2 * (run.s q * (run.W.Cvth + (1 + 2 * run.eps))) := by
  have hs := H.s_nonneg q
  have hC := run.Cvth_nonneg H
  have he := H.eps_nonneg
  refine hatS_le ?_ ?_
  · nlinarith
  · rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
    have := run.sum_ampE1_le H hq l
    nlinarith

/-- The size `T_Ω l p` is at most `σ_p (C_W + 1 + 2ε)`. -/
private theorem TOm_le (run : MasterRun) (H : run.Facts) (l p : ℕ) :
    run.TOm l p ≤ run.sig p * (run.W.CW + (1 + 2 * run.eps)) := by
  have hs := (H.sig_pos p).le
  have hC := run.CW_nonneg H
  have he := H.eps_nonneg
  refine hatS_le ?_ ?_
  · nlinarith
  · rw [Ladder.ampSum_ofFn]
    have := sum_ampE4_le run H p l
    nlinarith

/-- The size `T22 l p q` is at most an explicit multiple of `s_{p+1}`. -/
private theorem T22_le (run : MasterRun) (H : run.Facts) {l p q : ℕ} (hp : 1 ≤ p)
    (hpq : p + 2 ≤ q) :
    run.T22 l p q ≤
      2 *
        (run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
          (run.W.Cvth + TimeRegularity.cSharpTheta run.W))) := by
  have hs := H.s_nonneg (p + 1)
  have hC := run.Cvth_nonneg H
  have hc := run.cSharpTheta_nonneg H
  have he := H.eps_nonneg
  have he1 : 1 + run.eps ≤ (1 + 2 * run.eps) * (1 + 2 * run.eps) := by nlinarith
  refine hatS_le ?_ ?_
  · have : (1 + run.eps) * run.W.Cvth ≤ (1 + 2 * run.eps) * (1 + 2 * run.eps) *
        (run.W.Cvth + TimeRegularity.cSharpTheta run.W) :=
      mul_le_mul he1 (le_add_of_nonneg_right hc) hC (by positivity)
    nlinarith
  · rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
    have h7 := sum_ampE7theta_le run H hp hpq l
    have : TimeRegularity.cSharpTheta run.W *
        (run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps))) ≤
        run.s (p + 1) * ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
          (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) := by
      nlinarith [mul_nonneg hs (mul_nonneg
          (by positivity : (0 : ℝ) ≤ (1 + 2 * run.eps) * (1 + 2 * run.eps)) hC)]
    linarith

/-- The letters `C_W`, `C_ϑ` and `cSharpTheta` are at most the gauge. -/
theorem letters_le_gauge (env : MasterPhi.Env) :
    env.W.CW ≤ MasterPhi.gauge env ∧ env.W.Cvth ≤ MasterPhi.gauge env ∧ TimeRegularity.cSharpTheta
        env.W ≤
      MasterPhi.gauge env := by
  have h2 := MasterPhi.le_one_add_sq env.W.CW
  have h3 := MasterPhi.le_one_add_sq env.W.Cvth
  have g2 : 0 ≤ MasterPhi.gauge env - 2 - env.W.CW ^ 2 := by
    unfold MasterPhi.gauge letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  have g3 : 0 ≤ MasterPhi.gauge env - 2 - env.W.Cvth ^ 2 := by
    unfold MasterPhi.gauge letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  refine ⟨?_, ?_, ?_⟩ <;> [skip; skip; unfold TimeRegularity.cSharpTheta] <;> linarith

/-- `x + y ≤ g b` for `x, y ≤ b`, `b ≥ 0` and `g ≥ 2`. -/
private theorem add_le_gauge_mul {g x y b : ℝ} (hg : 2 ≤ g) (hx : x ≤ b) (hy : y ≤ b) (hb : 0 ≤ b) :
    x + y ≤ g * b := by nlinarith

/-- The polynomial in `ε` and the letters that bounds the ratio is at most `ρ`, for `0 ≤ ε ≤ 1/2`.
-/
private theorem poly_le_rho (env : MasterPhi.Env) (he0 : 0 ≤ env.eps) (he1 : env.eps ≤ 1 / 2)
    (hCW : 0 ≤ env.W.CW)
    (hCv : 0 ≤ env.W.Cvth) :
    (1 + 2 * env.eps) * (env.W.Cvth + env.W.CW + 2 * (1 + 2 * env.eps) +
        (1 + 2 * env.eps) * (1 + 2 * env.eps) * env.eps * env.eps *
          (env.W.Cvth + TimeRegularity.cSharpTheta env.W) +
        TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps)) *
            (1 + 2 * env.eps) * env.eps) ≤
          MasterPhi.rho env := by
  obtain ⟨hCWg, hCvg, hcsg⟩ := letters_le_gauge env
  have hcs0 : 0 ≤ TimeRegularity.cSharpTheta env.W := hCv
  set g := MasterPhi.gauge env with hg
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge env
  have h1g : 1 + 2 * env.eps ≤ g := by linarith
  have hg0 : 0 ≤ g := by linarith
  have hg1 : 1 ≤ g := by linarith
  have hgg : 0 ≤ g * g := mul_nonneg hg0 hg0
  have t1 : env.W.Cvth + env.W.CW ≤ g * g := add_le_gauge_mul hg2 hCvg hCWg hg0
  have t2 : 2 * (1 + 2 * env.eps) ≤ g * g := mul_le_mul hg2 h1g (by linarith) hg0
  have hee : env.eps * env.eps ≤ 1 := by nlinarith
  have t3 : (1 + 2 * env.eps) * (1 + 2 * env.eps) * env.eps * env.eps *
      (env.W.Cvth + TimeRegularity.cSharpTheta env.W) ≤
      (g * g) * (g * g) := by
    have a : (1 + 2 * env.eps) * (1 + 2 * env.eps) * env.eps * env.eps ≤ g * g := by nlinarith
    exact mul_le_mul a (add_le_gauge_mul hg2 hCvg hcsg hg0) (by positivity) hgg
  have t4 : TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps)) * (1 + 2 * env.eps) *
      env.eps ≤ (g * g) * (g * g) := by
    have a : TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps)) ≤ g * (g * g) :=
      mul_le_mul hcsg (add_le_gauge_mul hg2 hCWg h1g hg0) (by positivity) hg0
    have b : (1 + 2 * env.eps) * env.eps ≤ g := by nlinarith
    calc TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps)) *
          (1 + 2 * env.eps) * env.eps
        = (TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps))) *
          ((1 + 2 * env.eps) * env.eps) := by ring
      _ ≤ (g * (g * g)) * g := mul_le_mul a b (by positivity) (by positivity)
      _ = (g * g) * (g * g) := by ring
  have s12 : env.W.Cvth + env.W.CW + 2 * (1 + 2 * env.eps) ≤ g * (g * g) :=
    add_le_gauge_mul hg2 t1 t2 hgg
  have s34 : (1 + 2 * env.eps) * (1 + 2 * env.eps) * env.eps * env.eps *
      (env.W.Cvth + TimeRegularity.cSharpTheta env.W) +
      TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps)) *
          (1 + 2 * env.eps) * env.eps ≤
        g * ((g * g) * (g * g)) :=
    add_le_gauge_mul hg2 t3 t4 (by positivity)
  have s1234 : env.W.Cvth + env.W.CW + 2 * (1 + 2 * env.eps) +
        (1 + 2 * env.eps) * (1 + 2 * env.eps) * env.eps * env.eps *
          (env.W.Cvth + TimeRegularity.cSharpTheta env.W) +
        TimeRegularity.cSharpTheta env.W * (env.W.CW + (1 + 2 * env.eps)) *
            (1 + 2 * env.eps) * env.eps ≤
      g * (g * ((g * g) * (g * g))) := by
    have up : g * (g * g) ≤ g * ((g * g) * (g * g)) := by nlinarith
    have := add_le_gauge_mul hg2 (s12.trans up) s34 (by positivity)
    linarith
  calc (1 + 2 * env.eps) * _ ≤ g * (g * (g * ((g * g) * (g * g)))) :=
        mul_le_mul h1g s1234 (by positivity) hg0
    _ ≤ g * (g * (g * ((g * g) * (g * g)))) * g := le_mul_of_one_le_right (by positivity) hg1
    _ = MasterPhi.rho env := by rw [MasterPhi.rho, ← hg]; ring

end CovectorLogHighStageStatement

open Ladders TimeRegularity MasterRun AffineCore.CovectorLogHighStageStatement in
/-- The leaf `V2_7` of Proposition 4.11 for every readout run. -/
theorem CovectorLogHighStageStatement.proof : CovectorLogHighStageStatement := by
  intro run H l q _ hq hql j hqj _
  have he := H.eps_nonneg
  have hCW := run.CW_nonneg H
  have hCv := run.Cvth_nonneg H
  have hcs : 0 ≤ TimeRegularity.cSharpTheta run.W := run.cSharpTheta_nonneg H
  have hsq := H.s_nonneg q
  have hG := H.Gam_nonneg q
  have hσq := H.sig_pos (q - 1)
  have hσj := H.sig_pos (j - 1)
  have hX := H.X_pos j
  have hκ : 0 ≤ run.sig (q - 1) / run.sig (j - 1) := div_nonneg hσq.le hσj.le
  have h1e : 0 ≤ 1 + 2 * run.eps := by linarith
  have hsG : run.s q * run.sig (q - 1) ≤ (1 + 2 * run.eps) * run.Gam q := H.s_sig_le_Gam q hq
  have hσsucc : run.sig (q - 2) ≤ run.eps * run.sig (q - 1) := by
    have := H.sig_le_eps_sig_succ (q - 2)
    rwa [show q - 2 + 1 = q - 1 by omega] at this
  have hσsum : ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p ≤
      (1 + 2 * run.eps) * (run.eps * run.sig (q - 1)) :=
    (H.sig_sum_le (q - 2)).trans (mul_le_mul_of_nonneg_left hσsucc h1e)
  have hssq : ∑ p ∈ Finset.Icc 1 (q - 2), run.s (p + 1) * run.sig p ^ 2 ≤
      (1 + 2 * run.eps) * ((run.eps * run.Gam q) * (run.eps * run.sig (q - 1))) := by
    rcases Nat.eq_or_lt_of_le hq with h2 | h3
    · subst h2
      rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
      positivity
    · have h3' : 3 ≤ q := h3
      calc ∑ p ∈ Finset.Icc 1 (q - 2), run.s (p + 1) * run.sig p ^ 2
          ≤ (1 + 2 * run.eps) * (run.s (q - 1) * run.sig (q - 2) ^ 2) := H.s_sig_sq_sum_le q h3'
        _ = (1 + 2 * run.eps) * ((run.s (q - 1) * run.sig (q - 2)) * run.sig (q - 2)) := by ring
        _ ≤ (1 + 2 * run.eps) * ((run.eps * run.Gam q) * (run.eps * run.sig (q - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (H.frak_s_le q h3') hσsucc (H.sig_pos _).le
              (mul_nonneg he hG)) h1e
  have hT21 := T21_le run H (l := l) (by omega : 1 ≤ q)
  have hTOm := TOm_le run H l
  have htop : run.T21 l q * run.ampE4 (q - 1) j + run.TOm l (q - 1) * (2 * run.ampE1 q j) ≤
      2 * ((1 + 2 * run.eps) * run.Gam q) * (run.W.Cvth + run.W.CW + 2 * (1 + 2 * run.eps)) *
        (run.sig (q - 1) / run.sig (j - 1)) := by
    rw [ampE4_eq run (show q - 1 + 1 ≤ j by omega), ampE1_eq run hqj.le]
    have b1 := mul_le_mul_of_nonneg_right hT21 hσq.le
    have b2 := mul_le_mul_of_nonneg_right (hTOm (q - 1)) (mul_nonneg zero_le_two hsq)
    have b3 : 2 * (run.s q * run.sig (q - 1)) * (run.W.Cvth + run.W.CW + 2 * (1 + 2 * run.eps)) ≤
        2 * ((1 + 2 * run.eps) * run.Gam q) * (run.W.Cvth + run.W.CW + 2 * (1 + 2 * run.eps)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsG zero_le_two) (by positivity)
    calc run.T21 l q * (run.sig (q - 1) * (run.sig (q - 1) / run.sig (j - 1))) +
          run.TOm l (q - 1) * (2 * (run.s q * (run.sig (q - 1) / run.sig (j - 1))))
        = (run.T21 l q * run.sig (q - 1) + run.TOm l (q - 1) * (2 * run.s q)) *
            (run.sig (q - 1) / run.sig (j - 1)) := by ring
      _ ≤ (2 * (run.s q * (run.W.Cvth + (1 + 2 * run.eps))) * run.sig (q - 1) +
            run.sig (q - 1) * (run.W.CW + (1 + 2 * run.eps)) * (2 * run.s q)) *
            (run.sig (q - 1) / run.sig (j - 1)) := mul_le_mul_of_nonneg_right (add_le_add b1 b2) hκ
      _ = 2 * (run.s q * run.sig (q - 1)) * (run.W.Cvth + run.W.CW + 2 * (1 + 2 * run.eps)) *
            (run.sig (q - 1) / run.sig (j - 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b3 hκ
  have hold : ∀ p ∈ Finset.Icc 1 (q - 2),
      run.T22 l p q * run.ampE4 p j + run.TOm l p * (2 * run.ampE7theta p q j) ≤
        (2 * ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
            (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) /
          run.sig (j - 1)) *
            (run.s (p + 1) * run.sig p ^ 2) +
          (2 * (TimeRegularity.cSharpTheta run.W * run.s q) * (run.W.CW + (1 + 2 * run.eps)) *
            (run.sig (q - 1) / run.sig (j - 1))) * run.sig p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_Icc.1 hp
    rw [ampE4_eq run (show p + 1 ≤ j by omega), ampE7theta_eq run hp1 (by omega) hqj.le]
    refine add_le_add ?_ ?_
    · have := mul_le_mul_of_nonneg_right (T22_le run H (l := l) hp1 (by omega : p + 2 ≤ q))
        (mul_nonneg (H.sig_pos p).le (div_nonneg (H.sig_pos p).le hσj.le))
      exact this.trans (le_of_eq (by ring))
    · have := mul_le_mul_of_nonneg_right (hTOm p)
        (mul_nonneg zero_le_two (mul_nonneg hcs (mul_nonneg hsq hκ)))
      exact this.trans (le_of_eq (by ring))
  have holdsum : ∑ p ∈ Finset.Icc 1 (q - 2),
      (run.T22 l p q * run.ampE4 p j + run.TOm l p * (2 * run.ampE7theta p q j)) ≤
        2 * ((1 + 2 * run.eps) * run.Gam q) *
          ((1 + 2 * run.eps) * (1 + 2 * run.eps) * run.eps * run.eps *
            (run.W.Cvth + TimeRegularity.cSharpTheta run.W) +
            TimeRegularity.cSharpTheta run.W * (run.W.CW + (1 + 2 * run.eps)) *
              (1 + 2 * run.eps) * run.eps) *
          (run.sig (q - 1) / run.sig (j - 1)) := by
    refine (Finset.sum_le_sum hold).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have c1 := mul_le_mul_of_nonneg_left hssq
      (div_nonneg
        (by positivity : (0 : ℝ) ≤ 2 *
             ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
                 (run.W.Cvth + TimeRegularity.cSharpTheta run.W)))
        hσj.le)
    have c2 := mul_le_mul_of_nonneg_left hσsum
      (by positivity : (0 : ℝ) ≤ 2 * (TimeRegularity.cSharpTheta run.W * run.s q) *
           (run.W.CW + (1 + 2 * run.eps)) *
        (run.sig (q - 1) / run.sig (j - 1)))
    have c3 : 2 * (TimeRegularity.cSharpTheta run.W * run.s q) * (run.W.CW + (1 + 2 * run.eps)) *
        (run.sig (q - 1) / run.sig (j - 1)) *
        ((1 + 2 * run.eps) * (run.eps * run.sig (q - 1))) =
        2 * (run.s q * run.sig (q - 1)) *
          (TimeRegularity.cSharpTheta run.W * (run.W.CW + (1 + 2 * run.eps)) *
            (1 + 2 * run.eps) * run.eps) *
          (run.sig (q - 1) / run.sig (j - 1)) := by ring
    have c4 : 2 * (run.s q * run.sig (q - 1)) *
        (TimeRegularity.cSharpTheta run.W * (run.W.CW + (1 + 2 * run.eps)) *
          (1 + 2 * run.eps) * run.eps) *
          (run.sig (q - 1) / run.sig (j - 1)) ≤
        2 * ((1 + 2 * run.eps) * run.Gam q) *
        (TimeRegularity.cSharpTheta run.W * (run.W.CW + (1 + 2 * run.eps)) *
          (1 + 2 * run.eps) * run.eps) *
          (run.sig (q - 1) / run.sig (j - 1)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsG zero_le_two) (by positivity)) hκ
    have c5 :
        2 * ((1 + 2 * run.eps) * (1 + 2 * run.eps) *
            (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) /
        run.sig (j - 1) *
        ((1 + 2 * run.eps) * (run.eps * run.Gam q * (run.eps * run.sig (q - 1)))) =
        2 * ((1 + 2 * run.eps) * run.Gam q) *
          ((1 + 2 * run.eps) * (1 + 2 * run.eps) * run.eps * run.eps *
            (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) *
          (run.sig (q - 1) / run.sig (j - 1)) := by ring
    nlinarith [c1, c2, c3, c4, c5]
  have hpoly := poly_le_rho run.phiEnv he H.eps_le_half hCW hCv
  have key : run.ampVrho l q j ≤
      MasterPhi.rho run.phiEnv * run.Gam q * (run.sig (q - 1) / run.sig (j - 1)) := by
    have hexp : run.ampVrho l q j = (1 / 2) *
        ((run.T21 l q * run.ampE4 (q - 1) j + run.TOm l (q - 1) * (2 * run.ampE1 q j)) +
          ∑ p ∈ Finset.Icc 1 (q - 2),
            (run.T22 l p q * run.ampE4 p j + run.TOm l p * (2 * run.ampE7theta p q j))) := by
      simp only [MasterRun.ampVrho, fin_two_sum]
    rw [hexp]
    have hsum := add_le_add htop holdsum
    have hGk : 0 ≤ run.Gam q * (run.sig (q - 1) / run.sig (j - 1)) := mul_nonneg hG hκ
    calc (1 / 2 : ℝ) * _ ≤ (1 / 2 : ℝ) * (2 * ((1 + 2 * run.eps) * run.Gam q) *
            (run.W.Cvth + run.W.CW + 2 * (1 + 2 * run.eps)) * (run.sig (q - 1) / run.sig (j - 1)) +
          2 * ((1 + 2 * run.eps) * run.Gam q) *
            ((1 + 2 * run.eps) * (1 + 2 * run.eps) * run.eps * run.eps *
              (run.W.Cvth + TimeRegularity.cSharpTheta run.W) +
              TimeRegularity.cSharpTheta run.W * (run.W.CW + (1 + 2 * run.eps)) *
                (1 + 2 * run.eps) * run.eps) *
            (run.sig (q - 1) / run.sig (j - 1))) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = ((1 + 2 * run.eps) * (run.W.Cvth + run.W.CW + 2 * (1 + 2 * run.eps) +
            (1 + 2 * run.eps) * (1 + 2 * run.eps) * run.eps * run.eps *
              (run.W.Cvth + TimeRegularity.cSharpTheta run.W) +
            TimeRegularity.cSharpTheta run.W * (run.W.CW + (1 + 2 * run.eps)) *
              (1 + 2 * run.eps) * run.eps)) *
            (run.Gam q * (run.sig (q - 1) / run.sig (j - 1))) := by ring
      _ ≤ MasterPhi.rho run.phiEnv * (run.Gam q * (run.sig (q - 1) / run.sig (j - 1))) :=
          mul_le_mul_of_nonneg_right hpoly hGk
      _ = _ := by ring
  rw [ampE2_eq run hqj.le]
  calc run.ampVrho l q j / run.X j
      ≤ MasterPhi.rho run.phiEnv * run.Gam q * (run.sig (q - 1) / run.sig (j - 1)) / run.X j :=
        div_le_div_of_nonneg_right key hX.le
    _ = MasterPhi.rho run.phiEnv *
        (run.Gam q / run.X j * (run.sig (q - 1) / run.sig (j - 1))) := by ring

end AffineCore

end
