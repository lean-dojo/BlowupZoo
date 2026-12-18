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
# Proposition 4.11, row E5: the steer tilt of later stages

For `l ≥ 2` the steer tilt `φ_l = arcsin(Zl |ζ_l|⁻¹)` is laddered to order `n + 1` on `[t₁, t_b]`
with size `C_φ ϖ_l` (`TiltSteerStatement.proof`). The product rule combines the prescription
(`V5_Sl_1`) with `|ζ_l|⁻¹` (row E2), and the chain rule through `arcsin` closes with ratio
`V5_Sl_ratio ≤ ρ`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TiltSteerStatement

open Ladders TimeRegularity MasterPhi MasterRun LadderAux

/-- The ratio `(G + 1)(1 + G³) + 2 G³` of the closing step, with `G` the gauge. -/
def V5_Sl_ratio (env : Env) : ℝ :=
  (MasterPhi.gauge env + 1) * (1 + MasterPhi.gauge env ^ 3) + 2 * MasterPhi.gauge env ^ 3

/-- The ratio is at most `ρ = G^8`. -/
private theorem V5_Sl_ratio_le_rho (env : Env) : V5_Sl_ratio env ≤ MasterPhi.rho env := by
  have hg := two_le_gauge env
  have hg3 : (2 : ℝ) ^ 3 ≤ MasterPhi.gauge env ^ 3 := pow_le_pow_left₀ (by norm_num) hg 3
  norm_num at hg3
  have h16 : (2 : ℝ) ^ 4 ≤ MasterPhi.gauge env ^ 4 := pow_le_pow_left₀ (by norm_num) hg 4
  have h4 : 0 ≤ MasterPhi.gauge env ^ 4 := by positivity
  have a1 : MasterPhi.gauge env + 1 ≤ 2 * MasterPhi.gauge env := by linarith
  have a2 : 1 + MasterPhi.gauge env ^ 3 ≤ 2 * MasterPhi.gauge env ^ 3 := by linarith
  unfold V5_Sl_ratio MasterPhi.rho
  calc (MasterPhi.gauge env + 1) * (1 + MasterPhi.gauge env ^ 3) + 2 * MasterPhi.gauge env ^ 3
      ≤ (2 * MasterPhi.gauge env) * (2 * MasterPhi.gauge env ^ 3) + 2 * MasterPhi.gauge env ^ 3 :=
        add_le_add (mul_le_mul a1 a2 (by positivity) (by positivity)) le_rfl
    _ ≤ (2 : ℝ) ^ 4 * MasterPhi.gauge env ^ 4 := by nlinarith
    _ ≤ MasterPhi.gauge env ^ 4 * MasterPhi.gauge env ^ 4 := mul_le_mul_of_nonneg_right h16 h4
    _ = MasterPhi.gauge env ^ 8 := by ring

/-- `|x| ≤` the letter gauge when the gauge minus `1 + x²` is nonnegative. -/
private theorem V5_Sl_le_gauge_of (run : MasterRun) {x : ℝ}
    (h : 0 ≤ letterGauge run.W run.A run.P - (1 + x ^ 2)) :
    |x| ≤ MasterPhi.gauge run.phiEnv := by
  have := MasterPhi.le_one_add_sq |x|
  rw [sq_abs] at this
  change |x| ≤ letterGauge run.W run.A run.P
  linarith

/-- The letters of the steer are at most the letter gauge. -/
private theorem V5_Sl_letters_le (run : MasterRun) :
    |run.P.H2| ≤ MasterPhi.gauge run.phiEnv ∧ |run.P.cLam| ≤ MasterPhi.gauge run.phiEnv ∧
      |run.W.zetaLo⁻¹| ≤ MasterPhi.gauge run.phiEnv ∧ |run.W.zetaHi| ≤ MasterPhi.gauge run.phiEnv ∧
        |run.W.Cvth| ≤ MasterPhi.gauge run.phiEnv := by
  refine ⟨V5_Sl_le_gauge_of run ?_, V5_Sl_le_gauge_of run ?_, V5_Sl_le_gauge_of run ?_,
      V5_Sl_le_gauge_of run ?_,
    V5_Sl_le_gauge_of run ?_⟩ <;>
  · unfold letterGauge TimeRegularity.letterGauge; ring_nf; positivity

/-- The constants of the chain rule through `arcsin` are below `E (E Cz)`. -/
private theorem V5_Sl_chain_le (env : Env) (Cz : CSeq) (n : ℕ) {Karc : ℕ → ℝ}
    (hKarc : ∀ r, r ≤ n + 1 → Karc r ≤ Kout env r) :
    LeUpTo ((CSeq.convN ![env.nu, Cz]).compWith Karc) (E env (E env Cz)) (n + 1) := by
  have hprod : LeUpTo (CSeq.convN ![env.nu, Cz]) (E env Cz) (n + 1) := by
    refine convN2_ingredients_le_E env fun s ↦ ?_
    fin_cases s
    · simpa using (le_base_right env.nu Cz (n + 1)).trans (base_le_B env _ (n + 1))
    · simpa using le_B env Cz (n + 1)
  intro i hi
  exact ((hprod.compWith Karc) i hi).trans <|
    (CSeq.compWith_mono _ fun r hr ↦ hKarc r (hr.trans hi)).trans <|
      (((le_base_left env.nu _ (n + 1)).compWith (Kout env) i hi).trans <|
        (compWith_base_le_B env _ (n + 1) i hi).trans (B_le_E env _ (n + 1) i hi))

/-- The `arcsin` weights are below `Kout` when `0 ≤ T` and `2T ≤ 1`. -/
private theorem V5_Sl_Karc_le_Kout (env : Env) {T : ℝ} (hT0 : 0 ≤ T) (h2T : 2 * T ≤ 1) (r : ℕ) :
    derivSup Real.arcsin (Icc (-(1 / 2)) (1 / 2)) r * (2 * T) ^ (r - 1) ≤ Kout env r := by
  have h0 : 0 ≤ derivSup Real.arcsin (Icc (-(1 / 2)) (1 / 2)) r :=
    derivSup_nonneg_of_mem isCompact_Icc isOpen_Ioo (Icc_subset_Ioo_neg_one_one (by norm_num))
      contDiffOn_arcsin r (x := 0) ⟨by norm_num, by norm_num⟩
  have hg : 1 ≤ 2 * MasterPhi.gauge env := by linarith [two_le_gauge env]
  exact (mul_le_of_le_one_right h0 (pow_le_one₀ (by linarith) h2T)).trans <|
    ((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_mul_of_one_le_left (h0.trans ((le_max_left _ _).trans (le_max_right _ _)))
        (one_le_pow₀ hg))

/-- The closing inequality: `r` times the composed constants is at most the step constant `Φ_E5`. -/
private theorem V5_Sl_closing (env : Env) (C : CSeq) (n : ℕ) {Karc : ℕ → ℝ}
    (hKarc : ∀ r, r ≤ n + 1 → Karc r ≤ Kout env r) {r : ℝ} (hr : r ≤ MasterPhi.rho env) :
    r * ((CSeq.convN ![env.nu, stepSeq C n (PhiE2zeta env n C)]).compWith Karc) (n + 1) ≤
      PhiE5 env n C := by
  have h := V5_Sl_chain_le env (stepSeq C n (PhiE2zeta env n C)) n hKarc (n + 1) le_rfl
  unfold PhiE5 spliced
  rw [seq_coe]
  have hE0 : 0 ≤ E env C n := (E env C).nonneg n
  calc r * ((CSeq.convN ![env.nu, stepSeq C n (PhiE2zeta env n C)]).compWith Karc) (n + 1)
      ≤ MasterPhi.rho env * E env (E env (stepSeq C n (PhiE2zeta env n C))) (n + 1) :=
        mul_le_mul hr h (CSeq.nonneg _ _) (rho_nonneg env)
    _ ≤ MasterPhi.rho env * (E env C n + E env (E env (stepSeq C n (PhiE2zeta env n C))) (n + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (rho_nonneg env)

/-- Expansion of the two-term product sum. -/
theorem V5_Sl_sum2_erase (T : Fin 2 → ℝ) (a : Fin 2 → ℕ → ℝ) (j : ℕ) :
    (∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s, T s') * a s j) = T 1 * a 0 j + T 0 * a 1 j := by
  have h0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [Fin.sum_univ_two, h0, h1]

/-- The diagonal entry `j = l` of the splice inequality of the steer tilt. -/
private theorem V5_Sl_diag (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 2 ≤ l)
    (hTz0 : 0 ≤ hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l)) :
    hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) *
          ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
            run.P.sStar run.varpi l) +
        hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
          run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
          (run.Gam l / run.X l) ≤
      V5_Sl_ratio run.phiEnv * steerWeight run.P.cLam run.P.sStar run.varpi l := by
  have hsw0 : 0 ≤ steerWeight run.P.cLam run.P.sStar run.varpi l := run.steerWeight_nonneg H l
  obtain ⟨hH2, hcL, hzL, hzH, hCv⟩ := V5_Sl_letters_le run
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := two_le_gauge run.phiEnv
  have heps0 := H.eps_nonneg
  have heps1 := H.eps_le_one
  have hGX : run.Gam l / run.X l ≤ run.eps := by
    rw [div_le_iff₀ (H.X_pos l)]; exact H.Gam_le_eps_X l hl
  have hGX0 : 0 ≤ run.Gam l / run.X l := div_nonneg (H.Gam_nonneg l) (H.X_pos l).le
  have hs : run.s l ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi l :=
    H.s_le_eps_steer l hl
  have hs0 : 0 ≤ run.s l := H.s_nonneg l
  have hcH : run.P.cLam * run.W.zetaHi * run.P.H2 ≤ MasterPhi.gauge run.phiEnv ^ 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, pow_succ, sq]
    exact mul_le_mul (mul_le_mul hcL hzH (abs_nonneg _) (by linarith)) hH2 (abs_nonneg _)
        (by positivity)
  have hTz : hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) ≤
      MasterPhi.gauge run.phiEnv + 1 := by
    refine max_le ((le_abs_self _).trans hzL |>.trans (by linarith)) ?_
    rw [Ladder.ampSum_ofFn]
    have := H.ampE2_sum_small l l hl le_rfl
    unfold MasterRun.ampE2
    linarith
  have hA :
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l).ampSum
      = (1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam run.P.sStar
        run.varpi l := by
    rw [Ladder.ampSum_ofFn]; unfold ampAt
    rw [Finset.sum_ite_eq' (Finset.range (l + 1)) l,
        ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_self l))]
  have hzc : |run.W.zetaHi * (run.W.Cvth + run.eps)| ≤ MasterPhi.gauge run.phiEnv ^ 3 := by
    rw [abs_mul]
    have hce : |run.W.Cvth + run.eps| ≤ MasterPhi.gauge run.phiEnv + 1 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg heps0]; linarith)
    have hgg : MasterPhi.gauge run.phiEnv * (MasterPhi.gauge run.phiEnv + 1) ≤
        MasterPhi.gauge run.phiEnv ^ 3 :=
      calc MasterPhi.gauge run.phiEnv * (MasterPhi.gauge run.phiEnv + 1)
          ≤ MasterPhi.gauge run.phiEnv * (2 * MasterPhi.gauge run.phiEnv) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = 2 * MasterPhi.gauge run.phiEnv ^ 2 := by ring
        _ ≤ MasterPhi.gauge run.phiEnv * MasterPhi.gauge run.phiEnv ^ 2 :=
            mul_le_mul_of_nonneg_right hg2 (by positivity)
        _ = MasterPhi.gauge run.phiEnv ^ 3 := by ring
    exact (mul_le_mul hzH hce (abs_nonneg _) (by linarith)).trans hgg
  have hs1 : run.s l ≤ steerWeight run.P.cLam run.P.sStar run.varpi l :=
    hs.trans (mul_le_of_le_one_left hsw0 heps1)
  have t1 : run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l ≤
      MasterPhi.gauge run.phiEnv ^ 3 * steerWeight run.P.cLam run.P.sStar run.varpi l :=
    ((le_abs_self _).trans (by rw [abs_mul, abs_of_nonneg hs0])).trans
      (mul_le_mul hzc hs1 hs0 (by positivity))
  have t2 : run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam
      run.P.sStar run.varpi l ≤
      MasterPhi.gauge run.phiEnv ^ 3 * steerWeight run.P.cLam run.P.sStar run.varpi l :=
    mul_le_mul_of_nonneg_right hcH hsw0
  have t3 : (1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
      run.P.sStar run.varpi l ≤
      (1 + MasterPhi.gauge run.phiEnv ^ 3) * steerWeight run.P.cLam run.P.sStar run.varpi l :=
    mul_le_mul_of_nonneg_right (by linarith) hsw0
  have hTZ : hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l) ≤
      (2 * MasterPhi.gauge run.phiEnv ^ 3) * steerWeight run.P.cLam run.P.sStar
        run.varpi l := by
    have hg31 : 1 ≤ MasterPhi.gauge run.phiEnv ^ 3 := one_le_pow₀ (by linarith)
    refine max_le ?_ ?_
    · linarith
    · rw [hA]; nlinarith
  unfold V5_Sl_ratio
  have u1 : hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) *
      ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
        run.P.sStar run.varpi l) ≤
      (MasterPhi.gauge run.phiEnv + 1) *
        ((1 + MasterPhi.gauge run.phiEnv ^ 3) * steerWeight run.P.cLam
          run.P.sStar run.varpi l) :=
    (mul_le_mul_of_nonneg_left t3 hTz0).trans (mul_le_mul_of_nonneg_right hTz (by positivity))
  have u2 : hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
        (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
          steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
        (run.Gam l / run.X l) ≤
      (2 * MasterPhi.gauge run.phiEnv ^ 3) * steerWeight run.P.cLam run.P.sStar
        run.varpi l * 1 :=
    mul_le_mul hTZ (hGX.trans heps1) hGX0 (by positivity)
  nlinarith [u1, u2]

/-- `V5SlStmt` at fixed `n`, `l`. -/
private theorem V5_Sl_main (run : MasterRun) (H : run.Facts) (C : CSeq) (n l : ℕ) :
    run.V5SlStmt H C n l := by
  intro hI hl hZc hzI hsmall
  have hZ : LadderMem run.nu (n + 1) (run.t1 l) (run.tB l) (run.Zl l)
      (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi * run.P.H2 *
        steerWeight run.P.cLam run.P.sStar run.varpi l)
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l) :=
    hZc
  have hsw0 : 0 ≤ steerWeight run.P.cLam run.P.sStar run.varpi l := run.steerWeight_nonneg H l
  have hlt : run.t1 l < run.tB l := H.t1_lt_tB l (by omega)
  have hsub : ∀ t ∈ Icc (run.t1 l) (run.tB l), t ∈ Icc (run.tIn l) (run.tB l) := fun t ht ↦
    ⟨((H.tIn_lt_tA l (by omega)).trans (H.tA_lt_t1 l (by omega))).le.trans ht.1, ht.2⟩
  have hz : LadderMem (stepSeq C n (PhiE2zeta run.phiEnv n C)) (n + 1) (run.t1 l) (run.tB l)
      (fun t ↦ (run.zetaAbs l t)⁻¹) run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) :=
    (hzI.ladderMem (run.tIn_lt_tB H (by omega)) (fun j _ ↦ run.ampE2_nonneg H l j)
      (fun j _ ↦ H.X_pos j)).restrict
      ((H.tIn_lt_tA l (by omega)).trans (H.tA_lt_t1 l (by omega))).le le_rfl hlt
  have h5n : LadderMem C n (run.t1 l) (run.tB l) (run.phi l) (run.W.Cphi * run.varpi l)
      (Ladder.ofFn run.X (ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l)) l) :=
    ((hI .E5 l (by omega)).2.2.2.1 hl).ladderMem hlt (fun j _ ↦ ite_nonneg hsw0)
      (fun j _ ↦ H.X_pos j)
  have hTZ0 : 0 ≤ hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l +
      run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l) :=
    hZ.hatS_nonneg
  have hTz0 : 0 ≤ hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) := hz.hatS_nonneg
  have hSZ0 : 0 ≤ run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l :=
    hZ.size_nonneg
  have hzLo0 : 0 ≤ run.W.zetaLo⁻¹ := hz.size_nonneg
  have hprod0 := LadderMem.prod_ofFn
    (Cs := ![run.nu, stepSeq C n (PhiE2zeta run.phiEnv n C)])
    (fs := ![run.Zl l, fun t ↦ (run.zetaAbs l t)⁻¹])
    (Ss := ![run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l,
      run.W.zetaLo⁻¹])
    (Ts := ![hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
      run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
        (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
          steerWeight run.P.cLam run.P.sStar run.varpi l)) l),
      hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l)])
    (as := ![ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
      run.P.sStar run.varpi l), run.ampE2 l])
    (n := n + 1) (a := run.t1 l) (b := run.tB l) (X := run.X) (l := l)
    (by intro s; fin_cases s
        · simpa using hZ
        · simpa using hz) (fun j _ ↦ H.X_pos j)
    (by intro s; fin_cases s <;> simp)
  have hf : (fun j ↦ ∑ s : Fin 2, (∏ s' ∈ Finset.univ.erase s,
      ![hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
        run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l),
        hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l)] s') *
      ![ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
        run.P.sStar run.varpi l), run.ampE2 l] s j) =
      fun j ↦ hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) *
          ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
            run.P.sStar run.varpi l) j +
        hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
          run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
          run.ampE2 l j := by
    funext j; rw [V5_Sl_sum2_erase]; simp
  rw [hf, Fin.prod_univ_two] at hprod0
  have hprod := hprod0.congr (g := fun t ↦ run.Zl l t * (run.zetaAbs l t)⁻¹)
    (fun t _ ↦ by simp [Fin.prod_univ_two])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hprod
  have hfr : ∀ t ∈ Icc (run.t1 l) (run.tB l), |run.Zl l t * (run.zetaAbs l t)⁻¹| ≤ 1 / 2 := by
    intro t ht
    rw [abs_mul]
    calc |run.Zl l t| * |(run.zetaAbs l t)⁻¹|
        ≤ (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi * run.P.H2 *
          steerWeight run.P.cLam run.P.sStar run.varpi l) *
            run.W.zetaLo⁻¹ :=
          mul_le_mul (hZ.size_abs ht) (hz.size_abs ht) (abs_nonneg _) hSZ0
      _ ≤ hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
          run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
            (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
              steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
          hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) :=
          mul_le_mul (le_hatS_left _ _) (le_hatS_left _ _) hzLo0 hTZ0
      _ ≤ 1 / 2 := (le_mul_of_one_le_left (mul_nonneg hTZ0 hTz0) one_le_two).trans
          ((mul_assoc _ _ _).symm.le.trans hsmall)
  have hTP : (Ladder.ofFn run.X (fun j ↦ hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) *
          ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
            run.P.sStar run.varpi l) j +
        hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
          run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
          run.ampE2 l j) l).ampSum ≤
      2 * hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
        run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
        hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) := by
    have ha := le_hatS_right (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l +
        run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
      (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
        steerWeight run.P.cLam run.P.sStar run.varpi l)) l)
    have hb := le_hatS_right run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l)
    rw [Ladder.ampSum_ofFn, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Ladder.ampSum_ofFn, ← Ladder.ampSum_ofFn]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha hTz0) (mul_le_mul_of_nonneg_left hb hTZ0)).trans
      (le_of_eq (by ring))
  have hTP0 : 0 ≤ 2 * hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l +
      run.P.cLam * run.W.zetaHi * run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
        hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l) := by positivity
  have h2TP :
      2 * (2 * hatS (run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l + run.P.cLam * run.W.zetaHi *
        run.P.H2 * steerWeight run.P.cLam run.P.sStar run.varpi l)
          (Ladder.ofFn run.X (ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) *
            steerWeight run.P.cLam run.P.sStar run.varpi l)) l) *
        hatS run.W.zetaLo⁻¹ (Ladder.ofFn run.X (run.ampE2 l) l)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hsmall zero_le_two).trans (by norm_num)
  have hphi : ∀ t ∈ Icc (run.t1 l) (run.tB l),
      run.phi l t = Real.arcsin (run.Zl l t * (run.zetaAbs l t)⁻¹) := fun t ht ↦ by
    rw [H.zetaAbs_eq_exp l l hl le_rfl t (hsub t ht), ← Real.exp_neg]; exact H.phi_S l hl t ht
  have harc := hprod.arcsin (rad := 1 / 2) (by norm_num) hfr hTP (SF := run.W.Cphi * run.varpi l)
    fun t ht ↦ by rw [← hphi t ht]; exact h5n.size_abs ht
  have hhigh := harc.congr (g := run.phi l) hphi
  refine IsLaddered.of_ladderMem (h5n.splice hhigh (rho := V5_Sl_ratio run.phiEnv) ?_ (fun k _ hkn ↦
      (stepSeq_apply_of_le C _ hkn).ge) ?_)
  · rw [← Ladder.L_ofFn_const_mul]
    refine Ladder.L_ofFn_mono (fun j _ ↦ (H.X_pos j).le) (fun j hj ↦ ?_) (n + 1)
    by_cases hjl : j = l
    · subst hjl
      have hq : clockQuot run.sig (j - 1) j = 1 := by
        unfold clockQuot; exact div_self (H.sig_pos _).ne'
      have hE2 : run.ampE2 j j = run.Gam j / run.X j := by
        unfold MasterRun.ampE2; rw [ite_eq_left le_rfl, hq, mul_one]
      simp only [ampAt, hE2]
      exact V5_Sl_diag run H hl hTz0
    · have hjl' : j < l := lt_of_le_of_ne hj hjl
      have h1 :
          ampAt l ((1 + run.P.cLam * run.W.zetaHi * run.P.H2) * steerWeight run.P.cLam
            run.P.sStar run.varpi l) j = 0 := by
        unfold ampAt; rw [ite_eq_right hjl]
      have h2 : run.ampE2 l j = 0 := by
        unfold MasterRun.ampE2; rw [ite_eq_right (by omega)]
      have h3 : ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j = 0 := by
        unfold ampAt; rw [ite_eq_right hjl]
      rw [h1, h2, h3]; simp
  · rw [stepSeq_apply_succ]
    exact (V5_Sl_closing run.phiEnv C n (fun r _ ↦ V5_Sl_Karc_le_Kout run.phiEnv hTP0 h2TP r)
      (V5_Sl_ratio_le_rho run.phiEnv)).trans (le_max_right _ _)

end TiltSteerStatement

/-- The leaf `V5_Sl` of Proposition 4.11 for every readout run. -/
theorem TiltSteerStatement.proof : TiltSteerStatement := fun run H C n l ↦
  AffineCore.TiltSteerStatement.V5_Sl_main run H C n l

end AffineCore

end
