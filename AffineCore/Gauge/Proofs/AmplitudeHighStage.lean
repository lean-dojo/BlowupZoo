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
# Proposition 4.11, row E3: the weights off the diagonal

For every profile `e` of the effective gradient and `q < j ≤ l`, the weight `ampVP l q e j` divided
by `X_j` is at most `ρ = G^8` times the E3 weight `ampE3 q j` (`AmplitudeHighStageStatement.proof`).
-/

public section

noncomputable section

namespace AffineCore

namespace AmplitudeHighStageStatement

open MasterRun TimeRegularity

/-- The abstract inequality behind the comparison: with the sizes bounded by powers of `G`, the
scale separation `a ≤ e b`, `g ≤ e x` and `e G^8 ≤ 1`, the three-term numerator over `x` is at most
`G^8 (1 + 2e) P (a/b)(b/c)`. -/
private theorem v47_core {G e N P zh a b c x g tz tom tg ej etwo : ℝ} (hG : 2 ≤ G) (he0 : 0 ≤ e)
    (heG : e * G ^ 8 ≤ 1) (hN : 0 ≤ N) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hg : 0 ≤ g) (hNle : N ≤ zh * (1 + e) * P / ((1 - e) * b ^ 2)) (hzh : zh ≤ G)
    (htz0 : 0 ≤ tz) (htz : tz ≤ G) (htom0 : 0 ≤ tom) (htom : tom ≤ G * b)
    (htg : tg ≤ G ^ 3 * (a * g)) (hej0 : 0 ≤ ej) (hej : ej ≤ G * (a / c)) (h20 : 0 ≤ etwo)
    (h2 : etwo ≤ g / x * (a / c)) (hab : a ≤ e * b) (hgx : g ≤ e * x) :
    N * (tz * tom * (a * g * ej) + tg * tom * etwo + tg * tz * (b * (b / c))) / x ≤
      G ^ 8 * ((1 + 2 * e) * P * (a / b) * (b / c)) := by
  have hG1 : 1 ≤ G := by linarith
  have hG3 : 8 ≤ G ^ 3 := by
    have h : (2 : ℝ) ^ 3 ≤ G ^ 3 := by gcongr
    norm_num at h
    exact h
  have hG8 : 2 ≤ G ^ 8 := hG.trans (le_self_pow₀ hG1 (by omega))
  have hG45e : G ^ 4 * e ≤ G ^ 5 * e :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG1 (by omega)) he0
  have hGe : 8 * (G ^ 5 * e) ≤ 1 :=
    calc 8 * (G ^ 5 * e) ≤ G ^ 3 * (G ^ 5 * e) := by gcongr
      _ = e * G ^ 8 := by ring
      _ ≤ 1 := heG
  have he2 : 2 * e ≤ 1 :=
    calc 2 * e ≤ G ^ 8 * e := by gcongr
      _ = e * G ^ 8 := by ring
      _ ≤ 1 := heG
  have he1 : e ≤ 1 := by linarith
  set Z : ℝ := (1 + e) * P with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hden : 0 < (1 - e) * b ^ 2 := by cas
  have hNZ : N * ((1 - e) * b ^ 2) ≤ zh * Z := by
    have := (le_div_iff₀ hden).1 hNle
    simpa [hZ, mul_assoc] using this
  have hNb : N * b ^ 2 ≤ 2 * G * Z := by
    have h0 : 0 ≤ N * b ^ 2 * (1 - 2 * e) := mul_nonneg (mul_nonneg hN (sq_nonneg b)) (by linarith)
    have h2 : zh * Z ≤ G * Z := mul_le_mul_of_nonneg_right hzh hZ0
    linarith
  have hgx1 : g / x ≤ e := (div_le_iff₀ hx).2 hgx
  have hgxx : g ≤ x := hgx.trans (mul_le_of_le_one_left hx.le he1)
  set U : ℝ := Z * a * x / c with hU
  have hA1 : N * (tz * tom * (a * g * ej)) ≤ 2 * G ^ 4 * e * U :=
    calc N * (tz * tom * (a * g * ej)) ≤ N * (G * (G * b) * (e * b * g * (G * (a / c)))) := by
          gcongr
      _ = N * b ^ 2 * (G ^ 3 * e * g * a / c) := by ring
      _ ≤ 2 * G * Z * (G ^ 3 * e * g * a / c) := by gcongr
      _ ≤ 2 * G * Z * (G ^ 3 * e * x * a / c) := by gcongr
      _ = 2 * G ^ 4 * e * U := by rw [hU]; ring
  have hA2 : N * (tg * tom * etwo) ≤ 2 * G ^ 5 * e * U :=
    calc N * (tg * tom * etwo) ≤ N * (G ^ 3 * (a * g) * (G * b) * (g / x * (a / c))) := by gcongr
      _ ≤ N * (G ^ 3 * (e * b * g) * (G * b) * (g / x * (a / c))) := by gcongr
      _ = N * b ^ 2 * (G ^ 4 * e * g * (g / x) * a / c) := by ring
      _ ≤ 2 * G * Z * (G ^ 4 * e * g * (g / x) * a / c) := by gcongr
      _ ≤ 2 * G * Z * (G ^ 4 * e * x * e * a / c) := by gcongr
      _ ≤ 2 * G * Z * (G ^ 4 * e * x * 1 * a / c) := by gcongr
      _ = 2 * G ^ 5 * e * U := by rw [hU]; ring
  have hA3 : N * (tg * tz * (b * (b / c))) ≤ 2 * G ^ 5 * e * U :=
    calc N * (tg * tz * (b * (b / c))) ≤ N * (G ^ 3 * (a * g) * G * (b * (b / c))) := by gcongr
      _ = N * b ^ 2 * (G ^ 4 * a * g / c) := by ring
      _ ≤ 2 * G * Z * (G ^ 4 * a * g / c) := by gcongr
      _ ≤ 2 * G * Z * (G ^ 4 * a * (e * x) / c) := by gcongr
      _ = 2 * G ^ 5 * e * U := by rw [hU]; ring
  rw [div_le_iff₀ hx]
  have hT : (1 + 2 * e) * P * (a / b) * (b / c) * x = (1 + 2 * e) * P * a * x / c := by grind
  have hU2 : U ≤ (1 + 2 * e) * P * (a / b) * (b / c) * x := by
    rw [hT, hU, hZ]
    gcongr
    linarith
  have hcoef : 2 * G ^ 4 * e + 2 * G ^ 5 * e + 2 * G ^ 5 * e ≤ G ^ 8 := by linarith
  calc N * (tz * tom * (a * g * ej) + tg * tom * etwo + tg * tz * (b * (b / c)))
      = N * (tz * tom * (a * g * ej)) + N * (tg * tom * etwo) + N * (tg * tz * (b * (b / c))) := by
        linarith
    _ ≤ 2 * G ^ 4 * e * U + 2 * G ^ 5 * e * U + 2 * G ^ 5 * e * U := by gcongr
    _ = (2 * G ^ 4 * e + 2 * G ^ 5 * e + 2 * G ^ 5 * e) * U := by ring
    _ ≤ G ^ 8 * U := by gcongr
    _ ≤ G ^ 8 * ((1 + 2 * e) * P * (a / b) * (b / c) * x) := by gcongr
    _ = G ^ 8 * ((1 + 2 * e) * P * (a / b) * (b / c)) * x := by ring

/-- The letters `C_W`, `ζ_hi`, `ζ_lo⁻¹`, `2 C_ϑ` and `C_ϑ` are at most the gauge. -/
private theorem v47_letters_le (env : MasterPhi.Env) :
    env.W.CW ≤ MasterPhi.gauge env ∧
      env.W.zetaHi ≤ MasterPhi.gauge env ∧ env.W.zetaLo⁻¹ ≤ MasterPhi.gauge env ∧
        2 * env.W.Cvth ≤ MasterPhi.gauge env ∧ env.W.Cvth ≤ MasterPhi.gauge env := by
  have h := MasterPhi.le_one_add_sq
  have h2 := h env.W.CW; have h3 := h env.W.zetaHi
  have h4 := h env.W.zetaLo⁻¹; have h8 := h env.W.Cvth
  have g2 : 0 ≤ MasterPhi.gauge env - 2 - env.W.CW ^ 2 := by
    unfold MasterPhi.gauge letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  have g3 : 0 ≤ MasterPhi.gauge env - 2 - env.W.zetaHi ^ 2 := by
    unfold MasterPhi.gauge letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  have g4 : 0 ≤ MasterPhi.gauge env - 2 - (env.W.zetaLo⁻¹) ^ 2 := by
    unfold MasterPhi.gauge letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  have g8 : 0 ≤ MasterPhi.gauge env - 2 - env.W.Cvth ^ 2 := by
    unfold MasterPhi.gauge letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  have g9 : 2 * env.W.Cvth ≤ 2 + env.W.Cvth ^ 2 := by nlinarith [sq_nonneg (env.W.Cvth - 1)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `T_Ω l q ≤ G σ_q`. -/
private theorem v47_TOm_le {run : MasterRun} (H : run.Facts) (l q : ℕ) {G : ℝ} (hCW : run.W.CW ≤ G)
    (h1e : 1 + 2 * run.eps ≤ G) : run.TOm l q ≤ G * run.sig q := by
  have hb := (H.sig_pos q).le
  unfold TOm
  refine hatS_le (mul_le_mul_of_nonneg_right hCW hb) ?_
  rw [Ladder.ampSum_ofFn]
  have hpt : ∀ j, run.ampE4 q j =
      run.sig q * (if q + 1 ≤ j then clockQuot run.sig q j else 0) := by
    intro j; unfold ampE4; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ ↦ hpt j, ← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right ((H.kap_sum_le q l).trans h1e) hb

/-- `TzInv l q ≤ G`. -/
private theorem v47_TzInv_le {run : MasterRun} (H : run.Facts) {l q : ℕ} (hq : 1 ≤ q) (hql : q ≤ l)
    {G : ℝ} (hz : run.W.zetaLo⁻¹ ≤ G) (h1e : 1 + 2 * run.eps ≤ G) : run.TzInv l q ≤ G := by
  have he0 := H.eps_nonneg
  unfold TzInv
  refine hatS_le hz ?_
  rw [Ladder.ampSum_ofFn]
  rcases Nat.lt_or_ge q 2 with hlt | h2
  · have hq0 : q = 1 := by omega
    subst hq0
    have hk := H.kap_sum_le 0 l
    rw [zero_add] at hk
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (hk.trans h1e)
    unfold ampE2
    by_cases hj : 1 ≤ j
    · rw [ite_eq_left hj, ite_eq_left hj]
      have hGX : run.Gam 1 ≤ run.X j := (H.Gam_le_X 1 le_rfl).trans (H.X_mono 1 j hj)
      exact mul_le_of_le_one_left (run.clockQuot_nonneg H _ _)
        (div_le_one_of_le₀ hGX (H.X_pos j).le)
    · rw [ite_eq_right hj, ite_eq_right hj]
  · have h := H.ampE2_sum_small l q h2 hql
    have hs0 : 0 ≤ ∑ j ∈ Finset.range (l + 1), run.ampE2 q j :=
      Finset.sum_nonneg fun j _ ↦ run.ampE2_nonneg H q j
    unfold ampE2 at hs0 ⊢
    linarith

/-- The size of the effective gradient ladder is at most `G³` times the unit `σ_{q-1} Γ_q`. -/
private theorem v47_TG_le {run : MasterRun} (H : run.Facts) {q l : ℕ} {e : ℕ → ℝ}
    (he : run.IsGProfile q l e) (hq : 1 ≤ q) {G : ℝ}
    (h1e : 1 + 2 * run.eps ≤ G) (hcG : cSharpG run.W run.eps ≤ G) :
    run.TG l q e ≤ G ^ 3 * (run.sig (q - 1) * run.Gam q) := by
  have hU0 : 0 ≤ run.sig (q - 1) * run.Gam q := mul_nonneg (H.sig_pos _).le (H.Gam_nonneg _)
  have he0 := H.eps_nonneg
  have he1 : 0 ≤ 1 + 2 * run.eps := by linarith
  -- `G³ - G² - G + 1 = (G - 1)² (G + 1) ≥ 0` for `G ≥ 1`.
  have hG3 : (G - 1) + G * G ≤ G ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (G - 1)) (by linarith : (0 : ℝ) ≤ G + 1)]
  have hsz : 1 + run.eps ≤ G ^ 3 := by nlinarith [mul_self_nonneg G]
  have hcc : cSharpG run.W run.eps * (1 + 2 * run.eps) ≤ G * G :=
    mul_le_mul hcG h1e he1 (by linarith)
  have hO : epsGOld run.eps = run.eps := rfl
  have hP : epsGPrev run.eps = run.eps := rfl
  have hsum : ∑ j ∈ Finset.range (l + 1), e j ≤ G ^ 3 := by
    rcases le_or_gt q l with hql | hlq
    · have h := he.sum_le H hq hql
      linarith
    -- For `l < q` only the weights below `q` enter, and they total at most `2 ε`.
    obtain ⟨hpos, -, hePrev, heOld, he1'⟩ := he
    have hsub : ∑ j ∈ Finset.range (l + 1), e j ≤ ∑ j ∈ Finset.range q, e j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun j _ _ ↦ hpos j
    have hlow : ∑ j ∈ Finset.range q, e j ≤ run.eps + run.eps := by
      rcases Nat.lt_or_ge q 2 with hq1 | hq2
      · rw [Finset.sum_eq_zero fun j _ ↦ he1' (by omega) j]
        linarith
      · have hr : Finset.range q = Finset.range (q - 1 + 1) := by rw [Nat.sub_add_cancel hq]
        rw [hr, Finset.sum_range_succ]
        linarith [hePrev hq2]
    linarith [mul_self_nonneg G]
  unfold TG unitU
  refine hatS_le (mul_le_mul_of_nonneg_right hsz hU0) ?_
  rw [Ladder.ampSum_ofFn, ← Finset.mul_sum, mul_comm (G ^ 3)]
  exact mul_le_mul_of_nonneg_left hsum hU0

end AmplitudeHighStageStatement

open MasterRun TimeRegularity in
/-- The leaf `V4_7` of Proposition 4.11 for every readout run. -/
theorem AmplitudeHighStageStatement.proof : AmplitudeHighStageStatement := by
  intro run H l q _ hq hql e he j hqj hjl
  obtain ⟨hCW, hzh, hzl, h2Cv, -⟩ :=
    AffineCore.AmplitudeHighStageStatement.v47_letters_le run.phiEnv
  have hG : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  have h1e : 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv := by linarith [H.eps_le_half]
  have hcG : cSharpG run.W run.eps ≤ MasterPhi.gauge run.phiEnv := by
    refine le_trans ?_ h2Cv
    change (1 + run.eps) * run.W.Cvth ≤ 2 * run.W.Cvth
    exact mul_le_mul_of_nonneg_right (by linarith [H.eps_le_one])
      (zero_le_one.trans H.hW.Cvth_gt.le)
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hqj' : q ≤ j := hqj.le
  have hsn : ∀ i, 0 ≤ run.sig i := fun i ↦ (H.sig_pos i).le
  have hE4 : run.ampE4 q j = run.sig q * (run.sig q / run.sig (j - 1)) := by
    unfold ampE4 clockQuot; rw [ite_eq_left (by omega)]
  have hE3 : run.ampE3 q j = (1 + 2 * run.eps) * run.Pamp q (run.tB q) *
      (run.sig (q - 1) / run.sig q) * (run.sig q / run.sig (j - 1)) := by
    unfold ampE3 clockQuotPlus clockQuot; rw [ite_eq_left hqj', ite_eq_right (by omega)]
  have hab : run.sig (q - 1) ≤ run.eps * run.sig q := by
    have h := H.sig_le_eps_sig_succ (q - 1); rwa [hq1] at h
  have hgx : run.Gam q ≤ run.eps * run.X j := by
    rcases Nat.lt_or_ge q 2 with hlt | h2
    · have hq0 : q = 1 := by omega
      subst hq0
      calc run.Gam 1 ≤ run.eps * run.Gam (1 + 1) := H.Gam_le_eps_Gam_succ 1 le_rfl
        _ ≤ run.eps * run.X j := mul_le_mul_of_nonneg_left
            ((H.Gam_le_X (1 + 1) (by omega)).trans (H.X_mono (1 + 1) j (by omega))) H.eps_nonneg
    · exact (H.Gam_le_eps_X q h2).trans (mul_le_mul_of_nonneg_left (H.X_mono q j hqj') H.eps_nonneg)
  have hej : e j ≤ MasterPhi.gauge run.phiEnv * (run.sig (q - 1) / run.sig (j - 1)) :=
    (he.2.1 j hqj' hjl).trans (mul_le_mul_of_nonneg_right hcG (div_nonneg (hsn _) (hsn _)))
  have h2 : (if 2 ≤ q then run.ampE2 q j else 0) ≤
      run.Gam q / run.X j * (run.sig (q - 1) / run.sig (j - 1)) := by
    split_ifs with h
    · unfold ampE2 clockQuot; rw [ite_eq_left hqj']
    · exact mul_nonneg (div_nonneg (H.Gam_nonneg _) (H.X_pos _).le) (div_nonneg (hsn _) (hsn _))
  have h20 : 0 ≤ (if 2 ≤ q then run.ampE2 q j else 0) :=
    MasterRun.ite_nonneg (run.ampE2_nonneg H q j)
  have htz0 : 0 ≤ run.TzInv l q := hatS_nonneg_of (inv_nonneg.2 H.hW.zetaLo_pos.le) _
  change run.ampVP l q e j / run.X j ≤ MasterPhi.gauge run.phiEnv ^ 8 * run.ampE3 q j
  unfold ampVP unitU
  rw [hE4, hE3]
  exact AffineCore.AmplitudeHighStageStatement.v47_core hG H.eps_nonneg H.eps_gauge
      (H.Ninv_nonneg q)
    (H.P_end_nonneg q hq)
    (hsn _) (H.sig_pos _) (H.sig_pos _) (H.X_pos _) (H.Gam_nonneg _) (H.Ninv_le q hq) hzh htz0
    (AffineCore.AmplitudeHighStageStatement.v47_TzInv_le H hq (by omega) hzl h1e)
      (run.TOm_nonneg H l q)
    (AffineCore.AmplitudeHighStageStatement.v47_TOm_le H l q hCW h1e)
    (AffineCore.AmplitudeHighStageStatement.v47_TG_le H he hq h1e hcG)
      (he.1 j) hej h20 h2
    hab hgx

end AffineCore

end
