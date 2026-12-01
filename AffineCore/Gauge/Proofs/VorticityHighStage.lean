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
# Proposition 4.11, row E4: the weights off the diagonal

For `p + 1 < j ≤ l`, the weights `ampVOmGB l p j` and `ampVOmS l p j` of the vorticity equation on
the two phases, divided by `X_j`, are at most `ρ = G^8` times the E4 weight `ampE4 p j`
(`VorticityHighStageStatement.proof`). Multiplying by `σ_{j-1}` turns every weight into a bound by
`σ_p² X_j` (`v37_GB`, `v37_S`), using the scale separation `σ_{p-1} ≤ ε σ_p` and the letter gauge
`G` (`v37G`).
-/

public section

noncomputable section
open Set

namespace AffineCore

namespace VorticityHighStageStatement

open Ladders TimeRegularity MasterRun

/-- The letter gauge `G` of the run. -/
def v37G (run : MasterRun) : ℝ := letterGauge run.W run.A run.P

/-- `G ≥ 2`. -/
private theorem v37_two_le_G (run : MasterRun) : 2 ≤ v37G run := MasterPhi.two_le_gauge run.phiEnv

/-- The ratio `ρ` is `G^8`. -/
private theorem v37_rho_eq (run : MasterRun) : MasterPhi.rho run.phiEnv = v37G run ^ 8 := rfl

/-- `ε G^8 ≤ 1`. -/
private theorem v37_eps_G (run : MasterRun) (H : run.Facts) :
    run.eps * v37G run ^ 8 ≤ 1 := H.eps_gauge

/-- `x ≤ G` when `x² ≤ G - 2`. -/
private theorem v37_le_G_of_sq (run : MasterRun) {x : ℝ} (hx : x ^ 2 ≤ v37G run - 2) :
    x ≤ v37G run := by
  nlinarith

/-- `cSharpA ≤ G`. -/
private theorem v37_cA_le (run : MasterRun) : TimeRegularity.cSharpA run.W ≤ v37G run := by
  have h1 : run.W.zetaHi ^ 2 ≤ v37G run - 2 := by
    rw [← sub_nonneg]; unfold v37G letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  unfold TimeRegularity.cSharpA; nlinarith

/-- `cSharpTheta ≤ G`. -/
private theorem v37_cTh_le (run : MasterRun) : TimeRegularity.cSharpTheta run.W ≤ v37G run :=
  v37_le_G_of_sq run
    (by unfold TimeRegularity.cSharpTheta; rw [← sub_nonneg]; unfold v37G letterGauge
         TimeRegularity.letterGauge; ring_nf; positivity)

/-- `C_φ ≤ G`. -/
private theorem v37_Cphi_le (run : MasterRun) : run.W.Cphi ≤ v37G run :=
  v37_le_G_of_sq run
    (by rw [← sub_nonneg]; unfold v37G letterGauge TimeRegularity.letterGauge; ring_nf; positivity)

/-- `C_ϑ + cSharpTheta ≤ G`. -/
private theorem v37_Cvth_add_cTh_le (run : MasterRun) :
    run.W.Cvth + TimeRegularity.cSharpTheta run.W ≤ v37G run := by
  have h1 : run.W.Cvth ^ 2 ≤ v37G run - 2 := by
    rw [← sub_nonneg]; unfold v37G letterGauge TimeRegularity.letterGauge; ring_nf; positivity
  unfold TimeRegularity.cSharpTheta; nlinarith

/-- `4 ε ≤ 1`. -/
private theorem v37_eps_small (run : MasterRun) (H : run.Facts) : 4 * run.eps ≤ 1 := by
  have hG := v37_two_le_G run
  have h8 : (2 : ℝ) ^ 8 ≤ v37G run ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have hε := H.eps_nonneg
  have h := v37_eps_G run H
  nlinarith

/-- `1 + 2ε ≤ G`. -/
private theorem v37_one_add_eps_le (run : MasterRun) (H : run.Facts) :
    1 + 2 * run.eps ≤ v37G run := by
  have := v37_two_le_G run
  have := v37_eps_small run H
  have := H.eps_nonneg
  linarith

/-- `1 + 4ε ≤ G`. -/
private theorem v37_one_add_four_eps_le (run : MasterRun) (H : run.Facts) :
    1 + 4 * run.eps ≤ v37G run := by
  have := v37_two_le_G run
  have := v37_eps_small run H
  linarith

/-- Scale separation: `σ_{p-1} ≤ ε σ_p` for `p ≥ 1`. -/
private theorem v37_sig_pred_le (run : MasterRun) (H : run.Facts) {p : ℕ} (hp : 1 ≤ p) :
    run.sig (p - 1) ≤ run.eps * run.sig p := by
  have h := H.sig_le_eps_sig_succ (p - 1)
  rwa [Nat.sub_add_cancel hp] at h

/-- `s_m σ_{m-1} ≤ (1 + 2ε) X_m` for `m ≥ 2`. -/
private theorem v37_s_sig_le_X (run : MasterRun) (H : run.Facts) {m : ℕ} (hm : 2 ≤ m) :
    run.s m * run.sig (m - 1) ≤ (1 + 2 * run.eps) * run.X m :=
  (H.s_sig_le_Gam m hm).trans (mul_le_mul_of_nonneg_left (H.Gam_le_X m (by omega))
    (by linarith [H.eps_nonneg]))

/-- `s_{p+1} σ_{p-1} ≤ ε (1 + 2ε) X_{p+1}`. -/
private theorem v37_s_succ_sig_pred_le (run : MasterRun) (H : run.Facts) {p : ℕ} (hp : 1 ≤ p) :
    run.s (p + 1) * run.sig (p - 1) ≤ run.eps * ((1 + 2 * run.eps) * run.X (p + 1)) := by
  have h1 := v37_s_sig_le_X run H (m := p + 1) (by omega)
  rw [Nat.add_sub_cancel] at h1
  calc run.s (p + 1) * run.sig (p - 1) ≤ run.s (p + 1) * (run.eps * run.sig p) :=
        mul_le_mul_of_nonneg_left (v37_sig_pred_le run H hp) (H.s_nonneg _)
    _ = run.eps * (run.s (p + 1) * run.sig p) := by ring
    _ ≤ run.eps * ((1 + 2 * run.eps) * run.X (p + 1)) := mul_le_mul_of_nonneg_left h1 H.eps_nonneg

/-- `ϖ_l σ_{p-1} ≤ ε (1 + 2ε) X_{p+1}` for the steering weight of stage `l > p`. -/
private theorem v37_steer_sig_pred_le (run : MasterRun) (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    steerWeight run.P.cLam run.P.sStar run.varpi l * run.sig (p - 1) ≤
      run.eps * ((1 + 2 * run.eps) * run.X (p + 1)) := by
  have hl : 2 ≤ l := by omega
  have h1 := H.sig_steer_le_X l p hl hp hpl
  calc steerWeight run.P.cLam run.P.sStar run.varpi l * run.sig (p - 1)
      ≤ steerWeight run.P.cLam run.P.sStar run.varpi l * (run.eps * run.sig p) :=
        mul_le_mul_of_nonneg_left (v37_sig_pred_le run H hp) (run.steerWeight_nonneg H l)
    _ = run.eps * (run.sig p * steerWeight run.P.cLam run.P.sStar run.varpi l) := by ring
    _ ≤ run.eps * ((1 + 2 * run.eps) * run.X (p + 1)) := mul_le_mul_of_nonneg_left h1 H.eps_nonneg

/-- The E7A weights satisfy `ampE7A p j ≤ 2 cSharpA σ_p² σ_{p-1}/σ_{j-1}` for `j ≥ p`. -/
private theorem v37_E_le (run : MasterRun) (H : run.Facts) {p : ℕ} (j : ℕ) :
    run.ampE7A p j ≤ 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
      (if p ≤ j then clockQuot run.sig (p - 1) j else 0) := by
  unfold MasterRun.ampE7A
  by_cases hpj : p ≤ j
  · rw [ite_eq_left hpj, ite_eq_left hpj]
    have hk : 0 ≤ clockQuot run.sig (p - 1) j := run.clockQuot_nonneg H _ _
    have h1 : (if 2 ≤ p then run.Gam p / run.X j * clockQuot run.sig (p - 1) j else 0) ≤
        clockQuot run.sig (p - 1) j := by
      split_ifs
      · exact mul_le_of_le_one_left hk (div_le_one_of_le₀
          ((H.Gam_le_X p (by omega)).trans (H.X_mono p j hpj)) (H.X_pos j).le)
      · exact hk
    have h2 : run.sig (p - 1) / run.sig p * clockQuotPlus run.sig p j ≤
        clockQuot run.sig (p - 1) j := by
      unfold clockQuotPlus clockQuot
      by_cases hjp : j = p
      · rw [ite_eq_left hjp, hjp, mul_one, div_self (H.sig_pos _).ne']
        -- For `p = 0`, `p - 1 = 0` and the quotient is `1`.
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · rw [show (0 : ℕ) - 1 = 0 from rfl, div_self (H.sig_pos 0).ne']
        · exact div_le_one_of_le₀ (H.sig_pred_le hp) (H.sig_pos p).le
      · rw [ite_eq_right hjp]
        have hσ := (H.sig_pos p).ne'
        have hσ' := (H.sig_pos (j - 1)).ne'
        exact le_of_eq (by field_simp)
    have hc : 0 ≤ TimeRegularity.cSharpA run.W * run.sig p ^ 2 :=
      mul_nonneg (run.cSharpA_nonneg H) (sq_nonneg _)
    calc TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
          ((if 2 ≤ p then run.Gam p / run.X j * clockQuot run.sig (p - 1) j else 0) +
            run.sig (p - 1) / run.sig p * clockQuotPlus run.sig p j)
        ≤ TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
          (clockQuot run.sig (p - 1) j + clockQuot run.sig (p - 1) j) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc
      _ = 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 * clockQuot run.sig (p - 1) j := by ring
  · rw [ite_eq_right hpj, ite_eq_right hpj, mul_zero]

/-- `σ_{j-1} ampE7A p j ≤ 2 cSharpA σ_p² σ_{p-1}`. -/
private theorem v37_sig_E_le (run : MasterRun) (H : run.Facts) {p j : ℕ} (hpj : p ≤ j) :
    run.sig (j - 1) * run.ampE7A p j ≤ 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
      run.sig (p - 1) := by
  have h := v37_E_le run H (p := p) j
  rw [ite_eq_left hpj] at h
  have hσ' := (H.sig_pos (j - 1)).ne'
  calc run.sig (j - 1) * run.ampE7A p j
      ≤ run.sig (j - 1) * (2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
        clockQuot run.sig (p - 1) j) :=
        mul_le_mul_of_nonneg_left h (H.sig_pos _).le
    _ = 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 * run.sig (p - 1) := by
      unfold clockQuot; field_simp

/-- The size `TA l p ≤ (1 + 2ε)(1 + 2 cSharpA) σ_p²`. -/
private theorem v37_TA_le (run : MasterRun) (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p) :
    run.TA l p ≤ (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) * run.sig p ^ 2 := by
  have hε := H.eps_nonneg
  have hcA := run.cSharpA_nonneg H
  unfold MasterRun.TA
  refine hatS_le ?_ ?_
  · have : 0 ≤ (1 + 2 * run.eps) * (2 * TimeRegularity.cSharpA run.W) * run.sig p ^
      2 := by positivity
    nlinarith
  · have hsum : (Ladder.ofFn run.X (run.ampE7A p) l).ampSum = ∑ j ∈ Finset.range (l + 1),
        run.ampE7A p j := by
      norm_num
    have hk := H.kap_sum_le (p - 1) l
    rw [Nat.sub_add_cancel hp] at hk
    rw [hsum]
    calc ∑ j ∈ Finset.range (l + 1), run.ampE7A p j
        ≤ ∑ j ∈ Finset.range (l + 1), 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
            (if p ≤ j then clockQuot run.sig (p - 1) j else 0) :=
          Finset.sum_le_sum fun j _ ↦ v37_E_le run H j
      _ = 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
            ∑ j ∈ Finset.range (l + 1), (if p ≤ j then clockQuot run.sig (p - 1) j else 0) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 * (1 + 2 * run.eps) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) * run.sig p ^ 2 := by nlinarith

/-- `σ_{j-1} ŝ_{k,j} ≤ (1 + 2ε) Γ_j` for `3 ≤ j ≤ k + 1`. -/
private theorem v37_sig_sHat_le (run : MasterRun) (H : run.Facts) {k j : ℕ} (hj : 3 ≤ j)
    (hjk : j ≤ k + 1) :
    run.sig (j - 1) * sHat run.s run.sig k j ≤ (1 + 2 * run.eps) * run.Gam j := by
  have hε := H.eps_nonneg
  unfold sHat clockQuot
  have hσ' := (H.sig_pos (j - 1)).ne'
  have e : run.sig (j - 1) * (run.s (min j k) * (run.sig (min j k - 1) / run.sig (j - 1))) =
      run.s (min j k) * run.sig (min j k - 1) := by field_simp
  rw [e]
  by_cases hjk' : j ≤ k
  · rw [Nat.min_eq_left hjk']
    exact H.s_sig_le_Gam j (by omega)
  · have hmin : min j k = j - 1 := by omega
    rw [hmin]
    have h := H.frak_s_le j (by omega)
    have e2 : j - 1 - 1 = j - 2 := by omega
    rw [e2]
    calc run.s (j - 1) * run.sig (j - 2) ≤ run.eps * run.Gam j := h
      _ ≤ (1 + 2 * run.eps) * run.Gam j :=
        mul_le_mul_of_nonneg_right (by linarith) (H.Gam_nonneg j)

/-- `σ_{j-1} ampPhiGB l p j ≤ (1 + 2ε)(1 + cSharpTheta) ε X_j`. -/
private theorem v37_sig_AGB_le (run : MasterRun) (H : run.Facts) {l p j : ℕ} (hp : 1 ≤ p)
    (hj : p + 1 < j) (hjl : j ≤ l) :
    run.sig (j - 1) * run.ampPhiGB l p j ≤
      (1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * (run.eps * run.X j) := by
  have hε := H.eps_nonneg
  have hcT := run.cSharpTheta_nonneg H
  have hG : run.Gam j ≤ run.eps * run.X j := H.Gam_le_eps_X j (by omega)
  have hGn := H.Gam_nonneg j
  unfold MasterRun.ampPhiGB MasterRun.ampAt MasterRun.ampE7theta
  rw [ite_eq_left (by omega : 3 ≤ l), ite_eq_left (by omega : p + 1 < l),
      ite_eq_left (by omega : max (p + 1) 2 ≤ j)]
  have h1 : run.sig (j - 1) * (if j = l then run.s l else 0) ≤ (1 + 2 * run.eps) * run.Gam j := by
    split_ifs with hje
    · rw [hje, mul_comm]; exact H.s_sig_le_Gam l (by omega)
    · rw [mul_zero]; positivity
  have h2 : run.sig (j - 1) * sHat run.s run.sig (l - 1) j ≤ (1 + 2 * run.eps) * run.Gam j :=
    v37_sig_sHat_le run H (by omega) (by omega)
  calc run.sig (j - 1) * ((if j = l then run.s l else 0) + TimeRegularity.cSharpTheta run.W *
      sHat run.s run.sig (l - 1) j)
      = run.sig (j - 1) * (if j = l then run.s l else 0) +
          TimeRegularity.cSharpTheta run.W *
              (run.sig (j - 1) * sHat run.s run.sig (l - 1) j) := by ring
    _ ≤ (1 + 2 * run.eps) * run.Gam j + TimeRegularity.cSharpTheta run.W *
        ((1 + 2 * run.eps) * run.Gam j) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hcT)
    _ = (1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * run.Gam j := by ring
    _ ≤ (1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * (run.eps * run.X j) :=
        mul_le_mul_of_nonneg_left hG (by positivity)

/-- `σ_{j-1} ampPhiS l p j ≤ (1 + 2ε)(1 + cSharpTheta) X_j`. -/
private theorem v37_sig_AS_le (run : MasterRun) (H : run.Facts) {l p j : ℕ} (hp : 1 ≤ p)
    (hj : p + 1 < j) (hjl : j ≤ l) :
    run.sig (j - 1) * run.ampPhiS l p j ≤
      (1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * run.X j := by
  have hε := H.eps_nonneg
  have hcT := run.cSharpTheta_nonneg H
  have hX := (H.X_pos j).le
  unfold MasterRun.ampPhiS MasterRun.ampAt MasterRun.ampE7theta
  rw [ite_eq_left (by omega : max (p + 1) 2 ≤ j)]
  have h1 : run.sig (j - 1) *
      (if j = l then steerWeight run.P.cLam run.P.sStar run.varpi l else 0) ≤
      (1 + 2 * run.eps) * run.X j := by
    split_ifs with hje
    · have h := H.sig_steer_le_X l (l - 1) (by omega) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at h
      rw [hje]; exact h
    · rw [mul_zero]; positivity
  have h2 : run.sig (j - 1) * sHat run.s run.sig l j ≤ (1 + 2 * run.eps) * run.X j :=
    (v37_sig_sHat_le run H (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (H.Gam_le_X j (by omega)) (by positivity))
  calc run.sig (j - 1) * ((if j = l then steerWeight run.P.cLam run.P.sStar run.varpi l else 0) +
        TimeRegularity.cSharpTheta run.W * sHat run.s run.sig l j)
      = run.sig (j - 1) * (if j = l then steerWeight run.P.cLam run.P.sStar run.varpi l else 0) +
          TimeRegularity.cSharpTheta run.W * (run.sig (j - 1) * sHat run.s run.sig l j) := by ring
    _ ≤ (1 + 2 * run.eps) * run.X j + TimeRegularity.cSharpTheta run.W *
        ((1 + 2 * run.eps) * run.X j) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 hcT)
    _ = (1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * run.X j := by ring

/-- `s_l ≤ ε s_{p+1}` for `p + 1 < l`. -/
private theorem v37_s_top_le (run : MasterRun) (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 < l) :
    run.s l ≤ run.eps * run.s (p + 1) := by
  have h := H.s_tail_le (p + 1) l (by omega)
  refine le_trans ?_ h
  exact Finset.single_le_sum (f := run.s) (fun j _ ↦ H.s_nonneg j)
      (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)

/-- The size `TphiGB l p ≤ (ε + (1 + 4ε)(C_ϑ + cSharpTheta)) s_{p+1}`. -/
private theorem v37_TGB_le (run : MasterRun) (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 < l) :
    run.TphiGB l p ≤
        (run.eps + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) *
      run.s (p + 1) := by
  have hε := H.eps_nonneg
  have hε1 := H.eps_le_one
  have hcT := run.cSharpTheta_nonneg H
  have hCv : 0 ≤ run.W.Cvth := zero_le_one.trans H.hW.Cvth_gt.le
  have hs := H.s_nonneg (p + 1)
  have hsl := v37_s_top_le run H hp hpl
  have hsum := run.sum_ampE7theta_le H (l := l) hp (by omega : p < l - 1)
  unfold MasterRun.TphiGB
  refine hatS_le ?_ ?_
  · unfold MasterRun.sizePhiGB
    rw [ite_eq_left (by omega : 3 ≤ l), ite_eq_left hpl]
    have h1 : run.eps * run.s l ≤ run.eps * run.s (p + 1) :=
      mul_le_mul_of_nonneg_left (hsl.trans (mul_le_of_le_one_left hs hε1)) hε
    have h2 : 0 ≤ (1 + 4 * run.eps) * TimeRegularity.cSharpTheta run.W * run.s (p + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hcT) hs
    have h3 : 0 ≤ run.eps * run.W.Cvth * run.s (p + 1) := mul_nonneg (mul_nonneg hε hCv) hs
    linarith
  · have e : (Ladder.ofFn run.X (run.ampPhiGB l p) l).ampSum =
        ∑ j ∈ Finset.range (l + 1), (ampAt l (run.s l) j + run.ampE7theta p (l - 1) j) := by
      simp [Ladder.ampSum, Ladder.L_ofFn, MasterRun.ampPhiGB,
          ite_eq_left (by omega : 3 ≤ l), ite_eq_left hpl]
    have e2 : ∑ j ∈ Finset.range (l + 1), ampAt l (run.s l) j = run.s l := by
      simp [MasterRun.ampAt, Finset.sum_ite_eq', Finset.mem_range]
    rw [e, Finset.sum_add_distrib, e2]
    have h2 : 0 ≤ (1 + 4 * run.eps) * run.W.Cvth * run.s (p + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hCv) hs
    linarith

/-- The size `TphiS l p ≤ G ϖ_l + (1 + 4ε)(C_ϑ + cSharpTheta) s_{p+1}`. -/
private theorem v37_TS_le (run : MasterRun) (H : run.Facts) {l p : ℕ} (hp : 1 ≤ p)
    (hpl : p + 1 ≤ l) :
    run.TphiS l p ≤ v37G run * steerWeight run.P.cLam run.P.sStar run.varpi l +
      (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) * run.s (p + 1) := by
  have hε := H.eps_nonneg
  have hcT := run.cSharpTheta_nonneg H
  have hCv : 0 ≤ run.W.Cvth := zero_le_one.trans H.hW.Cvth_gt.le
  have hs := H.s_nonneg (p + 1)
  have hsw0 := run.steerWeight_nonneg H l
  have hsw : steerWeight run.P.cLam run.P.sStar run.varpi l = run.varpi l := rfl
  have hG2 := v37_two_le_G run
  have hCphi := v37_Cphi_le run
  have hsum := run.sum_ampE7theta_le H (l := l) hp (by omega : p < l)
  unfold MasterRun.TphiS
  refine hatS_le ?_ ?_
  · unfold MasterRun.sizePhiS
    rw [← hsw]
    have h1 : run.W.Cphi * steerWeight run.P.cLam run.P.sStar run.varpi l ≤
        v37G run * steerWeight run.P.cLam run.P.sStar run.varpi l :=
      mul_le_mul_of_nonneg_right hCphi hsw0
    have h2 : 0 ≤ (1 + 4 * run.eps) * TimeRegularity.cSharpTheta run.W * run.s (p + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hcT) hs
    have h3 : 0 ≤ run.eps * run.W.Cvth * run.s (p + 1) := mul_nonneg (mul_nonneg hε hCv) hs
    linarith
  · have e : (Ladder.ofFn run.X (run.ampPhiS l p) l).ampSum =
        ∑ j ∈ Finset.range (l + 1),
          (ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j + run.ampE7theta p l j) := by
      simp [Ladder.ampSum, Ladder.L_ofFn, MasterRun.ampPhiS]
    have e2 : ∑ j ∈ Finset.range (l + 1),
        ampAt l (steerWeight run.P.cLam run.P.sStar run.varpi l) j =
        steerWeight run.P.cLam run.P.sStar run.varpi l := by
      simp [MasterRun.ampAt, Finset.sum_ite_eq', Finset.mem_range]
    rw [e, Finset.sum_add_distrib, e2]
    have h1 : steerWeight run.P.cLam run.P.sStar run.varpi l ≤
        v37G run * steerWeight run.P.cLam run.P.sStar run.varpi l :=
      le_mul_of_one_le_left hsw0 (by linarith)
    have h2 : 0 ≤ (1 + 4 * run.eps) * run.W.Cvth * run.s (p + 1) :=
      mul_nonneg (mul_nonneg (by linarith) hCv) hs
    linarith

/-- `TA l p ≥ 0`. -/
private theorem v37_TA_nonneg (run : MasterRun) (H : run.Facts) (l p : ℕ) : 0 ≤ run.TA l p :=
  le_trans (mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (sq_nonneg _)) (le_hatS_left _ _)

/-- Power inequalities for `G ≥ 2`: `G + G² ≤ G³`, `1 + G ≤ G²` and `G^6 + G^7 ≤ G^8`. -/
private theorem v37_poly (run : MasterRun) :
    v37G run + v37G run ^ 2 ≤ v37G run ^ 3 ∧ 1 + v37G run ≤ v37G run ^ 2 ∧
      v37G run ^ 6 + v37G run ^ 7 ≤ v37G run ^ 8 := by
  have hG := v37_two_le_G run
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have h1 : 1 + v37G run ≤ v37G run ^ 2 := by nlinarith
  have h6 : 0 ≤ v37G run ^ 6 := by positivity
  calc v37G run ^ 6 + v37G run ^ 7 = v37G run ^ 6 * (1 + v37G run) := by ring
    _ ≤ v37G run ^ 6 * v37G run ^ 2 := mul_le_mul_of_nonneg_left h1 h6
    _ = v37G run ^ 8 := by ring

/-- `2 (1 + 2ε) cSharpA K ≤ G^6` for `0 ≤ K ≤ G³`. -/
private theorem v37_coeff1_le (run : MasterRun) (H : run.Facts) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : K ≤ v37G run ^ 3) :
    2 * (1 + 2 * run.eps) * TimeRegularity.cSharpA run.W * K ≤ v37G run ^ 6 := by
  have hG := v37_two_le_G run
  have hε := H.eps_nonneg
  have h1 := v37_one_add_eps_le run H
  have hcA := v37_cA_le run
  have hcA0 := run.cSharpA_nonneg H
  calc 2 * (1 + 2 * run.eps) * TimeRegularity.cSharpA run.W * K ≤
        v37G run * v37G run * v37G run * v37G run ^ 3 :=
        mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (mul_le_mul_of_nonneg hG h1 zero_le_two
          (zero_le_two.trans hG)) hcA (by positivity) (hcA0.trans hcA)) hK (by positivity)
          (hK0.trans hK)
    _ = v37G run ^ 6 := by ring

/-- `(1 + 2ε)(1 + 2 cSharpA)(1 + 2ε)(1 + cSharpTheta) ≤ G^7`. -/
private theorem v37_coeff2_le (run : MasterRun) (H : run.Facts) :
    (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) *
      ((1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W)) ≤ v37G run ^ 7 := by
  have hε := H.eps_nonneg
  have h1 := v37_one_add_eps_le run H
  have hcA := v37_cA_le run
  have hcA0 := run.cSharpA_nonneg H
  have hcT := v37_cTh_le run
  have hcT0 := run.cSharpTheta_nonneg H
  obtain ⟨hp1, hp2, -⟩ := v37_poly run
  have hA : 1 + 2 * TimeRegularity.cSharpA run.W ≤ v37G run ^ 3 := by nlinarith
  have hT : 1 + TimeRegularity.cSharpTheta run.W ≤ v37G run ^ 2 := by nlinarith
  have hG0 : 0 ≤ v37G run := zero_le_two.trans (v37_two_le_G run)
  calc (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) * ((1 + 2 * run.eps) *
      (1 + TimeRegularity.cSharpTheta run.W))
      ≤ v37G run * v37G run ^ 3 * (v37G run * v37G run ^ 2) :=
        mul_le_mul_of_nonneg (mul_le_mul_of_nonneg h1 hA (by linarith) (pow_nonneg hG0 3))
          (mul_le_mul_of_nonneg h1 hT (by linarith) (pow_nonneg hG0 2)) (by positivity)
          (mul_nonneg hG0 (pow_nonneg hG0 2))
    _ = v37G run ^ 7 := by ring

/-- From `s a ≤ r sp² X`, `a / X ≤ r (sp (sp / s))`, the shape of the E4 weight. -/
private theorem v37_final {a X s sp r : ℝ} (hs : 0 < s) (hX : 0 < X) (h : s * a ≤ r * sp ^ 2 * X) :
    a / X ≤ r * (sp * (sp / s)) := by
  rw [div_le_iff₀ hX]
  have e : r * (sp * (sp / s)) * X = r * sp ^ 2 * X / s := by ring
  rw [e, le_div_iff₀ hs]
  linarith [mul_comm s a]

/-- `σ_{j-1} ampVOmGB l p j ≤ G^8 σ_p² X_j` for `p + 1 < j ≤ l`. -/
private theorem v37_GB (run : MasterRun) (H : run.Facts) {l p j : ℕ} (hp : 1 ≤ p) (hj : p + 1 < j)
    (hjl : j ≤ l) :
    run.sig (j - 1) * run.ampVOmGB l p j ≤ v37G run ^ 8 * run.sig p ^ 2 * run.X j := by
  have hε := H.eps_nonneg
  have hε1 := H.eps_le_one
  have hG := v37_two_le_G run
  have hX := (H.X_pos j).le
  have hcA0 := run.cSharpA_nonneg H
  have hcT0 := run.cSharpTheta_nonneg H
  have hCv0 : 0 ≤ run.W.Cvth := zero_le_one.trans H.hW.Cvth_gt.le
  obtain ⟨hp1, _, hp3⟩ := v37_poly run
  have hXj : 0 ≤ run.eps * run.sig p ^ 2 * run.X j := by positivity
  have hTG := v37_TGB_le run H hp (by omega : p + 1 < l)
  have hTG0 : 0 ≤ run.TphiGB l p :=
    le_trans (Ladder.WF_ofFn (fun j _ ↦
      add_nonneg (MasterRun.ite_nonneg (MasterRun.ite_nonneg (H.s_nonneg l)))
      (MasterRun.ite_nonneg (run.ampE7theta_nonneg H p (l - 1) j))) (fun j _ ↦
        H.X_pos j)).ampSum_nonneg
      (le_hatS_right _ _)
  have hTA := v37_TA_le run H (l := l) hp
  have hTA0 := v37_TA_nonneg run H l p
  have hE := v37_sig_E_le run H (by omega : p ≤ j)
  have hE0 : 0 ≤ run.sig (j - 1) * run.ampE7A p j :=
    mul_nonneg (H.sig_pos _).le (run.ampE7A_nonneg H p j)
  have hA := v37_sig_AGB_le run H (l := l) hp hj hjl
  have hA0 : 0 ≤ run.sig (j - 1) * run.ampPhiGB l p j :=
    mul_nonneg (H.sig_pos _).le
      (add_nonneg (MasterRun.ite_nonneg (MasterRun.ite_nonneg (H.s_nonneg l)))
      (MasterRun.ite_nonneg (run.ampE7theta_nonneg H p (l - 1) j)))
  have hsσ : run.s (p + 1) * run.sig (p - 1) ≤ run.eps * ((1 + 2 * run.eps) * run.X j) :=
    (v37_s_succ_sig_pred_le run H hp).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (H.X_mono (p + 1) j (by omega)) (by linarith)) hε)
  have hKG0 : 0 ≤ run.eps + (1 + 4 * run.eps) *
      (run.W.Cvth + TimeRegularity.cSharpTheta run.W) := by
    positivity
  have hKG : run.eps + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) ≤
      v37G run ^ 3 := by
    have h1 := v37_one_add_four_eps_le run H
    have h2 := v37_Cvth_add_cTh_le run
    have h3 : (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) ≤ v37G
        run * v37G run :=
      mul_le_mul_of_nonneg h1 h2 (by linarith) (le_trans (by positivity) h2)
    nlinarith
  have hc1 := v37_coeff1_le run H hKG0 hKG
  have hc2 := v37_coeff2_le run H
  calc run.sig (j - 1) * run.ampVOmGB l p j
      = run.TphiGB l p * (run.sig (j - 1) * run.ampE7A p j) +
          run.TA l p * (run.sig (j - 1) * run.ampPhiGB l p j) := by
        unfold MasterRun.ampVOmGB; ring
    _ ≤ (run.eps + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) * run.s
          (p + 1) * (2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 * run.sig (p - 1)) +
          (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) * run.sig p ^ 2 *
            ((1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * (run.eps * run.X j)) :=
        add_le_add (mul_le_mul_of_nonneg hTG hE hTG0 (hE0.trans hE))
          (mul_le_mul_of_nonneg hTA hA hTA0 (hA0.trans hA))
    _ = 2 * TimeRegularity.cSharpA run.W *
        (run.eps + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) *
            run.sig p ^ 2 * (run.s (p + 1) * run.sig (p - 1)) +
          (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) *
            ((1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W)) *
            (run.eps * run.sig p ^ 2 * run.X j) := by ring
    _ ≤ 2 * TimeRegularity.cSharpA run.W *
        (run.eps + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) *
            run.sig p ^ 2 * (run.eps * ((1 + 2 * run.eps) * run.X j)) +
          v37G run ^ 7 * (run.eps * run.sig p ^ 2 * run.X j) :=
        add_le_add (mul_le_mul_of_nonneg_left hsσ (by positivity))
          (mul_le_mul_of_nonneg_right hc2 hXj)
    _ = 2 * (1 + 2 * run.eps) * TimeRegularity.cSharpA run.W *
        (run.eps + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) *
            (run.eps * run.sig p ^ 2 * run.X j) +
          v37G run ^ 7 * (run.eps * run.sig p ^ 2 * run.X j) := by ring
    _ ≤ v37G run ^ 6 * (run.eps * run.sig p ^ 2 * run.X j) +
        v37G run ^ 7 * (run.eps * run.sig p ^ 2 * run.X j) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hXj) le_rfl
    _ = (v37G run ^ 6 + v37G run ^ 7) * (run.eps * (run.sig p ^ 2 * run.X j)) := by ring
    _ ≤ v37G run ^ 8 * (1 * (run.sig p ^ 2 * run.X j)) :=
        mul_le_mul hp3 (mul_le_mul_of_nonneg_right hε1 (by positivity)) (by positivity)
          (by positivity)
    _ = v37G run ^ 8 * run.sig p ^ 2 * run.X j := by ring

/-- `σ_{j-1} ampVOmS l p j ≤ G^8 σ_p² X_j` for `p + 1 < j ≤ l`. -/
private theorem v37_S (run : MasterRun) (H : run.Facts) {l p j : ℕ} (hp : 1 ≤ p) (hj : p + 1 < j)
    (hjl : j ≤ l) :
    run.sig (j - 1) * run.ampVOmS l p j ≤ v37G run ^ 8 * run.sig p ^ 2 * run.X j := by
  have hε := H.eps_nonneg
  have hε1 := H.eps_le_one
  have hG := v37_two_le_G run
  have hG0 : 0 ≤ v37G run := by linarith
  have hX := (H.X_pos j).le
  have hcA0 := run.cSharpA_nonneg H
  have hcT0 := run.cSharpTheta_nonneg H
  have hCv0 : 0 ≤ run.W.Cvth := zero_le_one.trans H.hW.Cvth_gt.le
  have hsw0 := run.steerWeight_nonneg H l
  obtain ⟨hp1, _, hp3⟩ := v37_poly run
  have hXj : 0 ≤ run.sig p ^ 2 * run.X j := by positivity
  have hTS := v37_TS_le run H (l := l) hp (by omega)
  have hTS0 : 0 ≤ run.TphiS l p :=
    le_trans (Ladder.WF_ofFn (fun j _ ↦ add_nonneg (MasterRun.ite_nonneg hsw0)
      (run.ampE7theta_nonneg H p l j)) (fun j _ ↦ H.X_pos j)).ampSum_nonneg (le_hatS_right _ _)
  have hTA := v37_TA_le run H (l := l) hp
  have hTA0 := v37_TA_nonneg run H l p
  have hE := v37_sig_E_le run H (by omega : p ≤ j)
  have hE0 : 0 ≤ run.sig (j - 1) * run.ampE7A p j :=
    mul_nonneg (H.sig_pos _).le (run.ampE7A_nonneg H p j)
  have hA := v37_sig_AS_le run H (l := l) hp hj hjl
  have hA0 : 0 ≤ run.sig (j - 1) * run.ampPhiS l p j :=
    mul_nonneg (H.sig_pos _).le
      (add_nonneg (MasterRun.ite_nonneg hsw0) (run.ampE7theta_nonneg H p l j))
  have hXm : (1 + 2 * run.eps) * run.X (p + 1) ≤ (1 + 2 * run.eps) * run.X j :=
    mul_le_mul_of_nonneg_left (H.X_mono (p + 1) j (by omega)) (by linarith)
  have hsσ : run.s (p + 1) * run.sig (p - 1) ≤ run.eps * ((1 + 2 * run.eps) * run.X j) :=
    (v37_s_succ_sig_pred_le run H hp).trans (mul_le_mul_of_nonneg_left hXm hε)
  have hwσ : steerWeight run.P.cLam run.P.sStar run.varpi l * run.sig (p - 1) ≤
      run.eps * ((1 + 2 * run.eps) * run.X j) :=
    (v37_steer_sig_pred_le run H hp (by omega)).trans (mul_le_mul_of_nonneg_left hXm hε)
  have hK0 : 0 ≤ v37G run + (1 + 4 * run.eps) *
      (run.W.Cvth + TimeRegularity.cSharpTheta run.W) := by
    positivity
  have hK : v37G run + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) ≤
      v37G run ^ 3 := by
    have h1 := v37_one_add_four_eps_le run H
    have h2 := v37_Cvth_add_cTh_le run
    have h3 : (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) ≤ v37G
        run * v37G run :=
      mul_le_mul_of_nonneg h1 h2 (by linarith) (le_trans (by positivity) h2)
    nlinarith
  have hc1 := v37_coeff1_le run H hK0 hK
  have hc2 := v37_coeff2_le run H
  calc run.sig (j - 1) * run.ampVOmS l p j
      = run.TphiS l p * (run.sig (j - 1) * run.ampE7A p j) +
          run.TA l p * (run.sig (j - 1) * run.ampPhiS l p j) := by
        unfold MasterRun.ampVOmS; ring
    _ ≤ (v37G run * steerWeight run.P.cLam run.P.sStar run.varpi l +
            (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) * run.s (p + 1)) *
            (2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 * run.sig (p - 1)) +
          (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) * run.sig p ^ 2 *
            ((1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W) * run.X j) :=
        add_le_add (mul_le_mul_of_nonneg hTS hE hTS0 (hE0.trans hE))
          (mul_le_mul_of_nonneg hTA hA hTA0 (hA0.trans hA))
    _ = 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
            (v37G run * (steerWeight run.P.cLam run.P.sStar run.varpi l * run.sig (p - 1)) +
              (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) *
                (run.s (p + 1) * run.sig (p - 1))) +
          (1 + 2 * run.eps) * (1 + 2 * TimeRegularity.cSharpA run.W) *
            ((1 + 2 * run.eps) * (1 + TimeRegularity.cSharpTheta run.W)) *
            (run.sig p ^ 2 * run.X j) := by ring
    _ ≤ 2 * TimeRegularity.cSharpA run.W * run.sig p ^ 2 *
            (v37G run * (run.eps * ((1 + 2 * run.eps) * run.X j)) +
              (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W) *
                (run.eps * ((1 + 2 * run.eps) * run.X j))) +
          v37G run ^ 7 * (run.sig p ^ 2 * run.X j) :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hwσ hG0)
          (mul_le_mul_of_nonneg_left hsσ (by positivity))) (by positivity))
          (mul_le_mul_of_nonneg_right hc2 hXj)
    _ = 2 * (1 + 2 * run.eps) * TimeRegularity.cSharpA run.W *
        (v37G run + (1 + 4 * run.eps) * (run.W.Cvth + TimeRegularity.cSharpTheta run.W)) *
            (run.eps * (run.sig p ^ 2 * run.X j)) +
          v37G run ^ 7 * (run.sig p ^ 2 * run.X j) := by ring
    _ ≤ v37G run ^ 6 * (1 * (run.sig p ^ 2 * run.X j)) + v37G run ^ 7 * (run.sig p ^ 2 * run.X j) :=
        add_le_add (mul_le_mul hc1 (mul_le_mul_of_nonneg_right hε1 hXj) (by positivity)
          (by positivity)) le_rfl
    _ = (v37G run ^ 6 + v37G run ^ 7) * (run.sig p ^ 2 * run.X j) := by ring
    _ ≤ v37G run ^ 8 * (run.sig p ^ 2 * run.X j) := mul_le_mul_of_nonneg_right hp3 hXj
    _ = v37G run ^ 8 * run.sig p ^ 2 * run.X j := by ring

end VorticityHighStageStatement

/-- The leaf `V3_7` of Proposition 4.11 for every readout run. -/
theorem VorticityHighStageStatement.proof : VorticityHighStageStatement := by
  intro run H l p _ hp _ j hj hjl
  have hT : run.ampE4 p j = run.sig p * (run.sig p / run.sig (j - 1)) := ite_eq_left (by omega)
  rw [AffineCore.VorticityHighStageStatement.v37_rho_eq, hT]
  exact ⟨AffineCore.VorticityHighStageStatement.v37_final (H.sig_pos _) (H.X_pos j)
      (AffineCore.VorticityHighStageStatement.v37_GB run H hp hj hjl),
    AffineCore.VorticityHighStageStatement.v37_final (H.sig_pos _) (H.X_pos j)
      (AffineCore.VorticityHighStageStatement.v37_S run H hp hj hjl)⟩

end AffineCore

end
