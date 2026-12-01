/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Framework.Ladder.Integrate
import AffineCore.Gauge.Framework.Ladder.Profile

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.CovectorLogHighStage
import AffineCore.Gauge.Proofs.VorticitySmallness
import AffineCore.Gauge.Proofs.AmplitudeLowStage
import AffineCore.Gauge.Proofs.TiltFirstSteer
import AffineCore.Skeleton.Framework.StageAux.OldStrainErrorsCore
import CAS.CEGA

/-!
# Ladders of the blend velocity of the previous tilt

We define the blend switch `blEta`, the weights `blAmpPhi` and `blAmpTop`, and the blend velocity
`blVel`, the right side of `φ_{l-1}' = blVel` from Lemma 4.17 (vi) (`blOde`). Each factor is
laddered from the rows at order `n` (the `blMem*` lemmas), with the chain rule through `sin`, `tan`
and `sec` on `[-1/2, 1/2]` where the smallness lemmas `blSmall*` apply. The product rule for five
ladders gives `blProdTop`, `blProd1`, `blProd2`, `blProd3` and `blVelMem`, and `blIntegrate` and
`blMainOf` close the step by integration once the ratio is bounded. The top numerator and the first
older family are bounded by powers of the gauge (`blRatioTop`, `blRatioF1`).
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TiltBlendStatement

open Ladders TimeRegularity MasterRun LadderAux

/-- The blend switch `η(Γ_l (t - t_a(l)))`. -/
def blEta (run : MasterRun) (l : ℕ) (t : ℝ) : ℝ := run.P.eta (run.Gam l * (t - run.tA l))

/-- The weights of `φ_{l-1}`: `s_l` at stage `l`. -/
@[expose] def blAmpPhi (run : MasterRun) (l : ℕ) : ℕ → ℝ := ampAt l (run.s l)

/-- The weights of the current tilt `φ_l` in the blend: `s_l` at stage `l` plus the E1 weights. -/
@[expose] def blAmpTop (run : MasterRun) (l j : ℕ) : ℝ := ampAt l (run.s l) j + run.ampE1 l j

/-- The size `ε s_l + C_ϑ s_l` of the current tilt in the blend. -/
@[expose] def blSTop (run : MasterRun) (l : ℕ) : ℝ := run.eps * run.s l + run.W.Cvth * run.s l

/-- The laddered size of `φ_{l-1}`. -/
def blTphi (run : MasterRun) (l : ℕ) : ℝ :=
  hatS (run.eps * run.s l) (Ladder.ofFn run.X (blAmpPhi run l) l)

/-- The laddered size of `φ_l`. -/
def blTtop (run : MasterRun) (l : ℕ) : ℝ :=
  hatS (blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l)

/-- The chain rule constants of `tan` on `[-1/2, 1/2]`, scaled by `(2T)^(r-1)`. -/
def blKtan (T : ℝ) (r : ℕ) : ℝ := derivSup Real.tan (Icc (-(1 / 2)) (1 / 2)) r * (2 * T) ^ (r - 1)

/-- The chain rule constants of `sec = 1/cos` on `[-1/2, 1/2]`, scaled by `(2T)^(r-1)`. -/
def blKsec (T : ℝ) (r : ℕ) : ℝ :=
  derivSup (fun x ↦ (Real.cos x)⁻¹) (Icc (-(1 / 2)) (1 / 2)) r * (2 * T) ^ (r - 1)

/-- `blAmpPhi` is nonnegative. -/
private theorem blAmpPhi_nonneg (run : MasterRun) (H : run.Facts) (l j : ℕ) :
    0 ≤ blAmpPhi run l j := by
  change (0 : ℝ) ≤ (if j = l then run.s l else 0)
  split_ifs
  exacts [H.s_nonneg l, le_rfl]

/-- `blAmpTop` is nonnegative. -/
private theorem blAmpTop_nonneg (run : MasterRun) (H : run.Facts) (l j : ℕ) :
    0 ≤ blAmpTop run l j :=
  add_nonneg (blAmpPhi_nonneg run H l j) (run.ampE1_nonneg H l j)

/-- Under the rows at order `n`, `φ_{l-1}` is laddered on the blend with size `ε s_l` (row E5). -/
private theorem blMemPhi {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem C n (run.tA l) (run.t1 l) (run.phi (l - 1)) (run.eps * run.s l)
      (Ladder.ofFn run.X (blAmpPhi run l) l) :=
  ((hI .E5 l (by omega)).2.2.1 hl).ladderMem (H.tA_lt_t1 l (by omega)) (fun j _ ↦
    blAmpPhi_nonneg run H l j)
    (fun j _ ↦ H.X_pos j)

/-- The gap `ϑ_q` is laddered on the blend with size `C_ϑ s_q` (row E1). -/
private theorem blMemVth {run : MasterRun} {H : run.Facts} {C : CSeq} {n l q : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hq : 2 ≤ q) (hql : q ≤ l) :
    LadderMem C n (run.tA l) (run.t1 l) (run.vartheta q) (run.W.Cvth * run.s q)
      (Ladder.ofFn run.X (run.ampE1 q) l) :=
  have hl : 1 ≤ l := by omega
  (memE1 hI hl hq hql).restrict (H.tIn_lt_tA l (by omega)).le (H.t1_lt_tB l (by omega)).le
    (H.tA_lt_t1 l (by omega))

/-- The vorticity `Ω_i` of a landed layer is laddered on the blend with size `C_W σ_i` (row E4). -/
private theorem blMemOm {run : MasterRun} {H : run.Facts} {C : CSeq} {n l i : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) (hi : 1 ≤ i) (hil : i + 1 ≤ l) :
    LadderMem C n (run.tA l) (run.t1 l) (run.Omega i) (run.W.CW * run.sig i)
      (Ladder.ofFn run.X (run.ampE4 i) l) :=
  (memE4 hI (by omega) hi hil).restrict (H.tIn_lt_tA l (by omega)).le (H.t1_lt_tB l (by omega)).le
    (H.tA_lt_t1 l (by omega))

/-- The angle `θ_{i,k}` is laddered on the blend with size `(1 + ε) C_ϑ s_{i+1}` (row E7). -/
private theorem blMemTheta {run : MasterRun} {H : run.Facts} {C : CSeq} {n l i k : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hi : 1 ≤ i) (hik : i < k) (hkl : k ≤ l) :
    LadderMem C n (run.tA l) (run.t1 l) (run.theta i k) ((1 + run.eps) * run.W.Cvth * run.s (i + 1))
      (Ladder.ofFn run.X (run.ampE7theta i k) l) :=
  have hl : 1 ≤ l := by omega
  (memE7theta hI hl hi hik hkl).restrict (H.tIn_lt_tA l (by omega)).le (H.t1_lt_tB l (by omega)).le
    (H.tA_lt_t1 l (by omega))

/-- The current tilt `φ_l` is laddered on the blend with size `blSTop` and weights `blAmpTop`. -/
private theorem blMemTop {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem C n (run.tA l) (run.t1 l) (run.phi l) (blSTop run l)
      (Ladder.ofFn run.X (blAmpTop run l) l) :=
  (((blMemPhi hI hl).add_same (blMemVth hI (by omega) le_rfl)).congr fun t ht ↦
      H.phi_top_GB l (by omega) t ⟨(H.tIn_lt_tA l (by omega)).le.trans ht.1, ht.2⟩).ladder_congrL
    (Ladder.WF_ofFn (fun j _ ↦ blAmpTop_nonneg run H l j) (fun j _ ↦ H.X_pos j))
    (fun k ↦ Ladder.L_append_ofFn _ _ _ _ _)

/-- The smooth step takes values in `[0, 1]`. -/
private theorem blEta_mem (run : MasterRun) (H : run.Facts) (x : ℝ) : 0 ≤ run.P.eta x ∧
    run.P.eta x ≤ 1 := by
  constructor
  · rcases le_or_gt x 0 with hx | hx
    · exact (H.hP.eta_zero x hx).symm.le
    · calc (0 : ℝ) = run.P.eta 0 := (H.hP.eta_zero 0 le_rfl).symm
        _ ≤ run.P.eta x := H.hP.eta_mono hx.le
  · rcases le_or_gt 1 x with hx | hx
    · exact (H.hP.eta_one x hx).le
    · calc run.P.eta x ≤ run.P.eta 1 := H.hP.eta_mono hx.le
        _ = 1 := H.hP.eta_one 1 le_rfl

/-- The single-rate ladder of `Γ_l` is dominated by the ladder concentrated at stage `l`. -/
private theorem blL_single_le (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    (Ladder.single 1 (run.Gam l)).L k ≤ (Ladder.ofFn run.X (ampAt l 1) l).L k := by
  rw [Ladder.L_single, Ladder.L_ofFn, one_mul]
  have : ∑ j ∈ Finset.range (l + 1), ampAt l 1 j * run.X j ^ k = run.X l ^ k := by
    rw [Finset.sum_eq_single_of_mem l (Finset.mem_range.2 (Nat.lt_succ_self l))]
    · simp [ampAt]
    · intro j _ hj; simp [ampAt, hj]
  rw [this]
  exact pow_le_pow_left₀ (H.Gam_nonneg l) (H.Gam_le_X l hl) k

/-- The switch `blEta` is laddered with size `1` and the profile constants `ν`. -/
private theorem blMemEta {run : MasterRun} {H : run.Facts} {n l : ℕ} (hl : 3 ≤ l) :
    LadderMem run.nu n (run.tA l) (run.t1 l) (blEta run l) 1 (Ladder.ofFn run.X (ampAt l 1) l) := by
  have h := LadderMem.profile run.nu n (H.tA_lt_t1 l (by omega)) run.P.eta H.eta_smooth
    (fun k ↦ if k = 0 then 1 else run.nu k)
    (fun k _ x ↦ by
      split_ifs with hk
      · subst hk; rw [iteratedDeriv_zero, abs_le]
        exact ⟨by linarith [(blEta_mem run H x).1], (blEta_mem run H x).2⟩
      · exact H.eta_dom k x)
    (fun k hk _ ↦ by rw [ite_eq_right (by omega)]) (H.Gam_pos l (by omega)) (run.tA l)
  rw [ite_eq_left rfl] at h
  exact h.ladder_mono (Ladder.WF_ofFn (fun j _ ↦ by
    unfold ampAt; split_ifs <;> norm_num) (fun j _ ↦ H.X_pos j))
    (fun k _ _ ↦ blL_single_le run H (by omega) k)

/-- The complementary switch `1 - blEta` is laddered with size `1`. -/
private theorem blMemOneSubEta {run : MasterRun} {H : run.Facts} {n l : ℕ} (hl : 3 ≤ l) :
    LadderMem run.nu n (run.tA l) (run.t1 l) (fun t ↦ 1 - blEta run l t) 1
      (Ladder.ofFn run.X (ampAt l 1) l) := by
  have hc := LadderMem.const run.nu n (H.tA_lt_t1 l (by omega)) (1 : ℝ) (S := 1) (by simp)
  have h := (hc.sub_same (blMemEta (H := H) hl)).resize (S' := 1) fun t _ ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have := blEta_mem run H (run.Gam l * (t - run.tA l))
    constructor <;> simp only [blEta] <;> linarith [this.1, this.2]
  exact h.ladder_congrL (Ladder.WF_ofFn (fun j _ ↦ by
    unfold ampAt; split_ifs <;> norm_num) (fun j _ ↦ H.X_pos j))
    (fun k ↦ by rw [List.nil_append])

/-- `cos x ≥ 1/2` for `|x| ≤ 1/2`. -/
private theorem blHalfLeCos {x : ℝ} (hx : |x| ≤ 1 / 2) : 1 / 2 ≤ Real.cos x := by cas

/-- `|sec x| ≤ 2` for `|x| ≤ 1/2`. -/
private theorem blAbsSecLe (x : ℝ) (hx : |x| ≤ 1 / 2) : |(Real.cos x)⁻¹| ≤ 2 := by
  have hc := blHalfLeCos hx
  have hc0 : 0 < Real.cos x := by linarith
  rw [abs_of_pos (inv_pos.2 hc0)]
  calc (Real.cos x)⁻¹ ≤ (1 / 2)⁻¹ := (inv_le_inv₀ hc0 (by norm_num)).2 hc
    _ = 2 := by norm_num

/-- The E7 weights of `θ_{p,q}` sum to at most `cSharpTheta 2 (1 + 2ε) s_{p+1}`. -/
private theorem blSumAmpE7theta_le (run : MasterRun) (H : run.Facts) {p q : ℕ} (hp : 1 ≤ p)
    (hpq : p < q) (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1), run.ampE7theta p q j ≤
      TimeRegularity.cSharpTheta run.W * (run.s (p + 1) * (2 * (1 + 2 * run.eps))) := by
  have hsq : run.s q ≤ run.s (p + 1) := by
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hpq) with h | h
    · rw [← h]
    · calc run.s q ≤ ∑ j ∈ Finset.Icc (p + 2) q, run.s j :=
            Finset.single_le_sum (fun j _ ↦ H.s_nonneg j) (Finset.mem_Icc.2 ⟨h, le_rfl⟩)
        _ ≤ run.eps * run.s (p + 1) := H.s_tail_le (p + 1) q (by omega)
        _ ≤ 1 * run.s (p + 1) := mul_le_mul_of_nonneg_right H.eps_le_one (H.s_nonneg _)
        _ = run.s (p + 1) := one_mul _
  refine (AffineCore.CovectorLogHighStageStatement.sum_ampE7theta_le_of_lt run H hp hpq l).trans
    (mul_le_mul_of_nonneg_left ?_ (run.cSharpTheta_nonneg H))
  nlinarith [mul_le_mul_of_nonneg_right hsq (by linarith [H.eps_nonneg] : 0 ≤ 1 + 2 * run.eps),
    mul_nonneg (H.s_nonneg (p + 1)) H.eps_nonneg]

/-- The letters and `ε` of the blend estimates are at most the gauge. -/
theorem blLetters (run : MasterRun) (H : run.Facts) :
    run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
      run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
      TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := by
  have h0 := MasterPhi.two_le_gauge run.phiEnv
  have he := MasterRun.Facts.eps_le_half run H
  have h2 := MasterPhi.le_one_add_sq run.W.CW
  have h3 := MasterPhi.le_one_add_sq run.W.Cvth
  have h4 : TimeRegularity.cSharpTheta run.W = run.W.Cvth := rfl
  have g2 : 0 ≤ MasterPhi.gauge run.phiEnv - 2 - run.W.CW ^ 2 := by
    change 0 ≤ AffineCore.TimeRegularity.letterGauge run.W run.A run.P - 2 - run.W.CW ^ 2
    unfold AffineCore.TimeRegularity.letterGauge; ring_nf; positivity
  have g3 : 0 ≤ MasterPhi.gauge run.phiEnv - 2 - run.W.Cvth ^ 2 := by
    change 0 ≤ AffineCore.TimeRegularity.letterGauge run.W run.A run.P - 2 - run.W.Cvth ^ 2
    unfold AffineCore.TimeRegularity.letterGauge; ring_nf; positivity
  rw [h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `4 T ≤ 1` for `T ≤ ε gauge^6`. -/
private theorem blFourMulLeOne (run : MasterRun) (H : run.Facts) {T : ℝ}
    (hT : T ≤ run.eps * MasterPhi.gauge run.phiEnv ^ 6) : 4 * T ≤ 1 := by
  have hg2 : 2 ≤ MasterPhi.gauge run.phiEnv := MasterPhi.two_le_gauge _
  set g := MasterPhi.gauge run.phiEnv
  have he := H.eps_nonneg
  have h4 : (4 : ℝ) ≤ g * g := by nlinarith
  have hε8 : run.eps * g ^ 8 ≤ 1 := H.eps_gauge
  have hM : 0 ≤ run.eps * g ^ 6 := mul_nonneg he (by positivity)
  calc 4 * T ≤ 4 * (run.eps * g ^ 6) := mul_le_mul_of_nonneg_left hT (by norm_num)
    _ ≤ (g * g) * (run.eps * g ^ 6) := mul_le_mul_of_nonneg_right h4 hM
    _ = run.eps * g ^ 8 := by ring
    _ ≤ 1 := hε8

/-- `2 T ≤ 1` for `T ≤ ε gauge^6`. -/
private theorem blTwoMulLeOne (run : MasterRun) (H : run.Facts) {T : ℝ}
    (hT : T ≤ run.eps * MasterPhi.gauge run.phiEnv ^ 6) : 2 * T ≤ 1 := by
  have := blFourMulLeOne run H hT
  linarith

/-- `x + y + z ≤ g^6` for `x, y, z ≤ g` and `g ≥ 2`. -/
private theorem blThreeLe {g x y z : ℝ} (hg : 2 ≤ g) (hx : x ≤ g) (hy : y ≤ g) (hz : z ≤ g) :
    x + y + z ≤ g ^ 6 := by
  have hgg : 4 ≤ g * g := by nlinarith
  have h3 : x + y + z ≤ g * g * g := by nlinarith
  have h1 : 1 ≤ g := by linarith
  calc x + y + z ≤ g ^ 3 := by linarith [show g * g * g = g ^ 3 by ring]
    _ ≤ g ^ 6 := pow_le_pow_right₀ h1 (by norm_num)

/-- `2 blTphi ≤ 1`. -/
private theorem blSmallPhi (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    2 * blTphi run l ≤ 1 := by
  obtain ⟨hεg, h1g, -, -, -⟩ :
      run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
        run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := blLetters run H
  set g := MasterPhi.gauge run.phiEnv
  have hg1 : 1 ≤ g := by linarith [MasterPhi.two_le_gauge run.phiEnv]
  have he := H.eps_nonneg
  have hs := H.s_nonneg l
  have hsε := H.s_le_eps l (by omega)
  have hT : blTphi run l ≤ run.s l := by
    refine hatS_le ?_ ?_
    · nlinarith [H.eps_le_one]
    · rw [Ladder.ampSum_ofFn];
          exact (AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt l (run.s l)).le
  refine blTwoMulLeOne run H (hT.trans (hsε.trans ?_))
  calc run.eps = run.eps * 1 := (mul_one _).symm
    _ ≤ run.eps * g ^ 6 := mul_le_mul_of_nonneg_left (one_le_pow₀ hg1) he

/-- `blTtop ≤ s_l (C_ϑ + 1 + 2ε + 1)`. -/
private theorem blTtop_le (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 1 ≤ l) :
    blTtop run l ≤ run.s l * (run.W.Cvth + (1 + 2 * run.eps) + 1) := by
  have he := H.eps_nonneg
  have hs := H.s_nonneg l
  have hC := run.Cvth_nonneg H
  refine hatS_le ?_ ?_
  · change run.eps * run.s l + run.W.Cvth * run.s l ≤ _
    nlinarith
  · rw [Ladder.ampSum_ofFn]
    change ∑ j ∈ Finset.range (l + 1), (ampAt l (run.s l) j + run.ampE1 l j) ≤ _
    rw [Finset.sum_add_distrib, AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt]
    have := run.sum_ampE1_le H hl l
    nlinarith

/-- `2 blTtop ≤ 1`. -/
private theorem blSmallTop (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    2 * blTtop run l ≤ 1 := by
  obtain ⟨hεg, h1g, -, hCvg, -⟩ :
      run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
        run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := blLetters run H
  set g := MasterPhi.gauge run.phiEnv
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge run.phiEnv
  have he := H.eps_nonneg
  have hC := run.Cvth_nonneg H
  have hsε := H.s_le_eps l (by omega)
  have hpoly : run.W.Cvth + (1 + 2 * run.eps) + 1 ≤ g ^ 6 := blThreeLe hg2 hCvg h1g (by linarith)
  have hT := blTtop_le run H (l := l) (by omega)
  exact blTwoMulLeOne run H (hT.trans (mul_le_mul hsε hpoly (by positivity) he))

/-- `2 T1 l l ≤ 1`. -/
private theorem blSmallT1 (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 2 ≤ l) :
    2 * run.T1 l l ≤ 1 := by
  obtain ⟨hεg, h1g, -, hCvg, -⟩ :
      run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
        run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := blLetters run H
  set g := MasterPhi.gauge run.phiEnv
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge run.phiEnv
  have he := H.eps_nonneg
  have hs := H.s_nonneg l
  have hC := run.Cvth_nonneg H
  have hsε := H.s_le_eps l hl
  have hsum := run.sum_ampE1_le H (by omega : 1 ≤ l) l
  have hT : run.T1 l l ≤ run.s l * (run.W.Cvth + (1 + 2 * run.eps)) := by
    refine hatS_le (by nlinarith) ?_
    rw [Ladder.ampSum_ofFn]; nlinarith
  have hpoly : run.W.Cvth + (1 + 2 * run.eps) ≤ g ^ 6 := by
    have := blThreeLe hg2 hCvg h1g (by linarith : (0 : ℝ) ≤ g); linarith
  exact blTwoMulLeOne run H (hT.trans (mul_le_mul hsε hpoly (by positivity) he))

/-- `4` times the laddered size of `θ_{i,q}` is at most `1`. -/
private theorem blSmallPair (run : MasterRun) (H : run.Facts) {l i q : ℕ} (hi : 1 ≤ i)
    (hiq : i < q) :
    4 * hatS ((1 + run.eps) * run.W.Cvth * run.s (i + 1))
      (Ladder.ofFn run.X (run.ampE7theta i q) l) ≤ 1 := by
  obtain ⟨hεg, h1g, -, hCvg, hcsg⟩ :
      run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
        run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := blLetters run H
  set g := MasterPhi.gauge run.phiEnv
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge run.phiEnv
  have he := H.eps_nonneg
  have hs := H.s_nonneg (i + 1)
  have hC := run.Cvth_nonneg H
  have hc : 0 ≤ TimeRegularity.cSharpTheta run.W := run.cSharpTheta_nonneg H
  have hsε := H.s_le_eps (i + 1) (by omega)
  have hsum := blSumAmpE7theta_le run H hi hiq l
  have h1e : 0 ≤ 1 + 2 * run.eps := by linarith
  have hx1 := mul_nonneg (mul_nonneg hs h1e) hC
  have hx2 := mul_nonneg (mul_nonneg hs h1e) hc
  have hT : hatS ((1 + run.eps) * run.W.Cvth * run.s (i + 1))
      (Ladder.ofFn run.X (run.ampE7theta i q) l) ≤
      run.s (i + 1) *
          ((1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W)) := by
    refine hatS_le (by nlinarith) ?_
    rw [Ladder.ampSum_ofFn]; nlinarith
  have hpoly : (1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W) ≤ g ^ 6 := by
    have h1 : run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W ≤ g * g * g := by nlinarith
    calc (1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W) ≤
          g * (g * g * g) :=
          mul_le_mul h1g h1 (by positivity) (by linarith)
      _ = g ^ 4 := by ring
      _ ≤ g ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine blFourMulLeOne run H (hT.trans ?_)
  exact mul_le_mul hsε hpoly (by positivity) he

/-- `2 T3 l i l ≤ 1`. -/
private theorem blSmallT3 (run : MasterRun) (H : run.Facts) {l i : ℕ} (hi : 1 ≤ i)
    (hil : i + 2 ≤ l) :
    2 * run.T3 l i l ≤ 1 := by
  obtain ⟨hεg, h1g, -, hCvg, hcsg⟩ :
      run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
        run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := blLetters run H
  set g := MasterPhi.gauge run.phiEnv
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge run.phiEnv
  have he := H.eps_nonneg
  have hs := H.s_nonneg (i + 1)
  have hC := run.Cvth_nonneg H
  have hc : 0 ≤ TimeRegularity.cSharpTheta run.W := run.cSharpTheta_nonneg H
  have hsε := H.s_le_eps (i + 1) (by omega)
  have hsum1 := blSumAmpE7theta_le run H hi (by omega : i < l) l
  have hsum2 := blSumAmpE7theta_le run H hi (by omega : i < l - 1) l
  have h1e : 0 ≤ 1 + 2 * run.eps := by linarith
  have hx1 := mul_nonneg (mul_nonneg hs h1e) hC
  have hx2 := mul_nonneg (mul_nonneg hs h1e) hc
  have hT : run.T3 l i l ≤ 2 *
      (run.s (i + 1) *
          ((1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W))) := by
    refine hatS_le (by nlinarith) ?_
    rw [Ladder.ampSum_ofFn]
    change ∑ j ∈ Finset.range (l + 1), (run.ampE7theta i l j + run.ampE7theta i (l - 1) j) ≤ _
    rw [Finset.sum_add_distrib]; nlinarith
  have hpoly : 2 *
      ((1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W)) ≤ g ^ 6 := by
    have h1 : run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W ≤ g * g * g := by nlinarith
    calc 2 * ((1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W)) ≤
          g * (g * (g * g * g)) :=
          mul_le_mul hg2 (mul_le_mul h1g h1 (by positivity) (by linarith))
            (by positivity) (by linarith)
      _ = g ^ 5 := by ring
      _ ≤ g ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine blTwoMulLeOne run H (hT.trans ?_)
  calc 2 *
        (run.s (i + 1) * ((1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W)))
      = run.s (i + 1) *
        (2 * ((1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W))) := by ring
    _ ≤ run.eps * g ^ 6 := mul_le_mul hsε hpoly (by positivity) he

/-- `1/2 < π/2`. -/
private theorem blHalfLtPiDivTwo : (1 / 2 : ℝ) < Real.pi / 2 :=
  lt_of_lt_of_le (by norm_num) Real.one_le_pi_div_two

/-- `sin φ_{l-1}` is laddered on the blend with the Bell constants. -/
private theorem blMemSinPhi {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.phi (l - 1) t))
      (run.eps * run.s l)
      (Ladder.ofFn run.X (blAmpPhi run l) l) :=
  (blMemPhi hI hl).sin_small (le_hatS_right _ _) (blSmallPhi run H hl) fun _ ht ↦
    Real.abs_sin_le_abs.trans ((blMemPhi hI hl).size_abs ht)

/-- `|φ_{l-1}| ≤ 1/2` on the blend. -/
private theorem blAbsPhiLe {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    ∀ t ∈ Icc (run.tA l) (run.t1 l), |run.phi (l - 1) t| ≤ 1 / 2 := fun t ht ↦ by
  have h := blSmallPhi run H hl
  have :=
    ((blMemPhi hI hl).size_abs ht).trans (le_hatS_left _ (Ladder.ofFn run.X (blAmpPhi run l) l))
  change |run.phi (l - 1) t| ≤ blTphi run l at this
  linarith

/-- `|φ_l| ≤ 1/2` on the blend. -/
private theorem blAbsTopLe {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    ∀ t ∈ Icc (run.tA l) (run.t1 l), |run.phi l t| ≤ 1 / 2 := fun t ht ↦ by
  have h := blSmallTop run H hl
  have :=
    ((blMemTop hI hl).size_abs ht).trans (le_hatS_left _ (Ladder.ofFn run.X (blAmpTop run l) l))
  change |run.phi l t| ≤ blTtop run l at this
  linarith

/-- `tan φ_{l-1}` is laddered on the blend with constants composed with `blKtan`. -/
private theorem blMemTanPhi {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem (C.compWith (blKtan (blTphi run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ Real.tan (run.phi (l - 1) t)) (2 * (run.eps * run.s l))
        (Ladder.ofFn run.X (blAmpPhi run l) l) :=
  (blMemPhi hI hl).tan blHalfLtPiDivTwo (blAbsPhiLe hI hl) (le_hatS_right _ _) fun t ht ↦
    (Skeleton.StageAux.OldStrainErrorsCore.abs_tan_le _ (blAbsPhiLe hI hl t ht)).trans
      (mul_le_mul_of_nonneg_left ((blMemPhi hI hl).size_abs ht) zero_le_two)

/-- `tan φ_l` is laddered on the blend. -/
private theorem blMemTanTop {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem (C.compWith (blKtan (blTtop run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ Real.tan (run.phi l t)) (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l) :=
  (blMemTop hI hl).tan blHalfLtPiDivTwo (blAbsTopLe hI hl) (le_hatS_right _ _) fun t ht ↦
    (Skeleton.StageAux.OldStrainErrorsCore.abs_tan_le _ (blAbsTopLe hI hl t ht)).trans
      (mul_le_mul_of_nonneg_left ((blMemTop hI hl).size_abs ht) zero_le_two)

/-- `sec φ_l` is laddered on the blend. -/
private theorem blMemSecTop {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem (C.compWith (blKsec (blTtop run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ (Real.cos (run.phi l t))⁻¹) 2 (Ladder.ofFn run.X (blAmpTop run l) l) :=
  (blMemTop hI hl).sec blHalfLtPiDivTwo (blAbsTopLe hI hl) (le_hatS_right _ _) fun t ht ↦
    blAbsSecLe _ (blAbsTopLe hI hl t ht)

/-- `sin ϑ_l` is laddered on the blend. -/
private theorem blMemSinVth {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l) :
    LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.vartheta l t))
      (run.W.Cvth * run.s l) (Ladder.ofFn run.X (run.ampE1 l) l) :=
  (V1_1 hI (by omega) le_rfl (le_hatS_right _ _) (blSmallT1 run H (by omega))).restrict
    (H.tIn_lt_tA l (by omega)).le (H.t1_lt_tB l (by omega)).le (H.tA_lt_t1 l (by omega))

/-- `sin(θ_{i,l} + θ_{i,l-1})` is laddered on the blend. -/
private theorem blMemSinSum {run : MasterRun} {H : run.Facts} {C : CSeq} {n l i : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hi : 1 ≤ i) (hil : i + 2 ≤ l) :
    LadderMem C.bell n (run.tA l) (run.t1 l)
      (fun t ↦ Real.sin (run.theta i l t + run.theta i (l - 1) t))
      ((1 + run.eps) * run.W.Cvth * run.s (i + 1) + (1 + run.eps) * run.W.Cvth * run.s (i + 1))
      (Ladder.ofFn run.X (run.ampF3 i l) l) :=
  have hl : 3 ≤ l := by omega
  (V1_3n hI le_rfl hi hil (le_hatS_right _ _)
    (blSmallT3 run H hi hil)).restrict
    (H.tIn_lt_tA l (by omega)).le (H.t1_lt_tB l (by omega)).le (H.tA_lt_t1 l (by omega))

/-- `sin(2 θ_{i,l})` is laddered on the blend. -/
private theorem blMemSinTwoTop {run : MasterRun} {H : run.Facts} {C : CSeq} {n l i : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hi : 1 ≤ i) (hil : i + 2 ≤ l) :
    LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (2 * run.theta i l t))
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i l j) l) :=
  have hl : 3 ≤ l := by omega
  (V2_2 hI le_rfl hi hil (blSmallPair run H (l := l) hi (by omega))).restrict
    (H.tIn_lt_tA l (by omega)).le (H.t1_lt_tB l (by omega)).le (H.tA_lt_t1 l (by omega))

/-- `sin(2 θ_{i,l-1})` is laddered on the blend. -/
private theorem blMemSinTwoPrev {run : MasterRun} {H : run.Facts} {C : CSeq} {n l i : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hi : 1 ≤ i) (hil : i + 2 ≤ l) :
    LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (2 * run.theta i (l - 1) t))
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i (l - 1) j) l) := by
  have hl : 3 ≤ l := by omega
  have h1 := blMemTheta hI hi (by omega : i < l - 1) (by omega : l - 1 ≤ l)
  have h2 : LadderMem C n (run.tA l) (run.t1 l) (fun t ↦ 2 * run.theta i (l - 1) t)
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i (l - 1) j) l) :=
    (h1.const_mul_nonneg zero_le_two).ladder_congrL
      (Ladder.WF_ofFn (fun j _ ↦ mul_nonneg zero_le_two (run.ampE7theta_nonneg H i (l - 1) j))
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_scale_ofFn _ _ _ _ _)
  have h4 := blSmallPair run H (l := l) hi (by omega : i < l - 1)
  have hT : (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i (l - 1) j) l).ampSum ≤
      2 * hatS ((1 + run.eps) * run.W.Cvth * run.s (i + 1))
        (Ladder.ofFn run.X (run.ampE7theta i (l - 1)) l) := by
    rw [Ladder.ampSum, ← Ladder.L_scale_ofFn, Ladder.L_scale]
    exact mul_le_mul_of_nonneg_left (le_hatS_right _ _) zero_le_two
  exact h2.sin_small hT (by linarith) fun _ ht ↦ Real.abs_sin_le_abs.trans (h2.size_abs ht)

/-- `blKtan T r ≤ Kout r` for `0 ≤ T` and `2T ≤ 1`. -/
private theorem blKtan_le (run : MasterRun) {T : ℝ} (hT0 : 0 ≤ T) (h2T : 2 * T ≤ 1) (r : ℕ) :
    blKtan T r ≤ MasterPhi.Kout run.phiEnv r := by
  have hx : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hD : 0 ≤ derivSup Real.tan (Icc (-(1 / 2 : ℝ)) (1 / 2)) r :=
    derivSup_nonneg_of_mem isCompact_Icc isOpen_cosNeZero (Icc_subset_cosNeZero blHalfLtPiDivTwo)
      contDiffOn_tan r hx
  have hG : 1 ≤ 2 * MasterPhi.gauge run.phiEnv := by linarith [MasterPhi.two_le_gauge run.phiEnv]
  have hpow : (2 * T) ^ (r - 1) ≤ (2 * MasterPhi.gauge run.phiEnv) ^ r :=
    (pow_le_one₀ (mul_nonneg zero_le_two hT0) h2T).trans (one_le_pow₀ hG)
  unfold blKtan MasterPhi.Kout
  rw [mul_comm]
  exact mul_le_mul hpow (le_max_of_le_left (le_max_left _ _)) hD
      (pow_nonneg (zero_le_one.trans hG) _)

/-- `blKsec T r ≤ Kout r` for `0 ≤ T` and `2T ≤ 1`. -/
private theorem blKsec_le (run : MasterRun) {T : ℝ} (hT0 : 0 ≤ T) (h2T : 2 * T ≤ 1) (r : ℕ) :
    blKsec T r ≤ MasterPhi.Kout run.phiEnv r := by
  have hx : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hD : 0 ≤ derivSup (fun x ↦ (Real.cos x)⁻¹) (Icc (-(1 / 2 : ℝ)) (1 / 2)) r :=
    derivSup_nonneg_of_mem isCompact_Icc isOpen_cosNeZero (Icc_subset_cosNeZero blHalfLtPiDivTwo)
      contDiffOn_sec r hx
  have hG : 1 ≤ 2 * MasterPhi.gauge run.phiEnv := by linarith [MasterPhi.two_le_gauge run.phiEnv]
  have hpow : (2 * T) ^ (r - 1) ≤ (2 * MasterPhi.gauge run.phiEnv) ^ r :=
    (pow_le_one₀ (mul_nonneg zero_le_two hT0) h2T).trans (one_le_pow₀ hG)
  unfold blKsec MasterPhi.Kout
  rw [mul_comm]
  exact mul_le_mul hpow (le_max_of_le_left (le_max_right _ _)) hD
      (pow_nonneg (zero_le_one.trans hG) _)

/-- `blTphi ≥ 0`. -/
private theorem blTphi_nonneg (run : MasterRun) (H : run.Facts) (l : ℕ) : 0 ≤ blTphi run l :=
  (mul_nonneg H.eps_nonneg (H.s_nonneg l)).trans (le_hatS_left _ _)

/-- `blTtop ≥ 0`. -/
private theorem blTtop_nonneg (run : MasterRun) (H : run.Facts) (l : ℕ) : 0 ≤ blTtop run l :=
  (add_nonneg (mul_nonneg H.eps_nonneg (H.s_nonneg l))
    (mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg l))).trans
    (le_hatS_left _ _)

/-- The constant sequences of the five factors of the top term. -/
def blCsTop (run : MasterRun) (C : CSeq) (l : ℕ) : Fin 5 → CSeq :=
  ![run.nu, C, C.bell, C.compWith (blKsec (blTtop run l)), C.bell]

/-- The sizes of the five factors of the top term. -/
def blSsTop (run : MasterRun) (l : ℕ) : Fin 5 → ℝ :=
  ![1, run.W.CW * run.sig (l - 1), run.W.Cvth * run.s l, 2, run.eps * run.s l]

/-- The laddered sizes of the five factors of the top term. -/
def blTsTop (run : MasterRun) (l : ℕ) : Fin 5 → ℝ :=
  ![1, run.TOm l (l - 1), run.T1 l l, hatS 2 (Ladder.ofFn run.X (blAmpTop run l) l), blTphi run l]

/-- The weights of the five factors of the top term. -/
def blAsTop (run : MasterRun) (l : ℕ) : Fin 5 → ℕ → ℝ :=
  ![ampAt l 1, run.ampE4 (l - 1), run.ampE1 l, blAmpTop run l, blAmpPhi run l]

/-- The product weights of the top term. -/
def blAmpGTop (run : MasterRun) (l j : ℕ) : ℝ :=
  ∑ s, (∏ s' ∈ Finset.univ.erase s, blTsTop run l s') * blAsTop run l s j

/-- The laddered size of the unit weight ladder is at most `1`. -/
theorem blHatS_one {X : ℕ → ℝ} {l : ℕ} : hatS 1 (Ladder.ofFn X (ampAt l 1) l) ≤ 1 :=
  hatS_le le_rfl (AffineCore.TiltFirstSteerStatement.v5s12_ampSum_ampAt 1).le

/-- The top term `η Ω_{l-1} sin ϑ_l sec φ_l sin φ_{l-1}` is laddered by the product rule. -/
private theorem blProdTop {run : MasterRun} (H : run.Facts) {C : CSeq} {n l : ℕ}
    (hEta : LadderMem run.nu n (run.tA l) (run.t1 l) (blEta run l) 1
      (Ladder.ofFn run.X (ampAt l 1) l))
    (hOm : LadderMem C n (run.tA l) (run.t1 l) (run.Omega (l - 1)) (run.W.CW * run.sig (l - 1))
      (Ladder.ofFn run.X (run.ampE4 (l - 1)) l))
    (hSin : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.vartheta l t))
      (run.W.Cvth * run.s l) (Ladder.ofFn run.X (run.ampE1 l) l))
    (hSec : LadderMem (C.compWith (blKsec (blTtop run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ (Real.cos (run.phi l t))⁻¹) 2 (Ladder.ofFn run.X (blAmpTop run l) l))
    (hSphi : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.phi (l - 1) t))
      (run.eps * run.s l) (Ladder.ofFn run.X (blAmpPhi run l) l)) :
    LadderMem (CSeq.convN (blCsTop run C l)) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![blEta run l t, run.Omega (l - 1) t, Real.sin (run.vartheta l t),
        (Real.cos (run.phi l t))⁻¹, Real.sin (run.phi (l - 1) t)] s)
      (∏ s : Fin 5, blSsTop run l s) (Ladder.ofFn run.X (blAmpGTop run l) l) := by
  refine LadderMem.prod_ofFn (Cs := blCsTop run C l)
    (fs := ![blEta run l, run.Omega (l - 1), fun t ↦ Real.sin (run.vartheta l t),
      fun t ↦ (Real.cos (run.phi l t))⁻¹, fun t ↦ Real.sin (run.phi (l - 1) t)])
    (Ss := blSsTop run l) (Ts := blTsTop run l) (as := blAsTop run l) ?_ (fun j _ ↦ H.X_pos j) ?_
  · intro s
    fin_cases s <;> simp only [blCsTop, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, blSsTop,
        blAsTop, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> assumption
  · intro s
    fin_cases s <;> simp [blSsTop, blTsTop, blAsTop, MasterRun.TOm,
        MasterRun.T1, blTphi, blHatS_one]

/-- A nonnegative constant is laddered with size itself and zero weights. -/
private theorem blMemConst (C : CSeq) (n : ℕ) {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 0 ≤ c)
    {X : ℕ → ℝ} {l : ℕ}
    (hX : ∀ j ≤ l, 0 < X j) : LadderMem C n a b (fun _ ↦ c) c (Ladder.ofFn X (fun _ ↦ 0) l) :=
  (LadderMem.const C n hab c (by rw [Real.norm_eq_abs, abs_of_nonneg hc])).ladder_congrL
    (Ladder.WF_ofFn (fun _ _ ↦ le_rfl) hX) (fun k ↦ by simp [Ladder.L_ofFn])

/-- The laddered size of a constant with zero weights is at most the constant. -/
theorem blHatS_const {X : ℕ → ℝ} {l : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    hatS c (Ladder.ofFn X (fun _ ↦ 0) l) ≤ c :=
  hatS_le le_rfl (by simp [Ladder.ampSum_ofFn, hc])

/-- The constant sequences of the first older family. -/
private def blCs1 (run : MasterRun) (C : CSeq) : Fin 5 → CSeq := ![C, run.nu, C.bell, C, C.bell]

/-- The sizes of the first older family. -/
def blSs1 (run : MasterRun) (l i : ℕ) : Fin 5 → ℝ :=
  ![1, 1, run.W.Cvth * run.s l, run.W.CW * run.sig i,
    (1 + run.eps) * run.W.Cvth * run.s (i + 1) + (1 + run.eps) * run.W.Cvth * run.s (i + 1)]

/-- The laddered sizes of the first older family. -/
def blTs1 (run : MasterRun) (l i : ℕ) : Fin 5 → ℝ := ![1, 1, run.T1 l l, run.TOm l i, run.T3 l i l]

/-- The weights of the first older family. -/
def blAs1 (run : MasterRun) (l i : ℕ) : Fin 5 → ℕ → ℝ :=
  ![fun _ ↦ 0, ampAt l 1, run.ampE1 l, run.ampE4 i, run.ampF3 i l]

/-- The product weights of the first older family. -/
def blAmpG1 (run : MasterRun) (l i j : ℕ) : ℝ :=
  ∑ s, (∏ s' ∈ Finset.univ.erase s, blTs1 run l i s') * blAs1 run l i s j

/-- The term `η sin ϑ_l Ω_i sin(θ_{i,l} + θ_{i,l-1})` is laddered by the product rule. -/
private theorem blProd1 {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i : ℕ}
    (hEta : LadderMem run.nu n (run.tA l) (run.t1 l) (blEta run l) 1
      (Ladder.ofFn run.X (ampAt l 1) l))
    (hSin : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.vartheta l t))
      (run.W.Cvth * run.s l) (Ladder.ofFn run.X (run.ampE1 l) l))
    (hOm : LadderMem C n (run.tA l) (run.t1 l) (run.Omega i) (run.W.CW * run.sig i)
      (Ladder.ofFn run.X (run.ampE4 i) l))
    (hSum : LadderMem C.bell n (run.tA l) (run.t1 l)
      (fun t ↦ Real.sin (run.theta i l t + run.theta i (l - 1) t))
      ((1 + run.eps) * run.W.Cvth * run.s (i + 1) + (1 + run.eps) * run.W.Cvth * run.s (i + 1))
      (Ladder.ofFn run.X (run.ampF3 i l) l)) :
    LadderMem (CSeq.convN (blCs1 run C)) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![(1 : ℝ), blEta run l t, Real.sin (run.vartheta l t), run.Omega i t,
        Real.sin (run.theta i l t + run.theta i (l - 1) t)] s)
      (∏ s : Fin 5, blSs1 run l i s) (Ladder.ofFn run.X (blAmpG1 run l i) l) := by
  have h1 := blMemConst C n hEta.lt zero_le_one (fun j (_ : j ≤ l) ↦ H.X_pos j)
  refine LadderMem.prod_ofFn (Cs := blCs1 run C)
    (fs := ![fun _ ↦ (1 : ℝ), blEta run l, fun t ↦ Real.sin (run.vartheta l t), run.Omega i,
      fun t ↦ Real.sin (run.theta i l t + run.theta i (l - 1) t)])
    (Ss := blSs1 run l i) (Ts := blTs1 run l i) (as := blAs1 run l i) ?_ (fun j _ ↦ H.X_pos j) ?_
  · intro s
    fin_cases s <;> simp only [blCs1, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, blSs1, blAs1,
        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> assumption
  · intro s
    fin_cases s <;>
      simp [blSs1, blTs1, blAs1, MasterRun.TOm, MasterRun.T1, MasterRun.T3,
        blHatS_one, blHatS_const]

/-- The constant sequences of the second older family. -/
private def blCs2 (run : MasterRun) (C : CSeq) (l : ℕ) : Fin 5 → CSeq :=
  ![C, run.nu, C, C.bell, C.compWith (blKtan (blTtop run l))]

/-- The sizes of the second older family. -/
@[expose] def blSs2 (run : MasterRun) (l i : ℕ) : Fin 5 → ℝ :=
  ![1 / 2, 1, run.W.CW * run.sig i,
    2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)), 2 * blSTop run l]

/-- The laddered sizes of the second older family. -/
@[expose] def blTs2 (run : MasterRun) (l i : ℕ) : Fin 5 → ℝ :=
  ![1 / 2, 1, run.TOm l i, run.T22 l i l,
    hatS (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l)]

/-- The weights of the second older family. -/
@[expose] def blAs2 (run : MasterRun) (l i : ℕ) : Fin 5 → ℕ → ℝ :=
  ![fun _ ↦ 0, ampAt l 1, run.ampE4 i, fun j ↦ 2 * run.ampE7theta i l j, blAmpTop run l]

/-- The product weights of the second older family. -/
@[expose] def blAmpG2 (run : MasterRun) (l i j : ℕ) : ℝ :=
  ∑ s, (∏ s' ∈ Finset.univ.erase s, blTs2 run l i s') * blAs2 run l i s j

/-- The term `(1/2) η Ω_i sin(2 θ_{i,l}) tan φ_l` is laddered by the product rule. -/
private theorem blProd2 {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i : ℕ}
    (hEta : LadderMem run.nu n (run.tA l) (run.t1 l) (blEta run l) 1
      (Ladder.ofFn run.X (ampAt l 1) l))
    (hOm : LadderMem C n (run.tA l) (run.t1 l) (run.Omega i) (run.W.CW * run.sig i)
      (Ladder.ofFn run.X (run.ampE4 i) l))
    (hTwo : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (2 * run.theta i l t))
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i l j) l))
    (hTan : LadderMem (C.compWith (blKtan (blTtop run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ Real.tan (run.phi l t)) (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l)) :
    LadderMem (CSeq.convN (blCs2 run C l)) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![(1 / 2 : ℝ), blEta run l t, run.Omega i t,
        Real.sin (2 * run.theta i l t),
        Real.tan (run.phi l t)] s)
      (∏ s : Fin 5, blSs2 run l i s) (Ladder.ofFn run.X (blAmpG2 run l i) l) := by
  have h1 := blMemConst C n hEta.lt (c := 1 / 2) (by norm_num) (fun j (_ : j ≤ l) ↦ H.X_pos j)
  refine LadderMem.prod_ofFn (Cs := blCs2 run C l)
    (fs := ![fun _ ↦ (1 / 2 : ℝ), blEta run l, run.Omega i, fun t ↦ Real.sin (2 * run.theta i l t),
      fun t ↦ Real.tan (run.phi l t)])
    (Ss := blSs2 run l i) (Ts := blTs2 run l i) (as := blAs2 run l i) ?_ (fun j _ ↦ H.X_pos j) ?_
  · intro s
    fin_cases s <;> simp only [blCs2, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_div,
        blSs2, blAs2, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | assumption | simpa using h1
  · intro s
    fin_cases s <;>
      simp [blSs2, blTs2, blAs2, MasterRun.TOm, MasterRun.T22, blHatS_one, blHatS_const]

/-- The constant sequences of the third older family. -/
private def blCs3 (run : MasterRun) (C : CSeq) (l : ℕ) : Fin 5 → CSeq :=
  ![C, run.nu, C, C.bell, C.compWith (blKtan (blTphi run l))]

/-- The sizes of the third older family. -/
@[expose] def blSs3 (run : MasterRun) (l i : ℕ) : Fin 5 → ℝ :=
  ![1 / 2, 1, run.W.CW * run.sig i, 2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)),
    2 * (run.eps * run.s l)]

/-- The laddered sizes of the third older family. -/
@[expose] def blTs3 (run : MasterRun) (l i : ℕ) : Fin 5 → ℝ :=
  ![1 / 2, 1, run.TOm l i, run.T22 l i (l - 1),
    hatS (2 * (run.eps * run.s l)) (Ladder.ofFn run.X (blAmpPhi run l) l)]

/-- The weights of the third older family. -/
@[expose] def blAs3 (run : MasterRun) (l i : ℕ) : Fin 5 → ℕ → ℝ :=
  ![fun _ ↦ 0, ampAt l 1, run.ampE4 i, fun j ↦ 2 * run.ampE7theta i (l - 1) j, blAmpPhi run l]

/-- The product weights of the third older family. -/
@[expose] def blAmpG3 (run : MasterRun) (l i j : ℕ) : ℝ :=
  ∑ s, (∏ s' ∈ Finset.univ.erase s, blTs3 run l i s') * blAs3 run l i s j

/-- The term `(1/2)(1 - η) Ω_i sin(2 θ_{i,l-1}) tan φ_{l-1}` is laddered by the product rule. -/
private theorem blProd3 {run : MasterRun} (H : run.Facts) {C : CSeq} {n l i : ℕ}
    (hEta : LadderMem run.nu n (run.tA l) (run.t1 l) (fun t ↦ 1 - blEta run l t) 1
      (Ladder.ofFn run.X (ampAt l 1) l))
    (hOm : LadderMem C n (run.tA l) (run.t1 l) (run.Omega i) (run.W.CW * run.sig i)
      (Ladder.ofFn run.X (run.ampE4 i) l))
    (hTwo : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (2 * run.theta i (l - 1) t))
      (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i (l - 1) j) l))
    (hTan : LadderMem (C.compWith (blKtan (blTphi run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ Real.tan (run.phi (l - 1) t)) (2 * (run.eps * run.s l))
      (Ladder.ofFn run.X (blAmpPhi run l) l)) :
    LadderMem (CSeq.convN (blCs3 run C l)) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![(1 / 2 : ℝ), 1 - blEta run l t, run.Omega i t,
        Real.sin (2 * run.theta i (l - 1) t), Real.tan (run.phi (l - 1) t)] s)
      (∏ s : Fin 5, blSs3 run l i s) (Ladder.ofFn run.X (blAmpG3 run l i) l) := by
  have h1 := blMemConst C n hEta.lt (c := 1 / 2) (by norm_num) (fun j (_ : j ≤ l) ↦ H.X_pos j)
  refine LadderMem.prod_ofFn (Cs := blCs3 run C l)
    (fs := ![fun _ ↦ (1 / 2 : ℝ), fun t ↦ 1 - blEta run l t, run.Omega i,
      fun t ↦ Real.sin (2 * run.theta i (l - 1) t), fun t ↦ Real.tan (run.phi (l - 1) t)])
    (Ss := blSs3 run l i) (Ts := blTs3 run l i) (as := blAs3 run l i) ?_ (fun j _ ↦ H.X_pos j) ?_
  · intro s
    fin_cases s <;> simp only [blCs3, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_div,
        blSs3, blAs3, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | assumption | simpa using h1
  · intro s
    fin_cases s <;>
      simp [blSs3, blTs3, blAs3, MasterRun.TOm, MasterRun.T22, blHatS_one, blHatS_const]

/-- The older layers `1 ≤ i ≤ l - 2`. -/
@[expose] def blIdx (l : ℕ) : Finset ℕ := Finset.Icc 1 (l - 2)

/-- The right side of the blend equation for `φ_{l-1}`: the top term and the three older families.
-/
def blVel (run : MasterRun) (l : ℕ) (t : ℝ) : ℝ :=
  -(∏ s : Fin 5, ![blEta run l t, run.Omega (l - 1) t, Real.sin (run.vartheta l t),
      (Real.cos (run.phi l t))⁻¹, Real.sin (run.phi (l - 1) t)] s) +
    (∑ i ∈ blIdx l, ∏ s : Fin 5,
      ![(1 : ℝ), blEta run l t, Real.sin (run.vartheta l t), run.Omega i t,
      Real.sin (run.theta i l t + run.theta i (l - 1) t)] s) -
    (∑ i ∈ blIdx l, ∏ s : Fin 5, ![(1 / 2 : ℝ), blEta run l t, run.Omega i t,
      Real.sin (2 * run.theta i l t), Real.tan (run.phi l t)] s) -
    (∑ i ∈ blIdx l, ∏ s : Fin 5, ![(1 / 2 : ℝ), 1 - blEta run l t, run.Omega i t,
      Real.sin (2 * run.theta i (l - 1) t), Real.tan (run.phi (l - 1) t)] s)

/-- The size of the blend velocity, the sum of the products of the sizes. -/
def blSV (run : MasterRun) (l : ℕ) : ℝ :=
  ∏ s : Fin 5, blSsTop run l s + ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs1 run l i s +
    ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs2 run l i s + ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs3 run l i s

/-- The weights of the blend velocity. -/
def blAmpV (run : MasterRun) (l j : ℕ) : ℝ :=
  blAmpGTop run l j + ∑ i ∈ blIdx l, blAmpG1 run l i j + ∑ i ∈ blIdx l, blAmpG2 run l i j +
    ∑ i ∈ blIdx l, blAmpG3 run l i j

/-- Constants composed with weights below `Kout` stay below the constants `B`. -/
private theorem blCompWith_le_B (run : MasterRun) (C : CSeq) {K : ℕ → ℝ} {n : ℕ}
    (hK : ∀ r, r ≤ n → K r ≤ MasterPhi.Kout run.phiEnv r) :
    MasterPhi.LeUpTo (C.compWith K) (MasterPhi.B run.phiEnv C) n :=
  ((MasterPhi.le_base_left run.nu C n).compWith K).trans fun i hi ↦
    (CSeq.compWith_mono _ fun r hr ↦ hK r (hr.trans hi)).trans
      (MasterPhi.compWith_base_le_B run.phiEnv C n i hi)

/-- The profile constants `ν` are below `B`. -/
private theorem blNu_le_B (run : MasterRun) (C : CSeq) (n : ℕ) :
    MasterPhi.LeUpTo run.nu (MasterPhi.B run.phiEnv C) n :=
  (MasterPhi.le_base_right run.nu C n).trans (MasterPhi.base_le_B run.phiEnv C n)

/-- The blend velocity is laddered on the blend with size `blSV` and weights `blAmpV`. -/
private theorem blVelMem {run : MasterRun} (H : run.Facts) {C : CSeq} {n l : ℕ}
    (hEta : LadderMem run.nu n (run.tA l) (run.t1 l) (blEta run l) 1
      (Ladder.ofFn run.X (ampAt l 1) l))
    (hEta' : LadderMem run.nu n (run.tA l) (run.t1 l) (fun t ↦ 1 - blEta run l t) 1
      (Ladder.ofFn run.X (ampAt l 1) l))
    (hOmTop : LadderMem C n (run.tA l) (run.t1 l) (run.Omega (l - 1)) (run.W.CW * run.sig (l - 1))
      (Ladder.ofFn run.X (run.ampE4 (l - 1)) l))
    (hOm : ∀ i ∈ blIdx l, LadderMem C n (run.tA l) (run.t1 l) (run.Omega i) (run.W.CW * run.sig i)
      (Ladder.ofFn run.X (run.ampE4 i) l))
    (hSin : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.vartheta l t))
      (run.W.Cvth * run.s l) (Ladder.ofFn run.X (run.ampE1 l) l))
    (hSec : LadderMem (C.compWith (blKsec (blTtop run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ (Real.cos (run.phi l t))⁻¹) 2 (Ladder.ofFn run.X (blAmpTop run l) l))
    (hSphi : LadderMem C.bell n (run.tA l) (run.t1 l) (fun t ↦ Real.sin (run.phi (l - 1) t))
      (run.eps * run.s l) (Ladder.ofFn run.X (blAmpPhi run l) l))
    (hSum : ∀ i ∈ blIdx l, LadderMem C.bell n (run.tA l) (run.t1 l)
      (fun t ↦ Real.sin (run.theta i l t + run.theta i (l - 1) t))
      ((1 + run.eps) * run.W.Cvth * run.s (i + 1) + (1 + run.eps) * run.W.Cvth * run.s (i + 1))
      (Ladder.ofFn run.X (run.ampF3 i l) l))
    (hTwoTop : ∀ i ∈ blIdx l, LadderMem C.bell n (run.tA l) (run.t1 l)
      (fun t ↦ Real.sin (2 * run.theta i l t)) (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i l j) l))
    (hTwoPrev : ∀ i ∈ blIdx l, LadderMem C.bell n (run.tA l) (run.t1 l)
      (fun t ↦ Real.sin (2 * run.theta i (l - 1) t))
        (2 * ((1 + run.eps) * run.W.Cvth * run.s (i + 1)))
      (Ladder.ofFn run.X (fun j ↦ 2 * run.ampE7theta i (l - 1) j) l))
    (hTanTop : LadderMem (C.compWith (blKtan (blTtop run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ Real.tan (run.phi l t)) (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l))
    (hTanPhi : LadderMem (C.compWith (blKtan (blTphi run l))) n (run.tA l) (run.t1 l)
      (fun t ↦ Real.tan (run.phi (l - 1) t)) (2 * (run.eps * run.s l))
      (Ladder.ofFn run.X (blAmpPhi run l) l))
    (hKsec : ∀ r, r ≤ n → blKsec (blTtop run l) r ≤ MasterPhi.Kout run.phiEnv r)
    (hKtanTop : ∀ r, r ≤ n → blKtan (blTtop run l) r ≤ MasterPhi.Kout run.phiEnv r)
    (hKtanPhi : ∀ r, r ≤ n → blKtan (blTphi run l) r ≤ MasterPhi.Kout run.phiEnv r) :
    LadderMem (MasterPhi.E run.phiEnv C) n (run.tA l) (run.t1 l) (blVel run l) (blSV run l)
      (Ladder.ofFn run.X (blAmpV run l) l) := by
  have hab : run.tA l < run.t1 l := hEta.lt
  have hBnu := blNu_le_B run C n
  have hBC := MasterPhi.le_B run.phiEnv C n
  have hBbell := MasterPhi.bell_le_B run.phiEnv C n
  have hE0 : MasterPhi.LeUpTo (CSeq.convN (blCsTop run C l)) (MasterPhi.E run.phiEnv C) n :=
    MasterPhi.convN5_ingredients_le_E run.phiEnv fun s ↦ by
      fin_cases s <;> simp only [blCsTop, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | exact hBnu | exact hBC | exact hBbell | exact blCompWith_le_B run C hKsec
  have hE1 : MasterPhi.LeUpTo (CSeq.convN (blCs1 run C)) (MasterPhi.E run.phiEnv C) n :=
    MasterPhi.convN5_ingredients_le_E run.phiEnv fun s ↦ by
      fin_cases s <;> simp only [blCs1, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
          first | exact hBnu | exact hBC | exact hBbell
  have hE2 : MasterPhi.LeUpTo (CSeq.convN (blCs2 run C l)) (MasterPhi.E run.phiEnv C) n :=
    MasterPhi.convN5_ingredients_le_E run.phiEnv fun s ↦ by
      fin_cases s <;> simp only [blCs2, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | exact hBnu | exact hBC | exact hBbell | exact blCompWith_le_B run C hKtanTop
  have hE3 : MasterPhi.LeUpTo (CSeq.convN (blCs3 run C l)) (MasterPhi.E run.phiEnv C) n :=
    MasterPhi.convN5_ingredients_le_E run.phiEnv fun s ↦ by
      fin_cases s <;> simp only [blCs3, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | exact hBnu | exact hBC | exact hBbell | exact blCompWith_le_B run C hKtanPhi
  have htop := (blProdTop H hEta hOmTop hSin hSec hSphi).const_mono fun k _ hk ↦ hE0 k hk
  have h1 : ∀ i ∈ blIdx l, LadderMem (MasterPhi.E run.phiEnv C) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![(1 : ℝ), blEta run l t, Real.sin (run.vartheta l t), run.Omega i t,
        Real.sin (run.theta i l t + run.theta i (l - 1) t)] s)
      (∏ s : Fin 5, blSs1 run l i s) (Ladder.ofFn run.X (blAmpG1 run l i) l) :=
    fun i hi ↦ (blProd1 H hEta hSin (hOm i hi) (hSum i hi)).const_mono fun k _ hk ↦ hE1 k hk
  have hs1 := (LadderMem.sum (Cmax := MasterPhi.E run.phiEnv C) hab h1
    (fun _ _ _ _ _ ↦ le_rfl)).ladder_congrL
      (Ladder.WF_ofFn (fun j hj ↦ Finset.sum_nonneg fun i hi ↦
        Ladder.ofFn_amp_nonneg (h1 i hi).wf hj)
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_lsum_ofFn _ _ _ _ _)
  have h2 : ∀ i ∈ blIdx l, LadderMem (MasterPhi.E run.phiEnv C) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![(1 / 2 : ℝ), blEta run l t, run.Omega i t,
        Real.sin (2 * run.theta i l t), Real.tan (run.phi l t)] s)
      (∏ s : Fin 5, blSs2 run l i s) (Ladder.ofFn run.X (blAmpG2 run l i) l) :=
    fun i hi ↦ (blProd2 H hEta (hOm i hi) (hTwoTop i hi) hTanTop).const_mono fun k _ hk ↦ hE2 k hk
  have hs2 := (LadderMem.sum (Cmax := MasterPhi.E run.phiEnv C) hab h2
    (fun _ _ _ _ _ ↦ le_rfl)).ladder_congrL
      (Ladder.WF_ofFn (fun j hj ↦ Finset.sum_nonneg fun i hi ↦
        Ladder.ofFn_amp_nonneg (h2 i hi).wf hj)
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_lsum_ofFn _ _ _ _ _)
  have h3 : ∀ i ∈ blIdx l, LadderMem (MasterPhi.E run.phiEnv C) n (run.tA l) (run.t1 l)
      (fun t ↦ ∏ s : Fin 5, ![(1 / 2 : ℝ), 1 - blEta run l t, run.Omega i t,
        Real.sin (2 * run.theta i (l - 1) t), Real.tan (run.phi (l - 1) t)] s)
      (∏ s : Fin 5, blSs3 run l i s) (Ladder.ofFn run.X (blAmpG3 run l i) l) :=
    fun i hi ↦ (blProd3 H hEta' (hOm i hi) (hTwoPrev i hi) hTanPhi).const_mono fun k _ hk ↦ hE3 k hk
  have hs3 := (LadderMem.sum (Cmax := MasterPhi.E run.phiEnv C) hab h3
    (fun _ _ _ _ _ ↦ le_rfl)).ladder_congrL
      (Ladder.WF_ofFn (fun j hj ↦ Finset.sum_nonneg fun i hi ↦
        Ladder.ofFn_amp_nonneg (h3 i hi).wf hj)
        (fun j _ ↦ H.X_pos j))
      (fun k ↦ Ladder.L_lsum_ofFn _ _ _ _ _)
  have hV := ((htop.neg.add_same hs1).sub_same hs2).sub_same hs3
  refine hV.ladder_congrL (Ladder.WF_ofFn (fun j hj ↦ ?_) (fun j _ ↦ H.X_pos j)) (fun k ↦ ?_)
  · exact add_nonneg (add_nonneg (add_nonneg (Ladder.ofFn_amp_nonneg htop.wf hj)
      (Ladder.ofFn_amp_nonneg hs1.wf hj)) (Ladder.ofFn_amp_nonneg hs2.wf hj))
      (Ladder.ofFn_amp_nonneg hs3.wf hj)
  · simp only [Ladder.L_append, Ladder.L_ofFn, blAmpV, add_mul, Finset.sum_add_distrib]

/-- `φ_{l-1}' = blVel` on the blend: the blend equation of the run facts (`blend_ode`), the equation
of Lemma 4.17 (vi), regrouped into the five-factor products. -/
theorem blOde {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    ∀ t ∈ Icc (run.tA l) (run.t1 l),
      HasDerivWithinAt (run.phi (l - 1)) (blVel run l t) (Icc (run.tA l) (run.t1 l)) t := by
  intro t ht
  refine (H.blend_ode l hl t ht).congr_deriv ?_
  unfold blVel blIdx blEta
  simp only [Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    Finset.mul_sum, Finset.sum_mul]
  exact congrArg₂ (fun x y : ℝ ↦ x - y) (congrArg₂ (fun x y : ℝ ↦ x - y)
    (congrArg₂ (fun x y : ℝ ↦ x + y) (by ring) (Finset.sum_congr rfl fun i _ ↦ by ring))
    (Finset.sum_congr rfl fun i _ ↦ by ring)) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- The closing inequality `r D_n ≤ Φ_E5` for constants below `E` and `r ≤ ρ`. -/
private theorem blClosing (env : MasterPhi.Env) {C D : CSeq} {n : ℕ}
    (hD : MasterPhi.LeUpTo D (MasterPhi.E env C) n)
    {r : ℝ} (hr : r ≤ MasterPhi.rho env) : r * D n ≤ MasterPhi.PhiE5 env n C := by
  unfold MasterPhi.PhiE5
  rw [MasterPhi.seq_coe]
  refine le_trans (mul_le_mul hr (hD n le_rfl) (D.nonneg n) (MasterPhi.rho_nonneg env)) ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (CSeq.nonneg _ _))
      (MasterPhi.rho_nonneg env)

/-- Integration of a laddered velocity with a ratio bound gives the ladder of `φ_{l-1}` at order
`n + 1`. -/
private theorem blIntegrateLe {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l)
    {CV : CSeq} {V : ℝ → ℝ} {SV : ℝ} {v : ℕ → ℝ}
    (hV : LadderMem CV n (run.tA l) (run.t1 l) V SV (Ladder.ofFn run.X v l))
    (hode : ∀ t ∈ Icc (run.tA l) (run.t1 l),
      HasDerivWithinAt (run.phi (l - 1)) (V t) (Icc (run.tA l) (run.t1 l)) t)
    (hCV : MasterPhi.LeUpTo CV (MasterPhi.E run.phiEnv C) n)
    {r : ℝ} (hr : r ≤ MasterPhi.rho run.phiEnv)
    (hratio : (SV + ∑ j ∈ Finset.range (l + 1), v j) / run.X l ≤ r * run.s l) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.tA l) (run.t1 l)
      (run.phi (l - 1)) (run.eps * run.s l) run.X (MasterRun.ampAt l (run.s l)) l := by
  -- `r` does not occur in the conclusion, so it may be replaced by `max r 0`.
  obtain ⟨r, hr0, hr, hratio⟩ : ∃ r' : ℝ, 0 ≤ r' ∧ r' ≤ MasterPhi.rho run.phiEnv ∧
      (SV + ∑ j ∈ Finset.range (l + 1), v j) / run.X l ≤ r' * run.s l :=
    ⟨max r 0, le_max_right _ _, max_le hr (MasterPhi.rho_nonneg _),
      hratio.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (H.s_nonneg l))⟩
  have hl1 : 1 ≤ l := by omega
  obtain ⟨-, -, hB3, -, -⟩ := hI .E5 l hl1
  have hlow : LadderMem C n (run.tA l) (run.t1 l) (run.phi (l - 1)) (run.eps * run.s l)
      (Ladder.ofFn run.X (MasterRun.ampAt l (run.s l)) l) :=
    (hB3 hl).ladderMem (H.tA_lt_t1 l (by omega)) (fun j _ ↦ MasterRun.ite_nonneg (H.s_nonneg l))
      (fun j _ ↦ H.X_pos j)
  have hbq : (SV + ∑ j ∈ Finset.range (l + 1), v j) / run.X l ≤
      r * MasterRun.ampAt l (run.s l) l := by
    unfold MasterRun.ampAt
    rw [ite_eq_left rfl]
    exact hratio
  have hX := hV.integrate_ofFn (Xf := run.phi (l - 1)) hode le_rfl (fun j _ ↦ H.X_pos j)
    (fun i j hij _ ↦ H.X_mono i j hij) hlow.size (fun j ↦ r * MasterRun.ampAt l (run.s l) j)
    (fun j _ ↦ mul_nonneg hr0 (MasterRun.ite_nonneg (H.s_nonneg l))) hbq (fun j hlj hjl ↦ by omega)
  refine IsLaddered.of_ladderMem (hlow.splice hX (rho := r) ?_ ?_ ?_)
  · rw [Ladder.L_ofFn_const_mul]
  · intro k _ hkn
    rw [stepSeq_apply_of_le _ _ hkn]
  · rw [stepSeq_apply_succ, CSeq.shift_apply, Nat.add_sub_cancel]
    exact le_trans (blClosing run.phiEnv hCV hr) (le_max_right _ _)

/-- `blIntegrateLe` with the blend velocity. -/
private theorem blIntegrate {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l)
    {V : ℝ → ℝ} {SV : ℝ} {v : ℕ → ℝ}
    (hV : LadderMem (MasterPhi.E run.phiEnv C) n (run.tA l) (run.t1 l) V SV (Ladder.ofFn run.X v l))
    (hode : ∀ t ∈ Icc (run.tA l) (run.t1 l),
      HasDerivWithinAt (run.phi (l - 1)) (V t) (Icc (run.tA l) (run.t1 l)) t)
    {r : ℝ} (hr : r ≤ MasterPhi.rho run.phiEnv)
    (hratio : (SV + ∑ j ∈ Finset.range (l + 1), v j) / run.X l ≤ r * run.s l) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.tA l) (run.t1 l)
      (run.phi (l - 1)) (run.eps * run.s l) run.X (MasterRun.ampAt l (run.s l)) l :=
  blIntegrateLe hI hl hV hode (MasterPhi.LeUpTo.refl _ _) hr hratio

/-- The step for `φ_{l-1}` from the blend equation and the ratio bound. -/
theorem blMainOf {run : MasterRun} {H : run.Facts} {C : CSeq} {n l : ℕ}
    (hI : RowsHold (run.rowSystem H) C n) (hl : 3 ≤ l)
    (hode : ∀ t ∈ Icc (run.tA l) (run.t1 l),
      HasDerivWithinAt (run.phi (l - 1)) (blVel run l t) (Icc (run.tA l) (run.t1 l)) t)
    (hratio : (blSV run l + ∑ j ∈ Finset.range (l + 1), blAmpV run l j) / run.X l ≤
      MasterPhi.rho run.phiEnv * run.s l) :
    IsLaddered (stepSeq C n (MasterPhi.Phi run.phiEnv .E5 n C)) (n + 1) (run.tA l) (run.t1 l)
      (run.phi (l - 1)) (run.eps * run.s l) run.X (ampAt l (run.s l)) l := by
  have hId : ∀ i ∈ blIdx l, 1 ≤ i ∧ i + 2 ≤ l := fun i hi ↦ by
    have h := Finset.mem_Icc.1 hi
    omega
  refine blIntegrate hI hl (blVelMem H (blMemEta (H := H) hl) (blMemOneSubEta (H := H) hl)
    (blMemOm hI hl (i := l - 1) (by omega) (by omega))
    (fun i hi ↦ blMemOm hI hl (hId i hi).1 (by have := (hId i hi).2; omega))
    (blMemSinVth hI hl) (blMemSecTop hI hl) (blMemSinPhi hI hl)
    (fun i hi ↦ blMemSinSum hI (hId i hi).1 (hId i hi).2)
    (fun i hi ↦ blMemSinTwoTop hI (hId i hi).1 (hId i hi).2)
    (fun i hi ↦ blMemSinTwoPrev hI (hId i hi).1 (hId i hi).2)
    (blMemTanTop hI hl) (blMemTanPhi hI hl)
    (fun r _ ↦ blKsec_le run (blTtop_nonneg run H l) (blSmallTop run H hl) r)
    (fun r _ ↦ blKtan_le run (blTtop_nonneg run H l) (blSmallTop run H hl) r)
    (fun r _ ↦ blKtan_le run (blTphi_nonneg run H l) (blSmallPhi run H hl) r))
    hode le_rfl hratio

/-- Summing the product weights `∑_s (∏_{s' ≠ s} T_{s'}) A_s` over a set where each `A_s` sums to at
most `T_s` gives at most `|ι| ∏ T`. -/
private theorem blSumProdErase_le {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → ℝ}
    {A : ι → ℕ → ℝ} {R : Finset ℕ} (hT : ∀ s, 0 ≤ T s) (hA : ∀ s, ∑ j ∈ R, A s j ≤ T s) :
    ∑ j ∈ R, ∑ s, (∏ s' ∈ Finset.univ.erase s, T s') * A s j ≤ ∑ _s : ι, ∏ s', T s' := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← Finset.mul_sum]
  calc (∏ s' ∈ Finset.univ.erase s, T s') * ∑ j ∈ R, A s j
      ≤ (∏ s' ∈ Finset.univ.erase s, T s') * T s :=
        mul_le_mul_of_nonneg_left (hA s) (Finset.prod_nonneg fun s' _ ↦ hT s')
    _ = ∏ s', T s' := Finset.prod_erase_mul _ _ (Finset.mem_univ s)

/-- The top numerator is at most `gauge^7 s_l X_l`. -/
theorem blRatioTop {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    ∏ s : Fin 5, blSsTop run l s + ∑ j ∈ Finset.range (l + 1), blAmpGTop run l j ≤
      MasterPhi.gauge run.phiEnv ^ 7 * (run.s l * run.X l) := by
  obtain ⟨hεg, h1g, hCWg, hCvg, -⟩ :
      run.eps ≤ MasterPhi.gauge run.phiEnv ∧ 1 + 2 * run.eps ≤ MasterPhi.gauge run.phiEnv ∧
        run.W.CW ≤ MasterPhi.gauge run.phiEnv ∧ run.W.Cvth ≤ MasterPhi.gauge run.phiEnv ∧
        TimeRegularity.cSharpTheta run.W ≤ MasterPhi.gauge run.phiEnv := blLetters run H
  set g := MasterPhi.gauge run.phiEnv
  have hg2 : 2 ≤ g := MasterPhi.two_le_gauge run.phiEnv
  have hg0 : 0 ≤ g := by linarith
  have he := H.eps_nonneg
  have he1 := H.eps_le_one
  have hs := H.s_nonneg l
  have hσ := (H.sig_pos (l - 1)).le
  have hX := (H.X_pos l).le
  have hCW := run.CW_nonneg H
  have hCv := run.Cvth_nonneg H
  have hsσ : run.s l * run.sig (l - 1) ≤ 2 * run.X l := by
    calc run.s l * run.sig (l - 1) ≤ (1 + 2 * run.eps) * run.Gam l := H.s_sig_le_Gam l (by omega)
      _ ≤ (1 + 2 * run.eps) * run.X l :=
        mul_le_mul_of_nonneg_left (H.Gam_le_X l (by omega)) (by linarith)
      _ ≤ 2 * run.X l :=
        mul_le_mul_of_nonneg_right (by linarith [MasterRun.Facts.eps_le_half run H]) hX
  have hTOm : run.TOm l (l - 1) ≤ run.sig (l - 1) * g := by
    refine hatS_le ?_ ?_
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hCWg hσ
    · rw [Ladder.ampSum_ofFn]
      exact (AffineCore.CovectorLogHighStageStatement.sum_ampE4_le run H (l - 1) l).trans
          ((mul_le_mul_of_nonneg_right h1g hσ).trans_eq (mul_comm _ _))
  have hT1 : run.T1 l l ≤ run.s l * g := by
    refine hatS_le ?_ ?_
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hCvg hs
    · rw [Ladder.ampSum_ofFn]
      exact (run.sum_ampE1_le H (by omega) l).trans (mul_le_mul_of_nonneg_left h1g hs)
  have hTopSum : (Ladder.ofFn run.X (blAmpTop run l) l).ampSum ≤ 2 := by
    have h := blSmallTop run H hl
    refine (le_hatS_right (blSTop run l) _).trans ?_
    change blTtop run l ≤ 2
    linarith
  have hT3 : hatS 2 (Ladder.ofFn run.X (blAmpTop run l) l) ≤ 2 := hatS_le le_rfl hTopSum
  have hPhiSum : (Ladder.ofFn run.X (blAmpPhi run l) l).ampSum = run.s l := by
    rw [Ladder.ampSum_ofFn]; exact AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt l
        (run.s l)
  have hT4 : blTphi run l ≤ run.s l := by
    refine hatS_le ?_ hPhiSum.le
    have := mul_le_mul_of_nonneg_right he1 hs
    rwa [one_mul] at this
  have hTOm0 := run.TOm_nonneg H l (l - 1)
  have hT10 := run.T1_nonneg H l l
  have hT30 : 0 ≤ hatS 2 (Ladder.ofFn run.X (blAmpTop run l) l) :=
    zero_le_two.trans (le_hatS_left _ _)
  have hT40 := blTphi_nonneg run H l
  have hPi : ∏ s', blTsTop run l s' ≤ 4 * g ^ 2 * (run.s l * run.X l) := by
    rw [Fin.prod_univ_five]
    simp only [blTsTop, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    calc 1 * run.TOm l (l - 1) * run.T1 l l *
          hatS 2 (Ladder.ofFn run.X (blAmpTop run l) l) * blTphi run l
        ≤ 1 * (run.sig (l - 1) * g) * (run.s l * g) * 2 * run.s l := by
          refine mul_le_mul (mul_le_mul (mul_le_mul (by rw [one_mul, one_mul]; exact hTOm) hT1 hT10
            (by positivity)) hT3 hT30 (by positivity)) hT4 hT40 (by positivity)
      _ = 2 * g ^ 2 * ((run.s l * run.sig (l - 1)) * run.s l) := by ring
      _ ≤ 2 * g ^ 2 * ((2 * run.X l) * run.s l) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsσ hs) (by positivity)
      _ = 4 * g ^ 2 * (run.s l * run.X l) := by ring
  have hS : ∏ s, blSsTop run l s ≤ 4 * g ^ 2 * (run.s l * run.X l) := by
    rw [Fin.prod_univ_five]
    simp only [blSsTop, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    calc 1 * (run.W.CW * run.sig (l - 1)) * (run.W.Cvth * run.s l) * 2 * (run.eps * run.s l)
        = 2 * (run.eps * (run.W.CW * run.W.Cvth)) *
          ((run.s l * run.sig (l - 1)) * run.s l) := by ring
      _ ≤ 2 * (1 * (g * g)) * ((2 * run.X l) * run.s l) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul he1 (mul_le_mul hCWg hCvg hCv hg0)
            (mul_nonneg hCW hCv) zero_le_one) zero_le_two) (mul_le_mul_of_nonneg_right hsσ hs)
            (by positivity) (by positivity)
      _ = 4 * g ^ 2 * (run.s l * run.X l) := by ring
  have hA : ∀ s, ∑ j ∈ Finset.range (l + 1), blAsTop run l s j ≤ blTsTop run l s := by
    have hA0 : ∑ j ∈ Finset.range (l + 1), ampAt l 1 j ≤ 1 :=
      (AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt l 1).le
    have hA1 : ∑ j ∈ Finset.range (l + 1), run.ampE4 (l - 1) j ≤ run.TOm l (l - 1) := by
      rw [← Ladder.ampSum_ofFn]; exact le_hatS_right _ _
    have hA2 : ∑ j ∈ Finset.range (l + 1), run.ampE1 l j ≤ run.T1 l l := by
      rw [← Ladder.ampSum_ofFn]; exact le_hatS_right _ _
    have hA3 : ∑ j ∈ Finset.range (l + 1), blAmpTop run l j ≤
        hatS 2 (Ladder.ofFn run.X (blAmpTop run l) l) := by
      rw [← Ladder.ampSum_ofFn]; exact le_hatS_right _ _
    have hA4 : ∑ j ∈ Finset.range (l + 1), blAmpPhi run l j ≤ blTphi run l := by
      rw [← Ladder.ampSum_ofFn]; exact le_hatS_right _ _
    intro s
    fin_cases s <;> simp only [blAsTop, Fin.zero_eta, Fin.isValue, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, blTsTop, Fin.mk_one, Matrix.cons_val_one,
        Fin.reduceFinMk, Matrix.cons_val] <;>
        first | exact hA0 | exact hA1 | exact hA2 | exact hA3 | exact hA4
  have hT : ∀ s, 0 ≤ blTsTop run l s := by
    intro s
    fin_cases s <;> simp only [blTsTop, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        zero_le_one, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;>
        first | exact hTOm0 | exact hT10 | exact hT30 | exact hT40
  have hsum : ∑ j ∈ Finset.range (l + 1), blAmpGTop run l j ≤ ∑ _s : Fin 5, ∏ s',
      blTsTop run l s' := by
    unfold blAmpGTop
    exact blSumProdErase_le hT hA
  rw [Fin.sum_univ_five] at hsum
  have hsX : 0 ≤ run.s l * run.X l := mul_nonneg hs hX
  have hB0 : 0 ≤ 4 * g ^ 2 * (run.s l * run.X l) := by positivity
  have hg5 : 4 * (2 * 2 * 2) ≤ g ^ 5 := by
    have h4 : (4 : ℝ) ≤ g ^ 2 := by nlinarith
    have h8 : (2 : ℝ) * 2 * 2 ≤ g ^ 3 := by nlinarith
    calc (4 : ℝ) * (2 * 2 * 2) ≤ g ^ 2 * g ^ 3 := mul_le_mul h4 h8 (by norm_num) (by positivity)
      _ = g ^ 5 := by ring
  have hfin : 4 * g ^ 2 * (run.s l * run.X l) * (2 * 2 * 2) ≤ g ^ 7 * (run.s l * run.X l) := by
    calc 4 * g ^ 2 * (run.s l * run.X l) * (2 * 2 * 2) =
          4 * (2 * 2 * 2) * g ^ 2 * (run.s l * run.X l) := by ring
      _ ≤ g ^ 5 * g ^ 2 * (run.s l * run.X l) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg5 (by positivity)) hsX
      _ = g ^ 7 * (run.s l * run.X l) := by ring
  linarith

/-- The numerator splits into the top term and the three older families. -/
private theorem blNumerator_eq (run : MasterRun) (l : ℕ) :
    blSV run l + ∑ j ∈ Finset.range (l + 1), blAmpV run l j =
      (∏ s : Fin 5, blSsTop run l s + ∑ j ∈ Finset.range (l + 1), blAmpGTop run l j) +
      (∑ i ∈ blIdx l, ∏ s : Fin 5, blSs1 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG1 run l i j) +
      (∑ i ∈ blIdx l, ∏ s : Fin 5, blSs2 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG2 run l i j) +
      (∑ i ∈ blIdx l, ∏ s : Fin 5, blSs3 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG3 run l i j) := by
  simp only [blSV, blAmpV, Finset.sum_add_distrib]
  ring

/-- The gauge is at least `4`. -/
theorem blFour_le_gauge (run : MasterRun) (H : run.Facts) : 4 ≤ MasterPhi.gauge run.phiEnv := by
  have hv : 1 < run.W.Cvth := H.hW.Cvth_gt
  have hz : 3 / 2 < run.W.zetaHi := H.hW.zetaHi_gt
  have g : 0 ≤ MasterPhi.gauge run.phiEnv - 2 - run.W.Cvth ^ 2 - run.W.zetaHi ^ 2 := by
    change 0 ≤ AffineCore.TimeRegularity.letterGauge run.W run.A run.P - 2 - run.W.Cvth ^ 2 -
        run.W.zetaHi ^ 2
    unfold AffineCore.TimeRegularity.letterGauge
    ring_nf
    positivity
  nlinarith [g, mul_pos (sub_pos.2 hv) (sub_pos.2 hv), mul_pos (sub_pos.2 hz) (sub_pos.2 hz)]

/-- `gauge^7 + 3 gauge^12 ε ≤ ρ`. -/
private theorem blGauge_budget (run : MasterRun) (H : run.Facts) :
    MasterPhi.gauge run.phiEnv ^ 7 + 3 * (MasterPhi.gauge run.phiEnv ^ 12 * run.eps) ≤
      MasterPhi.rho run.phiEnv := by
  set G := MasterPhi.gauge run.phiEnv
  have hG2 : 2 ≤ G := MasterPhi.two_le_gauge _
  have hG0 : 0 ≤ G := zero_le_two.trans hG2
  have hε8 : run.eps * G ^ 8 ≤ 1 := H.eps_gauge
  have h4 : 0 ≤ G ^ 4 := pow_nonneg hG0 4
  have h3 : (2 : ℝ) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ zero_le_two hG2 3
  have hA : 3 * (G ^ 12 * run.eps) ≤ 3 * G ^ 4 := by nlinarith
  have hB : G ^ 7 + 3 * G ^ 4 ≤ G ^ 8 := by
    have hC : 3 ≤ G ^ 3 * (G - 1) := by nlinarith
    have hE : G ^ 7 + 3 * G ^ 4 = G ^ 8 - G ^ 4 * (G ^ 3 * (G - 1) - 3) := by ring
    rw [hE]
    exact sub_le_self _ (mul_nonneg h4 (by linarith))
  change G ^ 7 + 3 * (G ^ 12 * run.eps) ≤ G ^ 8
  linarith

/-- The ratio bound `ρ s_l` from the bounds on the four numerator families. -/
theorem blRatioOf {run : MasterRun} (H : run.Facts) {l : ℕ}
    (hTop : ∏ s : Fin 5, blSsTop run l s + ∑ j ∈ Finset.range (l + 1), blAmpGTop run l j ≤
      MasterPhi.gauge run.phiEnv ^ 7 * (run.s l * run.X l))
    (hF1 : ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs1 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG1 run l i j ≤
      MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)))
    (hF2 : ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs2 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG2 run l i j ≤
      MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)))
    (hF3 : ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs3 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG3 run l i j ≤
      MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l))) :
    (blSV run l + ∑ j ∈ Finset.range (l + 1), blAmpV run l j) / run.X l ≤
      MasterPhi.rho run.phiEnv * run.s l := by
  rw [div_le_iff₀ (H.X_pos l), blNumerator_eq, mul_assoc]
  have hsX : 0 ≤ run.s l * run.X l := mul_nonneg (H.s_nonneg l) (H.X_pos l).le
  calc _ ≤ MasterPhi.gauge run.phiEnv ^ 7 * (run.s l * run.X l) +
        MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) +
        MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) +
        MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) :=
        add_le_add (add_le_add (add_le_add hTop hF1) hF2) hF3
    _ = (MasterPhi.gauge run.phiEnv ^ 7 + 3 * (MasterPhi.gauge run.phiEnv ^ 12 * run.eps)) *
        (run.s l * run.X l) := by ring
    _ ≤ MasterPhi.rho run.phiEnv * (run.s l * run.X l) :=
        mul_le_mul_of_nonneg_right (blGauge_budget run H) hsX

/-- `∑_{i ≤ l-2} σ_i s_{i+1} ≤ (1 + 2ε) ε X_l`. -/
theorem blStrainSum_le (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    ∑ i ∈ blIdx l, run.sig i * run.s (i + 1) ≤ (1 + 2 * run.eps) * (run.eps * run.X l) := by
  have h1 := H.sig_s_sum_le l hl
  have h2 := H.frak_s_le l hl
  have h3 := H.Gam_le_X l (by omega)
  have hε := H.eps_nonneg
  calc ∑ i ∈ blIdx l, run.sig i * run.s (i + 1) ≤
        (1 + 2 * run.eps) * (run.s (l - 1) * run.sig (l - 2)) := h1
    _ ≤ (1 + 2 * run.eps) * (run.eps * run.X l) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by linarith)
        exact mul_le_mul_of_nonneg_left h3 hε

/-- The first older family term is at most `10 T1 T_Ω T3`. -/
private theorem blFam1_le (run : MasterRun) (H : run.Facts) (l i : ℕ) :
    ∏ s : Fin 5, blSs1 run l i s + ∑ j ∈ Finset.range (l + 1), blAmpG1 run l i j ≤
      (5 + 5) * (run.T1 l l * run.TOm l i * run.T3 l i l) := by
  have hF : 0 ≤ (1 + run.eps) * run.W.Cvth * run.s (i + 1) :=
    mul_nonneg (mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (run.Cvth_nonneg H)) (H.s_nonneg _)
  have hS0 : ∀ s, 0 ≤ blSs1 run l i s := by
    intro s
    fin_cases s <;> simp only [blSs1, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, zero_le_one,
        Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, nonneg_add_self_iff] <;>
      first
        | exact mul_nonneg (run.Cvth_nonneg H) (H.s_nonneg _)
        | exact mul_nonneg (run.CW_nonneg H) (H.sig_pos _).le
        | nlinarith [hF]
  have hT : ∀ s, hatS (blSs1 run l i s) (Ladder.ofFn run.X (blAs1 run l i s) l) ≤
      blTs1 run l i s := by
    intro s
    fin_cases s <;>
      simp [blSs1, blTs1, blAs1, MasterRun.TOm, MasterRun.T1, MasterRun.T3,
        blHatS_one, blHatS_const]
  have hh := LadderMem.hatS_prod_ofFn_le (X := run.X) (l := l) hS0 hT
  have hcard : (Fintype.card (Fin 5) : ℝ) = 5 := by simp
  rw [hcard] at hh
  have hprod : ∏ s, blTs1 run l i s = run.T1 l l * run.TOm l i * run.T3 l i l := by
    simp [blTs1, Fin.prod_univ_five]
  have hP : ∏ s : Fin 5, blSs1 run l i s ≤ 5 * (run.T1 l l * run.TOm l i * run.T3 l i l) :=
    hprod ▸ (le_hatS_left _ _).trans hh
  have hA : ∑ j ∈ Finset.range (l + 1), blAmpG1 run l i j ≤
      5 * (run.T1 l l * run.TOm l i * run.T3 l i l) := by
    have := (le_hatS_right _ _).trans hh
    rw [Ladder.ampSum_ofFn, hprod] at this
    exact this
  linarith

/-- `T1 l l ≤ (C_ϑ + 1 + 2ε) s_l`. -/
private theorem blT1_le (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 1 ≤ l) :
    run.T1 l l ≤ (run.W.Cvth + (1 + 2 * run.eps)) * run.s l := by
  unfold MasterRun.T1
  refine hatS_le ?_ ?_
  · nlinarith [H.s_nonneg l, H.eps_nonneg]
  · rw [Ladder.ampSum_ofFn]
    have := run.sum_ampE1_le H hl l
    nlinarith [H.s_nonneg l, run.Cvth_nonneg H]

/-- `T3 l i l ≤ 2 (1 + 2ε)(C_ϑ + 2 cSharpTheta) s_{i+1}`. -/
private theorem blT3_le (run : MasterRun) (H : run.Facts) {l i : ℕ} (hi : 1 ≤ i) (hil : i + 2 ≤ l) :
    run.T3 l i l ≤ 2 * (1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W) *
      run.s (i + 1) := by
  unfold MasterRun.T3
  have hs := H.s_nonneg (i + 1)
  have hε := H.eps_nonneg
  have hc := run.cSharpTheta_nonneg H
  have hv := run.Cvth_nonneg H
  refine hatS_le ?_ ?_
  · nlinarith [mul_nonneg hc hs, mul_nonneg hε (mul_nonneg hc hs), mul_nonneg hε (mul_nonneg hv hs)]
  · rw [Ladder.ampSum_ofFn]
    have h1 := blSumAmpE7theta_le run H hi (q := l) (by omega) l
    have h2 := blSumAmpE7theta_le run H hi (q := l - 1) (by omega) l
    have : ∑ j ∈ Finset.range (l + 1), run.ampF3 i l j =
        ∑ j ∈ Finset.range (l + 1), run.ampE7theta i l j +
          ∑ j ∈ Finset.range (l + 1), run.ampE7theta i (l - 1) j := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [this]
    nlinarith [mul_nonneg hv hs, mul_nonneg hε (mul_nonneg hv hs)]

/-- The first older family numerator is at most `gauge^12 ε s_l X_l`. -/
theorem blRatioF1 {run : MasterRun} (H : run.Facts) {l : ℕ} (hl : 3 ≤ l) :
    ∑ i ∈ blIdx l, ∏ s : Fin 5, blSs1 run l i s +
        ∑ j ∈ Finset.range (l + 1), ∑ i ∈ blIdx l, blAmpG1 run l i j ≤
      MasterPhi.gauge run.phiEnv ^ 12 * (run.eps * (run.s l * run.X l)) := by
  obtain ⟨hεG, h1εG, hCWG, hCvG, hCsG⟩ := blLetters run H
  have hG4 := blFour_le_gauge run H
  set G := MasterPhi.gauge run.phiEnv
  have hε := H.eps_nonneg
  have hsl := H.s_nonneg l
  have hi : ∀ i ∈ blIdx l, ∏ s : Fin 5, blSs1 run l i s + ∑ j ∈ Finset.range (l + 1),
      blAmpG1 run l i j ≤
      (5 + 5) * ((G + G) * (G + G) * (2 * G * (G + 2 * G))) *
        (run.s l * (run.sig i * run.s (i + 1))) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ : 1 ≤ i ∧ i + 2 ≤ l := by have h := Finset.mem_Icc.1 hi; omega
    have hT1 := blT1_le run H (l := l) (by omega)
    have hTOm := AffineCore.AmplitudeLowStageStatement.V4_8_TOm_le run H l i
    have hT3 := blT3_le run H hi1 hi2
    have hTOm0 := run.TOm_nonneg H l i
    have hT30 := run.T3_nonneg H l i l
    have hσ := (H.sig_pos i).le
    have hs' := H.s_nonneg (i + 1)
    have hB1 : run.T1 l l ≤ (G + G) * run.s l :=
      hT1.trans (mul_le_mul_of_nonneg_right (by linarith) hsl)
    have hB2 : run.TOm l i ≤ (G + G) * run.sig i :=
      hTOm.trans (mul_le_mul_of_nonneg_right (by linarith) hσ)
    have hB3 : run.T3 l i l ≤ 2 * G * (G + 2 * G) * run.s (i + 1) :=
      hT3.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (by linarith) (by linarith)
          (by linarith [run.Cvth_nonneg H, run.cSharpTheta_nonneg H])
          (by linarith)) hs')
    refine (blFam1_le run H l i).trans ?_
    have hprod : run.T1 l l * run.TOm l i * run.T3 l i l ≤
        ((G + G) * run.s l) * ((G + G) * run.sig i) * (2 * G * (G + 2 * G) * run.s (i + 1)) :=
      mul_le_mul (mul_le_mul hB1 hB2 hTOm0 (by positivity)) hB3 hT30 (by positivity)
    nlinarith
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum hi).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hS := blStrainSum_le run H hl
  have hK : (5 + 5) * ((G + G) * (G + G) * (2 * G * (G + 2 * G))) =
      (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 := by ring
  rw [hK]
  have h7 : (4 : ℝ) ^ 7 ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG4 7
  have hX := (H.X_pos l).le
  calc (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 * (run.s l * ∑ i ∈ blIdx l, run.sig i * run.s (i + 1))
      ≤ (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 *
        (run.s l * ((1 + 2 * run.eps) * (run.eps * run.X l))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS hsl) (by positivity)
    _ ≤ (5 + 5) * (2 * 2 * (2 * 3)) * G ^ 4 * (run.s l * (G * (run.eps * run.X l))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h1εG (mul_nonneg hε hX)) hsl) (by positivity)
    _ = ((5 + 5) * (2 * 2 * (2 * 3)) * G ^ 5) * (run.eps * (run.s l * run.X l)) := by ring
    _ ≤ G ^ 12 * (run.eps * (run.s l * run.X l)) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hε (mul_nonneg hsl hX))
        have : G ^ 12 = G ^ 7 * G ^ 5 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) h7) (by positivity)

/-- `T22 l i k ≤ 2 (1 + 2ε)(C_ϑ + 2 cSharpTheta) s_{i+1}`. -/
theorem blT22_le (run : MasterRun) (H : run.Facts) {l i k : ℕ} (hi : 1 ≤ i) (hik : i < k) :
    run.T22 l i k ≤ 2 * (1 + 2 * run.eps) * (run.W.Cvth + 2 * TimeRegularity.cSharpTheta run.W) *
      run.s (i + 1) := by
  unfold MasterRun.T22
  have hs := H.s_nonneg (i + 1)
  have hε := H.eps_nonneg
  have hc := run.cSharpTheta_nonneg H
  have hv := run.Cvth_nonneg H
  refine hatS_le ?_ ?_
  · nlinarith [mul_nonneg hc hs, mul_nonneg hε (mul_nonneg hc hs), mul_nonneg hε (mul_nonneg hv hs)]
  · rw [Ladder.ampSum_ofFn, ← Finset.mul_sum]
    have h1 := blSumAmpE7theta_le run H hi hik l
    nlinarith [mul_nonneg hv hs, mul_nonneg hε (mul_nonneg hv hs)]

/-- The laddered size of `2 φ_l` is at most `(2 (ε + C_ϑ) + 2 + 2ε) s_l`. -/
theorem blTanTop_le (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 1 ≤ l) :
    hatS (2 * blSTop run l) (Ladder.ofFn run.X (blAmpTop run l) l) ≤
      (2 * (run.eps + run.W.Cvth) + (1 + (1 + 2 * run.eps))) * run.s l := by
  have hs := H.s_nonneg l
  have hε := H.eps_nonneg
  have hv := run.Cvth_nonneg H
  refine hatS_le ?_ ?_
  · unfold blSTop
    nlinarith
  · rw [Ladder.ampSum_ofFn]
    have : ∑ j ∈ Finset.range (l + 1), blAmpTop run l j =
        ∑ j ∈ Finset.range (l + 1), ampAt l (run.s l) j + ∑ j ∈ Finset.range (l + 1),
          run.ampE1 l j := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [this, AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt]
    have := run.sum_ampE1_le H hl l
    nlinarith

/-- The laddered size of `2 φ_{l-1}` is at most `(2ε + 1) s_l`. -/
theorem blTanPhi_le (run : MasterRun) (H : run.Facts) (l : ℕ) :
    hatS (2 * (run.eps * run.s l)) (Ladder.ofFn run.X (blAmpPhi run l) l) ≤
      (2 * run.eps + 1) * run.s l := by
  have hs := H.s_nonneg l
  have hε := H.eps_nonneg
  refine hatS_le ?_ ?_
  · nlinarith
  · rw [Ladder.ampSum_ofFn]
    change ∑ j ∈ Finset.range (l + 1), ampAt l (run.s l) j ≤ _
    rw [AffineCore.VorticitySmallnessStatement.V3_small_sum_ampAt]
    nlinarith

end TiltBlendStatement
end AffineCore
end
