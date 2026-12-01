/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Statement.TimeRegularity.Main
import AffineCore.Gauge.Statement.TimeRegularity.Table
public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import AffineCore.Gauge.Framework.Ladder.Basic
import AffineCore.Gauge.Framework.Ladder.MasterPhi
import AffineCore.Gauge.Construction.TimeRegularity.TransferWindows
import AffineCore.Gauge.Construction.TimeRegularity.TransferRows
public import AffineCore.Gauge.Construction.TimeRegularity.CovectorControl
import AffineCore.Gauge.Proofs.TimeRegularity.SteeringSums
import CAS.CEGA
import AffineCore.Gauge.Proofs.TimeRegularity.AllOrdersControl
import Mathlib.Algebra.Order.Ring.Star

/-!
# Items 1, 2, 4 and 5 of Proposition 4.20 from the ladder sums

The letter gauge dominates `C_W`, `ζ_hi` and `Ĉ_Ω` (`letters_le_letterGauge`), and
`|Ω̂_m| ≤ θ*_m` on the stage window and after the landing. The ladder sums `∑_j a_j X_j^b` of
Proposition 4.11 with the steering, E4 and E7A weights are bounded by steering sums and clock sums
(`ladderSum_steerWeight_le_crossSum`, `ladderSum_clockQuot_le_clockSum`,
`gradientAmplitudeWeight_mul_pow_le`). This gives the items for the stirring angle
(`stirringAngleControl_of_ladderBounds`), the vorticities (`vorticityControl_of_ladderBounds`) and
the gradient amplitudes (`gradientAmplitudeControl_of_ladderBounds`), and through the tilt controls
by `unitTwo` the item for the tilts (`tiltControl_of_ladderBounds`).
-/

public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

open AffineCore.StageAnalysis

namespace AffineCore.TimeRegularity

open SkeletonReadout Ladders TransferAux

namespace GaugeBoundsStatement

/-- The letter gauge is at least `2` and dominates `C_W`, `ζ_hi` and `Ĉ_Ω`. -/
private theorem letters_le_letterGauge (W : StageWindows) (A : Letters) (P : DesignParams) :
    2 ≤ TimeRegularity.letterGauge W A P ∧ W.CW ≤ TimeRegularity.letterGauge W A P ∧
    W.zetaHi ≤ TimeRegularity.letterGauge W A P ∧
      W.COmHat ≤ TimeRegularity.letterGauge W A P := by
  have h2 : 0 ≤ TimeRegularity.letterGauge W A P - 2 := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  have hCW : 0 ≤ TimeRegularity.letterGauge W A P - (1 + W.CW ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  have hz : 0 ≤ TimeRegularity.letterGauge W A P - (1 + W.zetaHi ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  have hO : 0 ≤ TimeRegularity.letterGauge W A P - (1 + W.COmHat ^ 2) := by
    unfold TimeRegularity.letterGauge; ring_nf; positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · linarith [MasterPhi.le_one_add_sq W.CW]
  · linarith [MasterPhi.le_one_add_sq W.zetaHi]
  · linarith [MasterPhi.le_one_add_sq W.COmHat]

/-- From `EpsSmall`: `ε G² ≤ 1/64`, `ε G ≤ 1/128` and `ε ≤ 1`. -/
private theorem eps_mul_letterGauge_sq_le {W : StageWindows} {A : Letters} {P : DesignParams}
    {ε : ℝ} (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) :
    ε * TimeRegularity.letterGauge W A P ^ 2 ≤ 1 / 64 ∧ ε * TimeRegularity.letterGauge W A P ≤
      1 / 128 ∧ ε ≤ 1 := by
  obtain ⟨hG2, -, -, -⟩ := letters_le_letterGauge W A P
  set G := TimeRegularity.letterGauge W A P
  have hG0 : 0 ≤ G := by linarith
  have h6 : (2 : ℝ) ^ 6 ≤ G ^ 6 := pow_le_pow_left₀ (by norm_num) hG2 6
  have h7 : (2 : ℝ) ^ 7 ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG2 7
  have h8 : (2 : ℝ) ^ 8 ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG2 8
  have hε := hE.1
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ε * G ^ 2 * 2 ^ 6 ≤ ε * G ^ 2 * G ^ 6 :=
      mul_le_mul_of_nonneg_left h6 (mul_nonneg hε (pow_nonneg hG0 2))
    nlinarith
  · have h1 : ε * G * 2 ^ 7 ≤ ε * G * G ^ 7 := mul_le_mul_of_nonneg_left h7 (mul_nonneg hε hG0)
    nlinarith
  · nlinarith

/-- `Ĉ_Ω > 0` for an admissible compatible design. -/
theorem COmHat_pos {W : StageWindows} {P : DesignParams} (hP : P.Admissible)
    (hC : P.Compatible W) :
    0 < W.COmHat := by
  have h1 := hC.COmHat_gt
  have h2 : P.cv1 ≤ max W.cv P.cv1 := le_max_right _ _
  have h3 : 0 < P.cv1 := by unfold DesignParams.cv1; linarith [hP.cLam_pos]
  linarith

/-- `Ĉ_Ω e^(G_hi + ε) ≤ C_Θ`. -/
private theorem COmHat_mul_exp_le_CTheta {W : StageWindows} {A : Letters}
    {P : DesignParams} {ε : ℝ}
    (hW : W.Valid) (hP : P.Admissible) (hC : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) :
    W.COmHat * Real.exp (W.Ghi + ε) ≤ W.CTheta := by
  obtain ⟨-, -, -, hO⟩ := letters_le_letterGauge W A P
  obtain ⟨-, hεG, hε1⟩ := eps_mul_letterGauge_sq_le hE
  have hOpos := COmHat_pos hP hC
  have hexp : Real.exp ε ≤ 1 + 2 * ε := by
    have h := Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_nonneg hE.1]; exact hε1)
    rw [abs_of_nonneg hE.1] at h
    have := (abs_le.1 h).2
    linarith
  have hkey : W.COmHat * Real.exp ε ≤ 1 + W.COmHat := by nlinarith
  calc W.COmHat * Real.exp (W.Ghi + ε) = (W.COmHat * Real.exp ε) * Real.exp W.Ghi := by cas
    _ ≤ (1 + W.COmHat) * Real.exp W.Ghi := mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ ≤ W.CTheta := hW.CTheta_gt.le

/-- `ε C_W C_Σ ≤ C_Θ`. -/
private theorem eps_mul_CW_mul_CSig_le_CTheta {W : StageWindows} {A : Letters}
    {P : DesignParams} {ε : ℝ}
    (hW : W.Valid) (hP : P.Admissible) (hC : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) :
    ε * W.CW * W.CSig ≤ W.CTheta := by
  obtain ⟨hG2, hCW, hz, -⟩ := letters_le_letterGauge W A P
  obtain ⟨hεG2, -, -⟩ := eps_mul_letterGauge_sq_le hE
  have hOpos := COmHat_pos hP hC
  have hz0 : 0 ≤ W.zetaHi := by linarith [hW.zetaHi_gt]
  have h1 : ε * W.CW * W.zetaHi ≤ ε * TimeRegularity.letterGauge W A P ^ 2 := by
    have := mul_le_mul hCW hz hz0 (by linarith)
    nlinarith [hE.1]
  have h2 : ε * W.CW * W.zetaHi ≤ 1 := by linarith
  unfold StageWindows.CSig
  calc ε * W.CW * (W.zetaHi * Real.exp W.Ghi) = (ε * W.CW * W.zetaHi) * Real.exp W.Ghi := by ring
    _ ≤ 1 * Real.exp W.Ghi := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ (1 + W.COmHat) * Real.exp W.Ghi :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ W.CTheta := hW.CTheta_gt.le

/-- On the stage window, `|Ω̂_m| ≤ θ*_m`. -/
theorem abs_OmegaHat_le_thetaStar_of_mem_Wwin {W : StageWindows} {A : Letters}
    {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hW : W.Valid) (hP : P.Admissible)
    (hC : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) (hS : ReadoutFacts W P ε N1 k S)
    {m : ℕ} (hm : 1 ≤ m)
    (hN : 0 < N P N1 m) {t : ℝ} (ht : t ∈ S.Wwin m) :
    |S.OmegaHat P N1 m t| ≤ thetaStar P N1 W.CTheta m := by
  have htI : t ∈ S.Iwin m := ⟨ht.1, lt_of_le_of_lt ht.2 (hS.tB_lt_Tstar hm)⟩
  have hσ : 0 < S.sigma (m - 1) := hS.sigma_pos _
  have hΩ := hS.omega_top hm ht
  have hΘ := (hS.theta_bound hm htI).1
  have hPamp : S.Pamp m t = |S.Theta m t| := by
    unfold SkeletonReadout.Pamp; exact (abs_of_neg (hS.theta_neg hm htI)).symm
  have hletters := COmHat_mul_exp_le_CTheta (A := A) hW hP hC hE
  have hOpos := COmHat_pos hP hC
  have hrpow : 0 ≤ N P N1 m ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hN.le _
  have h1 : |S.OmegaHat P N1 m t| = S.sigma (m - 1) * |S.Omega m t| / N P N1 m := by
    unfold SkeletonReadout.OmegaHat
    rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos hN]
  rw [h1, div_le_iff₀ hN]
  calc S.sigma (m - 1) * |S.Omega m t|
      ≤ S.sigma (m - 1) * (W.COmHat * N P N1 m * S.Pamp m t / S.sigma (m - 1)) :=
        mul_le_mul_of_nonneg_left hΩ hσ.le
    _ = W.COmHat * N P N1 m * S.Pamp m t := by field_simp
    _ ≤ W.COmHat * N P N1 m * (Real.exp (W.Ghi + ε) * N P N1 m ^ (-(7 / 8 : ℝ))) := by cas
    _ = (W.COmHat * Real.exp (W.Ghi + ε)) * N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m := by ring
    _ ≤ W.CTheta * N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hletters hrpow) hN.le
    _ = thetaStar P N1 W.CTheta m * N P N1 m := by unfold thetaStar thetaStarExp; ring

/-- After the landing, `|Ω̂_m| ≤ θ*_m`. -/
theorem abs_OmegaHat_le_thetaStar_after_landing {W : StageWindows} {A : Letters}
    {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hW : W.Valid) (hP : P.Admissible)
    (hC : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) (hε : 0 < ε)
    (hS : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m)
    (hN : 0 < N P N1 m) {t : ℝ} (ht : t ∈ Ico (S.tB m) S.Tstar) :
    |S.OmegaHat P N1 m t| ≤ thetaStar P N1 W.CTheta m := by
  have hσ1 : 0 < S.sigma (m - 1) := hS.sigma_pos _
  have hσ : 0 < S.sigma m := hS.sigma_pos _
  have hCW0 : 0 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
  obtain ⟨-, -, hε1⟩ := eps_mul_letterGauge_sq_le hE
  have hΩ : |S.Omega m t| ≤ W.CW * S.sigma m := by
    obtain ⟨hlo, hhi⟩ := hS.shear_after_birth hm ht
    refine abs_le.2 ⟨?_, hhi⟩
    have hεCW : ε ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have : ε * S.sigma m ≤ W.CW * S.sigma m := mul_le_mul_of_nonneg_right hεCW hσ.le
    linarith
  have hsep : S.sigma (m - 1) ≤ ε * S.sigma m := by
    have h := (hS.sigma_separation hm).1
    have : ε⁻¹ * S.sigma (m - 1) * ε ≤ S.sigma m * ε := mul_le_mul_of_nonneg_right h hε.le
    calc S.sigma (m - 1) = ε⁻¹ * S.sigma (m - 1) * ε := by field_simp
      _ ≤ S.sigma m * ε := this
      _ = ε * S.sigma m := by ring
  have hclock : S.sigma m ^ 2 ≤ W.CSig * N P N1 m ^ beta := (hS.clock_window hm).2
  have hletters := eps_mul_CW_mul_CSig_le_CTheta (A := A) hW hP hC hE
  have h1 : |S.OmegaHat P N1 m t| = S.sigma (m - 1) * |S.Omega m t| / N P N1 m := by
    unfold SkeletonReadout.OmegaHat
    rw [abs_div, abs_mul, abs_of_pos hσ1, abs_of_pos hN]
  rw [h1, div_le_iff₀ hN]
  have hNb : N P N1 m ^ beta = N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m := by
    rw [← Real.rpow_add_one hN.ne']; unfold beta; norm_num
  have hrpow : 0 ≤ N P N1 m ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hN.le _
  calc S.sigma (m - 1) * |S.Omega m t| ≤ (ε * S.sigma m) * (W.CW * S.sigma m) :=
        mul_le_mul hsep hΩ (abs_nonneg _) (by positivity)
    _ = ε * W.CW * S.sigma m ^ 2 := by ring
    _ ≤ ε * W.CW * (W.CSig * N P N1 m ^ beta) := mul_le_mul_of_nonneg_left hclock (by positivity)
    _ = (ε * W.CW * W.CSig) * N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m := by rw [hNb]; ring
    _ ≤ W.CTheta * N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hletters hrpow) hN.le
    _ = thetaStar P N1 W.CTheta m * N P N1 m := by unfold thetaStar thetaStarExp; ring

/-- `ε C_Σ ≤ C_Θ`. -/
private theorem eps_mul_CSig_le_CTheta {W : StageWindows} {A : Letters} {P : DesignParams} {ε : ℝ}
    (hW : W.Valid) (hP : P.Admissible) (hC : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) :
    ε * W.CSig ≤ W.CTheta := by
  obtain ⟨-, -, hz, -⟩ := letters_le_letterGauge W A P
  obtain ⟨-, hεG, -⟩ := eps_mul_letterGauge_sq_le hE
  have hOpos := COmHat_pos hP hC
  have h1 : ε * W.zetaHi ≤ 1 := by nlinarith [hE.1]
  unfold StageWindows.CSig
  calc ε * (W.zetaHi * Real.exp W.Ghi) = (ε * W.zetaHi) * Real.exp W.Ghi := by ring
    _ ≤ 1 * Real.exp W.Ghi := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ (1 + W.COmHat) * Real.exp W.Ghi :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ ≤ W.CTheta := hW.CTheta_gt.le

/-- The product of consecutive scales is at most `θ*_m` up to the factor allowed by the windows. -/
theorem sigma_mul_sigma_div_le_thetaStar {W : StageWindows} {A : Letters} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (hW : W.Valid) (hP : P.Admissible)
    (hC : P.Compatible W)
    (hE : 0 ≤ ε ∧ ε * TimeRegularity.letterGauge W A P ^ 8 ≤ 1) (hε : 0 < ε)
    (hS : ReadoutFacts W P ε N1 k S) {m : ℕ}
    (hm : 1 ≤ m) (hN : 0 < N P N1 m) :
    S.sigma (m - 1) * S.sigma m / N P N1 m ≤ thetaStar P N1 W.CTheta m := by
  have hσ : 0 < S.sigma m := hS.sigma_pos _
  have hsep : S.sigma (m - 1) ≤ ε * S.sigma m := by
    have h := (hS.sigma_separation hm).1
    have : ε⁻¹ * S.sigma (m - 1) * ε ≤ S.sigma m * ε := mul_le_mul_of_nonneg_right h hε.le
    calc S.sigma (m - 1) = ε⁻¹ * S.sigma (m - 1) * ε := by field_simp
      _ ≤ S.sigma m * ε := this
      _ = ε * S.sigma m := by ring
  have hclock : S.sigma m ^ 2 ≤ W.CSig * N P N1 m ^ beta := (hS.clock_window hm).2
  have hletters := eps_mul_CSig_le_CTheta (A := A) hW hP hC hE
  have hNb : N P N1 m ^ beta = N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m := by
    rw [← Real.rpow_add_one hN.ne']; unfold beta; norm_num
  have hrpow : 0 ≤ N P N1 m ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg hN.le _
  rw [div_le_iff₀ hN]
  calc S.sigma (m - 1) * S.sigma m ≤
        (ε * S.sigma m) * S.sigma m := mul_le_mul_of_nonneg_right hsep hσ.le
    _ = ε * S.sigma m ^ 2 := by ring
    _ ≤ ε * (W.CSig * N P N1 m ^ beta) := mul_le_mul_of_nonneg_left hclock hε.le
    _ = (ε * W.CSig) * N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m := by rw [hNb]; ring
    _ ≤ W.CTheta * N P N1 m ^ (-(7 / 8 : ℝ)) * N P N1 m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hletters hrpow) hN.le
    _ = thetaStar P N1 W.CTheta m * N P N1 m := by unfold thetaStar thetaStarExp; ring

open TransferAux

/-- The cross terms of the steering sum are nonnegative. -/
private theorem crossTerm_nonneg {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible) (b j : ℕ) :
    0 ≤ crossTerm (steerWeight P.cLam P.sStar (S.varpi P N1 k))
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b j := by
  unfold crossTerm
  split_ifs with hj
  · exact mul_nonneg (AllOrdersControl.main_steerWeight_nonneg hS hP _ hj)
        (pow_nonneg (AllOrdersControl.bao_rateX_pos hS _ hj).le b)
  · exact le_rfl

/-- The clock terms are nonnegative. -/
private theorem clockTerm_nonneg {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (i b j : ℕ) :
    0 ≤ clockTerm S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b j := by
  unfold clockTerm
  split_ifs with h
  · exact mul_nonneg (div_nonneg (hS.sigma_pos _).le (hS.sigma_pos _).le)
      (pow_nonneg (AllOrdersControl.bao_rateX_pos hS _ (by omega)).le b)
  · exact le_rfl

/-- The ladder sum with the steering weights is at most the steering sum. -/
private theorem ladderSum_steerWeight_le_crossSum {W : StageWindows} {P : DesignParams}
    {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible) (l b : ℕ)
    (hsum : CrossSummable (steerWeight P.cLam P.sStar (S.varpi P N1 k))
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b) :
    ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
        (fun j ↦ if 1 ≤ j then steerWeight P.cLam P.sStar (S.varpi P N1 k) j else 0) l b ≤
      crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b := by
  have heq : ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j ↦ if 1 ≤ j then steerWeight P.cLam P.sStar (S.varpi P N1 k) j else 0) l b =
      ∑ j ∈ Finset.range (l + 1), crossTerm (steerWeight P.cLam P.sStar (S.varpi P N1 k))
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b j := by
    unfold ladderSum crossTerm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : 1 ≤ j <;> simp [h]
  rw [heq, crossSum]
  exact hsum.sum_le_tsum _ fun j _ ↦ crossTerm_nonneg hS hP b j

/-- The ladder sum with the E4 weights is at most `σ_i` times the clock sum. -/
private theorem ladderSum_clockQuot_le_clockSum {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (i l b : ℕ)
    (hsum : ClockSummable S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b) :
    ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
        (fun j ↦ if i + 1 ≤ j then S.sigma i * clockQuot S.sigma i j else 0) l b ≤
      S.sigma i * clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b := by
  have heq : ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j ↦ if i + 1 ≤ j then S.sigma i * clockQuot S.sigma i j else 0) l b =
      S.sigma i * ∑ j ∈ Finset.range (l + 1), clockTerm S.sigma
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b j := by
    unfold ladderSum clockTerm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : i + 1 ≤ j <;> simp [h, mul_assoc]
  rw [heq, clockSum]
  exact mul_le_mul_of_nonneg_left
    (hsum.sum_le_tsum _ fun j _ ↦ clockTerm_nonneg hS i b j) (hS.sigma_pos i).le

/-- Item 1: the derivatives of the stirring angle of order `1 ≤ k ≤ Q_m` are at most
`C'_k c_Q^k Π_m^k` after `t_in(m)`. -/
theorem stirringAngleControl_of_ladderBounds (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ)
    (hI : LadderBounds W P B ε N1 k S C) (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible) (hC : MasterConstFamily C)
    (C' : ℕ → ℝ) (hC' : ∀ j, C j ≤ C' j) :
    ∀ m, 1 ≤ m → Pi1 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m := by
  intro m hm b hb hbQ t ht
  obtain ⟨l, hml, htW⟩ := transfer_locate hS hm ht
  have hl : 1 ≤ l := hm.trans hml
  obtain ⟨hsum, hΛ⟩ := h18a m hm b hb hbQ
  have hder := (transfer_row_E7psi hI (Q P m) hl).2.2 b hb hbQ t htW
  have hL := ladderSum_steerWeight_le_crossSum hS hP l b hsum
  have hY0 : 0 ≤ crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b :=
    tsum_nonneg fun j ↦ crossTerm_nonneg hS hP b j
  have hC0 : 0 ≤ C b := zero_le_one.trans (hC.1 b)
  rw [show Ico (S.tIn m) S.Tstar = S.Iwin m from rfl,
    ← transfer_deriv_window hS hm hml (transfer_psi_smooth hS hm) b htW]
  calc ‖iteratedDerivWithin b S.psi (S.Wwin l) t‖
      ≤ C b * ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
          (fun j ↦ if 1 ≤ j then steerWeight P.cLam P.sStar (S.varpi P N1 k) j else 0) l b := hder
    _ ≤ C b * (A.cQ ^ b * gaugePi P N1 m ^ b) := mul_le_mul_of_nonneg_left (hL.trans hΛ) hC0
    _ ≤ C' b * (A.cQ ^ b * gaugePi P N1 m ^ b) := mul_le_mul_of_nonneg_right (hC' b) (hY0.trans hΛ)
    _ = C' b * A.cQ ^ b * gaugePi P N1 m ^ b := by ring

/-- Item 4: the vorticities of the landed layers, from row E4 and the clock sums of Lemma 4.18 (b).
-/
theorem vorticityControl_of_ladderBounds (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ)
    (hI : LadderBounds W P B ε N1 k S C) (h18b : ∀ m, 1 ≤ m → ClockSums A P N1 k S m)
    (hS : ReadoutFacts W P ε N1 k S) (hC : MasterConstFamily C)
    (C' : ℕ → ℝ) (hC' : ∀ j, C j ≤ C' j) :
    ∀ m, 1 ≤ m → Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m := by
  intro m hm i hi him
  refine ⟨fun t ht ↦ ?_, fun b hb hbQ ↦ ?_⟩
  · obtain ⟨l, hml, htW⟩ := transfer_locate hS hm ht
    exact ((transfer_row_E4 hI (Q P m) (hm.trans hml)) i hi (by omega)).2.1 t htW
  · obtain ⟨hsum, hU⟩ := (h18b m hm).1 b hbQ i (by omega)
    refine ⟨hsum, fun t ht ↦ ?_⟩
    obtain ⟨l, hml, htW⟩ := transfer_locate hS hm ht
    have hl : 1 ≤ l := hm.trans hml
    have hder := ((transfer_row_E4 hI (Q P m) hl) i hi (by omega)).2.2 b hb hbQ t htW
    have hL := ladderSum_clockQuot_le_clockSum hS i l b hsum
    have hsig : 0 ≤ S.sigma i := (hS.sigma_pos i).le
    have hS0 : 0 ≤ clockSum S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b :=
      tsum_nonneg fun j ↦ clockTerm_nonneg hS i b j
    have hC0 : 0 ≤ C b := zero_le_one.trans (hC.1 b)
    have hC'0 : 0 ≤ C' b := hC0.trans (hC' b)
    rw [show Ico (S.tIn m) S.Tstar = S.Iwin m from rfl,
      ← transfer_deriv_window hS hm hml (transfer_Omega_smooth hS hi (by omega)) b htW]
    have h1 : ‖iteratedDerivWithin b (S.Omega i) (S.Wwin l) t‖ ≤
        C' b * S.sigma i * clockSum S.sigma
          (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b :=
      calc ‖iteratedDerivWithin b (S.Omega i) (S.Wwin l) t‖
          ≤ C b * ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
              (fun j ↦ if i + 1 ≤ j then S.sigma i * clockQuot S.sigma i j else 0) l b := hder
        _ ≤ C b * (S.sigma i * clockSum S.sigma
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b) :=
            mul_le_mul_of_nonneg_left hL hC0
        _ ≤ C' b * (S.sigma i * clockSum S.sigma
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b) :=
            mul_le_mul_of_nonneg_right (hC' b) (mul_nonneg hsig hS0)
        _ = _ := by ring
    exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hU (mul_nonneg hC'0 hsig))⟩

/-- The gradient amplitude is `A_i = N_i |ζ_i| P_i`. -/
private theorem Aamp_eq_mul_Pamp (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ)
    {i : ℕ} (hi : 1 ≤ i) :
    S.Aamp P N1 i = fun t ↦ N P N1 i * ‖S.zeta i t‖ * S.Pamp i t := by
  funext t; unfold SkeletonReadout.Aamp; rw [ite_eq_right (by omega)]

/-- `A_i` is smooth on the window. -/
private theorem contDiffOn_Aamp {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hW : W.Valid) {i m : ℕ} (hi : 1 ≤ i)
    (him : i ≤ m) : ContDiffOn ℝ ∞ (S.Aamp P N1 i) (S.Iwin m) := by
  rw [Aamp_eq_mul_Pamp S P N1 hi]
  have h0 : ∀ t ∈ S.Iwin m, S.zeta i t ≠ 0 := fun t ht h ↦ by
    have := (hS.zeta_window hi (transfer_Iwin_subset_Iwin hS hi him ht)).1
    rw [h, norm_zero] at this
    exact absurd this (not_le.2 hW.zetaLo_pos)
  have hPamp : ContDiffOn ℝ ∞ (S.Pamp i) (S.Iwin m) := (transfer_Theta_smooth hS hi him).neg
  exact (contDiffOn_const.mul ((transfer_zeta_smooth hS hi him).norm ℝ h0)).mul hPamp

/-- The constants `3 cSharpA C_j` of item 5. -/
def gradientAmplitudeItemConst (W : StageWindows) (C : ℕ → ℝ) : ℕ → ℝ := fun j ↦ 3 * cSharpA W * C j

/-- `C_j ≤ F5_j` when `cSharpA ≥ 1`. -/
private theorem le_gradientAmplitudeItemConst {W : StageWindows} {C : ℕ → ℝ} (hA1 : 1 ≤ cSharpA W)
    (hC : MasterConstFamily C) (j : ℕ) :
    C j ≤ gradientAmplitudeItemConst W C j := by
  unfold gradientAmplitudeItemConst
  have := hC.1 j
  nlinarith

/-- The ladder sum of the E7A weights is bounded through the clock sums. -/
private theorem gradientAmplitudeWeight_mul_pow_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hA1 : 1 ≤ cSharpA W)
    {i b : ℕ} (hi : 1 ≤ i) (hb : 1 ≤ b) (j : ℕ) :
    (if i ≤ j then
        cSharpA W * S.sigma i ^ 2 *
          ((if 2 ≤ i then S.Gam P N1 k i / rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j *
              clockQuot S.sigma (i - 1) j else 0) +
            S.sigma (i - 1) / S.sigma i * clockQuotPlus S.sigma i j)
      else 0) * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j ^ b ≤
      cSharpA W * S.sigma i ^ 2 *
        (S.Gam P N1 k i * clockTerm S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
            (i - 1) (b - 1) j +
          S.sigma (i - 1) / S.sigma i *
            ((if j = i then rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i ^ b else 0) +
              clockTerm S.sigma (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) i b j)) := by
  set X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) with hX
  have hcA : 0 ≤ cSharpA W := zero_le_one.trans hA1
  have hσ2 : 0 ≤ S.sigma i ^ 2 := sq_nonneg _
  have hG : 0 ≤ S.Gam P N1 k i := (hS.Gam_pos hi).le
  have hrat : 0 ≤ S.sigma (i - 1) / S.sigma i := div_nonneg (hS.sigma_pos _).le (hS.sigma_pos _).le
  have hct : ∀ i' b', 0 ≤ clockTerm S.sigma X i' b' j := fun i' b' ↦ by
    rw [hX]; exact clockTerm_nonneg hS i' b' j
  by_cases hij : i ≤ j
  · have hj : 1 ≤ j := hi.trans hij
    have hXj : 0 < X j := by rw [hX]; exact AllOrdersControl.bao_rateX_pos hS _ hj
    rw [ite_eq_left hij]
    have h1 : (if 2 ≤ i then S.Gam P N1 k i / X j * clockQuot S.sigma (i - 1) j else 0) * X j ^ b ≤
        S.Gam P N1 k i * clockTerm S.sigma X (i - 1) (b - 1) j := by
      have hct' : clockTerm S.sigma X (i - 1) (b - 1) j =
          clockQuot S.sigma (i - 1) j * X j ^ (b - 1) := by
        unfold clockTerm; rw [ite_eq_left (by omega)]
      rw [hct']
      split_ifs with h2
      · have : X j ^ b = X j * X j ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
        rw [this]; field_simp; exact le_rfl
      · rw [zero_mul]
        exact mul_nonneg hG (mul_nonneg (div_nonneg (hS.sigma_pos _).le (hS.sigma_pos _).le)
            (pow_nonneg hXj.le _))
    have h2 : clockQuotPlus S.sigma i j * X j ^ b =
        (if j = i then X i ^ b else 0) + clockTerm S.sigma X i b j := by
      unfold clockQuotPlus clockTerm
      by_cases hji : j = i
      · subst hji; simp
      · rw [ite_eq_right hji, ite_eq_right hji, ite_eq_left (by omega), zero_add]
    calc cSharpA W * S.sigma i ^ 2 *
          ((if 2 ≤ i then S.Gam P N1 k i / X j * clockQuot S.sigma (i - 1) j else 0) +
            S.sigma (i - 1) / S.sigma i * clockQuotPlus S.sigma i j) * X j ^ b
        = cSharpA W * S.sigma i ^ 2 *
          ((if 2 ≤ i then S.Gam P N1 k i / X j * clockQuot S.sigma (i - 1) j else 0) * X j ^ b +
            S.sigma (i - 1) / S.sigma i * (clockQuotPlus S.sigma i j * X j ^ b)) := by ring
      _ ≤ cSharpA W * S.sigma i ^ 2 *
          (S.Gam P N1 k i * clockTerm S.sigma X (i - 1) (b - 1) j +
            S.sigma (i - 1) / S.sigma i *
              ((if j = i then X i ^ b else 0) + clockTerm S.sigma X i b j)) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (mul_nonneg hcA hσ2)
  · rw [ite_eq_right hij, zero_mul]
    refine mul_nonneg (mul_nonneg hcA hσ2)
        (add_nonneg (mul_nonneg hG (hct _ _)) (mul_nonneg hrat (add_nonneg ?_ (hct _ _))))
    split_ifs with hji
    · exact absurd (hji ▸ le_rfl) hij
    · exact le_rfl

/-- Item 5: the gradient amplitudes of the landed layers, from row E7A. -/
theorem gradientAmplitudeControl_of_ladderBounds (W : StageWindows) (A : Letters) (P : DesignParams)
    (B : ProfileBounds)
    (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ)
    (hI : LadderBounds W P B ε N1 k S C) (h18b : ∀ m, 1 ≤ m → ClockSums A P N1 k S m)
    (hS : ReadoutFacts W P ε N1 k S) (hW : W.Valid) (hA : A.Valid) (hOrd : A.Order W P ε)
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (hC : MasterConstFamily C)
    (hGamPi : ∀ m i : ℕ, 1 ≤ i → i + 1 ≤ m → S.Gam P N1 k i ≤ gaugePi P N1 m)
    (hXPi : ∀ m i : ℕ, 1 ≤ i → i + 1 ≤ m →
      rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) i ≤ gaugePi P N1 m)
    (C' : ℕ → ℝ) (hC' : ∀ j, gradientAmplitudeItemConst W C j ≤ C' j) :
    ∀ m, 1 ≤ m → Pi5 W A ε C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
      (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar (S.Aamp P N1) m := by
  intro m hm i hi him
  set X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) with hX
  have hA1 : 1 ≤ cSharpA W := by unfold cSharpA; linarith [hW.zetaHi_gt]
  have hcQ1 : 1 ≤ A.cQ := le_trans (by norm_num) hOrd.cQ_ge_two
  have hcU0 : 0 ≤ A.cUnit := hA.cUnit_pos.le
  refine ⟨fun t ht ↦ ?_, fun b hb hbQ ↦ ?_⟩
  · obtain ⟨l, hml, htW⟩ := transfer_locate hS hm ht
    have := ((transfer_row_E7A hI (Q P m) (hm.trans hml)) i hi (by omega)).2.1 t htW
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  · obtain ⟨hsum1, hU1⟩ := (h18b m hm).1 (b - 1) (by omega) (i - 1) (by omega)
    obtain ⟨hsum2, hU2⟩ := (h18b m hm).1 b hbQ i (by omega)
    refine ⟨hsum1, hsum2, fun t ht ↦ ?_⟩
    obtain ⟨l, hml, htW⟩ := transfer_locate hS hm ht
    have hl : 1 ≤ l := hm.trans hml
    have hil : i ≤ l := by omega
    have hder := ((transfer_row_E7A hI (Q P m) hl) i hi (by omega)).2.2 b hb hbQ t htW
    have hσ2 : 0 ≤ S.sigma i ^ 2 := sq_nonneg _
    have hcA : 0 ≤ cSharpA W := zero_le_one.trans hA1
    have hG : 0 ≤ S.Gam P N1 k i := (hS.Gam_pos hi).le
    have hrat0 : 0 ≤ S.sigma (i - 1) / S.sigma i :=
      div_nonneg (hS.sigma_pos _).le (hS.sigma_pos _).le
    have hXi : 0 ≤ X i := by rw [hX]; exact (AllOrdersControl.bao_rateX_pos hS _ hi).le
    have hS1 : 0 ≤ clockSum S.sigma X (i - 1) (b - 1) := tsum_nonneg fun j ↦ by
      rw [hX]; exact clockTerm_nonneg hS _ _ j
    have hS2 : 0 ≤ clockSum S.sigma X i b := tsum_nonneg fun j ↦ by
      rw [hX]; exact clockTerm_nonneg hS _ _ j
    have hC0 : 0 ≤ C b := zero_le_one.trans (hC.1 b)
    have hCC' : C b ≤ C' b := (le_gradientAmplitudeItemConst hA1 hC b).trans (hC' b)
    set Br := S.Gam P N1 k i * clockSum S.sigma X (i - 1) (b - 1) +
        S.sigma (i - 1) / S.sigma i * (X i ^ b + clockSum S.sigma X i b) with hBr
    have hBr0 : 0 ≤ Br :=
      add_nonneg (mul_nonneg hG hS1) (mul_nonneg hrat0 (add_nonneg (pow_nonneg hXi b) hS2))
    have hL : ladderSum X (fun j ↦ if i ≤ j then cSharpA W * S.sigma i ^ 2 *
          ((if 2 ≤ i then S.Gam P N1 k i / X j * clockQuot S.sigma (i - 1) j else 0) +
            S.sigma (i - 1) / S.sigma i * clockQuotPlus S.sigma i j) else 0) l b ≤
        cSharpA W * S.sigma i ^ 2 * Br := by
      unfold ladderSum
      calc ∑ j ∈ Finset.range (l + 1), (if i ≤ j then cSharpA W * S.sigma i ^ 2 *
              ((if 2 ≤ i then S.Gam P N1 k i / X j * clockQuot S.sigma (i - 1) j else 0) +
                S.sigma (i - 1) / S.sigma i * clockQuotPlus S.sigma i j) else 0) * X j ^ b
          ≤ ∑ j ∈ Finset.range (l + 1), cSharpA W * S.sigma i ^ 2 *
              (S.Gam P N1 k i * clockTerm S.sigma X (i - 1) (b - 1) j +
                S.sigma (i - 1) / S.sigma i *
                  ((if j = i then X i ^ b else 0) + clockTerm S.sigma X i b j)) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [hX]; exact gradientAmplitudeWeight_mul_pow_le hS hA1 hi hb j
        _ = cSharpA W * S.sigma i ^ 2 *
              (S.Gam P N1 k i * ∑ j ∈ Finset.range (l + 1), clockTerm S.sigma X (i - 1) (b - 1) j +
                S.sigma (i - 1) / S.sigma i *
                  (∑ j ∈ Finset.range (l + 1), (if j = i then X i ^ b else 0) +
                    ∑ j ∈ Finset.range (l + 1), clockTerm S.sigma X i b j)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                Finset.sum_add_distrib]
        _ ≤ cSharpA W * S.sigma i ^ 2 * Br := by
            rw [hBr, Finset.sum_ite_eq' (Finset.range (l + 1)) i,
                ite_eq_left (Finset.mem_range.2 (by omega))]
            refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hG)
              (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hrat0)) (mul_nonneg hcA hσ2)
            · exact hsum1.sum_le_tsum _ fun j _ ↦ by
               rw [hX]; exact clockTerm_nonneg hS _ _ j
            · exact hsum2.sum_le_tsum _ fun j _ ↦ by
               rw [hX]; exact clockTerm_nonneg hS _ _ j
    rw [show Ico (S.tIn m) S.Tstar = S.Iwin m from rfl,
      ← transfer_deriv_window hS hm hml (contDiffOn_Aamp hS hW hi (by omega)) b htW]
    have hmain : ‖iteratedDerivWithin b (S.Aamp P N1 i) (S.Wwin l) t‖ ≤
        C b * (cSharpA W * S.sigma i ^ 2 * Br) :=
      hder.trans (mul_le_mul_of_nonneg_left hL hC0)
    have hABr : 0 ≤ cSharpA W * S.sigma i ^ 2 * Br := mul_nonneg (mul_nonneg hcA hσ2) hBr0
    refine ⟨?_, hmain.trans ?_⟩
    · calc ‖iteratedDerivWithin b (S.Aamp P N1 i) (S.Wwin l) t‖ ≤
            C b * (cSharpA W * S.sigma i ^ 2 * Br) := hmain
        _ ≤ C' b * (cSharpA W * S.sigma i ^ 2 * Br) := mul_le_mul_of_nonneg_right hCC' hABr
        _ = cSharpA W * C' b * S.sigma i ^ 2 * Br := by ring
    have hPi0 : 0 ≤ gaugePi P N1 m := hG.trans (hGamPi m i hi him)
    have hU0 : 0 ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m b :=
      mul_nonneg (add_nonneg hcU0 (pow_nonneg (zero_le_one.trans hcQ1) b)) (pow_nonneg hPi0 b)
    have hrat1 : S.sigma (i - 1) / S.sigma i ≤ 1 := by
      rw [div_le_one (hS.sigma_pos i)]
      have h := (hS.sigma_separation hi).1
      have hε1 : 1 ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε.1, by linarith [hε.2]⟩
      nlinarith [(hS.sigma_pos (i - 1)).le]
    have hT1 : S.Gam P N1 k i * clockSum S.sigma X (i - 1) (b - 1) ≤
        unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
      calc S.Gam P N1 k i * clockSum S.sigma X (i - 1) (b - 1)
          ≤ gaugePi P N1 m * unitTwo A.cUnit A.cQ (gaugePi P N1) m (b - 1) :=
            mul_le_mul (hGamPi m i hi him) hU1 hS1 hPi0
        _ = (A.cUnit + A.cQ ^ (b - 1)) * gaugePi P N1 m ^ b := by
            unfold unitTwo; rw [mul_comm, mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]
        _ ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
            unfold unitTwo
            exact mul_le_mul_of_nonneg_right
                (add_le_add le_rfl (pow_le_pow_right₀ hcQ1 (Nat.sub_le b 1)))
              (pow_nonneg hPi0 b)
    have hT2 : X i ^ b ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
      calc X i ^ b ≤ gaugePi P N1 m ^ b := pow_le_pow_left₀ hXi
            (by rw [hX]; exact hXPi m i hi him) b
        _ = 1 * gaugePi P N1 m ^ b := (one_mul _).symm
        _ ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
            unfold unitTwo
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hPi0 b)
            linarith [one_le_pow₀ (M₀ := ℝ) hcQ1 (n := b)]
    have hBr3 : Br ≤ 3 * unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
      have : S.sigma (i - 1) / S.sigma i * (X i ^ b + clockSum S.sigma X i b) ≤
          1 * (unitTwo A.cUnit A.cQ (gaugePi P N1) m b + unitTwo A.cUnit A.cQ (gaugePi P N1) m b) :=
        mul_le_mul hrat1 (add_le_add hT2 hU2) (add_nonneg (pow_nonneg hXi b) hS2) zero_le_one
      rw [hBr]; linarith
    calc C b * (cSharpA W * S.sigma i ^ 2 * Br)
        ≤ C b * (cSharpA W * S.sigma i ^ 2 * (3 * unitTwo A.cUnit A.cQ (gaugePi P N1) m b)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr3 (mul_nonneg hcA hσ2)) hC0
      _ = gradientAmplitudeItemConst W C b *
          (S.sigma i ^ 2 * unitTwo A.cUnit A.cQ (gaugePi P N1) m b) := by
          unfold gradientAmplitudeItemConst; ring
      _ ≤ C' b * (S.sigma i ^ 2 * unitTwo A.cUnit A.cQ (gaugePi P N1) m b) :=
          mul_le_mul_of_nonneg_right (hC' b) (mul_nonneg hσ2 hU0)
      _ = C' b * S.sigma i ^ 2 * unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by ring

/-- The ladder sum of zero weights is zero. -/
private theorem ladderSum_zero (X : ℕ → ℝ) (l b : ℕ) :
    ladderSum X (fun _ ↦ 0) l b = 0 := by
  unfold ladderSum; simp

/-- The ladder sum of a single weight `a` at stage `i ≤ l` is `a X_i^b`. -/
private theorem ladderSum_ite_eq (X : ℕ → ℝ) (a : ℝ) {l i : ℕ} (hil : i ≤ l) (b : ℕ) :
    ladderSum X (fun j ↦ if j = i then a else 0) l b = a * X i ^ b := by
  unfold ladderSum
  rw [show (∑ j ∈ Finset.range (l + 1), (if j = i then a else 0) * X j ^ b) =
      ∑ j ∈ Finset.range (l + 1), (if j = i then a * X i ^ b else 0) from
    Finset.sum_congr rfl fun j _ ↦ by by_cases h : j = i <;> simp [h]]
  rw [Finset.sum_ite_eq' (Finset.range (l + 1)) i, ite_eq_left (Finset.mem_range.2 (by omega))]

/-- In growth the previous tilt and all its derivatives vanish. -/
private theorem tiltControl_growth {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ContDiffOn ℝ ∞ (S.tilt (l - 1)) (Icc (S.tIn l) (S.tA l)) ∧
      (∀ t ∈ Icc (S.tIn l) (S.tA l), S.tilt (l - 1) t = 0) ∧
        ∀ b : ℕ, 1 ≤ b → b ≤ n → ∀ t ∈ Icc (S.tIn l) (S.tA l),
          iteratedDerivWithin b (S.tilt (l - 1)) (Icc (S.tIn l) (S.tA l)) t = 0 := by
  obtain ⟨hsm, hsz, hder⟩ := (transfer_row_E5 hI n hl).1
  refine ⟨hsm, fun t ht ↦ ?_, fun b hb hbn t ht ↦ ?_⟩
  · have := hsz t ht
    exact norm_le_zero_iff.1 this
  · have := hder b hb hbn t ht
    rw [ladderSum_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this

/-- In the blend the derivatives of the previous tilt are controlled by row E5. -/
private theorem tiltControl_blend {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ContDiffOn ℝ ∞ (S.tilt (l - 1)) (Icc (S.tA l) (S.tOne l)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ n → ∀ t ∈ Icc (S.tA l) (S.tOne l),
        ‖iteratedDerivWithin b (S.tilt (l - 1)) (Icc (S.tA l) (S.tOne l)) t‖ ≤
          C b * ((if 3 ≤ l then S.sTilt P N1 k l else 0) *
            rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ^ b) := by
  obtain ⟨-, h2, h3, -⟩ := transfer_row_E5 hI n hl
  by_cases h3l : 3 ≤ l
  · obtain ⟨hsm, -, hder⟩ := h3 h3l
    refine ⟨hsm, fun b hb hbn t ht ↦ ?_⟩
    rw [ite_eq_left h3l, ← ladderSum_ite_eq _ _ le_rfl]
    exact hder b hb hbn t ht
  · obtain ⟨hsm, -, hder⟩ := h2 (by omega)
    refine ⟨hsm, fun b hb hbn t ht ↦ ?_⟩
    rw [ite_eq_right h3l, zero_mul,
        ← ladderSum_zero (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) l b]
    exact hder b hb hbn t ht

/-- In the steer the derivatives of the current tilt are controlled by row E5. -/
private theorem tiltControl_steer {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ}
    (hI : LadderBounds W P B ε N1 k S C) (n : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    ContDiffOn ℝ ∞ (S.tilt l) (Icc (S.tOne l) (S.tB l)) ∧
      ∀ b : ℕ, 1 ≤ b → b ≤ n → ∀ t ∈ Icc (S.tOne l) (S.tB l),
        ‖iteratedDerivWithin b (S.tilt l) (Icc (S.tOne l) (S.tB l)) t‖ ≤
          C b * ((if l = 1 then P.sStar else steerWeight P.cLam P.sStar (S.varpi P N1 k) l) *
            rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ^ b) := by
  obtain ⟨-, -, -, h4, h5⟩ := transfer_row_E5 hI n hl
  by_cases h1 : l = 1
  · obtain ⟨hsm, -, hder⟩ := h5 h1
    refine ⟨hsm, fun b hb hbn t ht ↦ ?_⟩
    subst h1
    rw [ite_eq_left rfl, ← ladderSum_ite_eq _ _ le_rfl]
    exact hder b hb hbn t ht
  · obtain ⟨hsm, -, hder⟩ := h4 (by omega)
    refine ⟨hsm, fun b hb hbn t ht ↦ ?_⟩
    rw [ite_eq_right h1, ← ladderSum_ite_eq _ _ le_rfl]
    exact hder b hb hbn t ht

/-- The steering term `ϖ_l X_l^b` is at most `unitTwo`. -/
private theorem steerWeight_mul_rateX_pow_le_unitTwo {W : StageWindows} {A : Letters}
    {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (hA : A.Valid) {m : ℕ} (h18a : SteeringSumBound A P N1 k S m) {l : ℕ} (hl : 1 ≤ l)
    {b : ℕ} (hb : 1 ≤ b)
    (hbQ : b ≤ Q P m) :
    steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
      (SkeletonReadout.Lam P N1 k) l ^ b ≤
      unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
  obtain ⟨hsum, hΛ⟩ := h18a b hb hbQ
  have h0 := fun j ↦ crossTerm_nonneg hS hP b j
  calc steerWeight P.cLam P.sStar (S.varpi P N1 k) l * rateX (S.Gam P N1 k)
        (SkeletonReadout.Lam P N1 k) l ^ b
      = crossTerm (steerWeight P.cLam P.sStar (S.varpi P N1 k))
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b l := by
        unfold crossTerm; rw [ite_eq_left hl]
    _ ≤ crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
        (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) b :=
        hsum.le_tsum l fun j _ ↦ h0 j
    _ ≤ A.cQ ^ b * gaugePi P N1 m ^ b := hΛ
    _ ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m b := by
        unfold unitTwo
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.cUnit_pos.le)
          (pow_nonneg (TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1 m) b)

/-- `unitTwo` is nonnegative. -/
private theorem unitTwo_nonneg {A : Letters} (hA : A.Valid) (P : DesignParams)
    (N1 : ℝ) (m b : ℕ) :
    0 ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) m b :=
  mul_nonneg (add_nonneg hA.cUnit_pos.le (pow_nonneg hA.cQ_pos.le b))
    (pow_nonneg (TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1 m) b)

/-- The tilt control on growth and blend together, bounded by `unitTwo`. -/
private theorem tiltControl_growthBlend_unitTwo {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (hA : A.Valid) (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hsLam : ∀ j : ℕ, 2 ≤ j → S.sTilt P N1 k j ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j)
    {m l : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) (h2l : 2 ≤ l) :
    ∀ j : ℕ, 1 ≤ j → j ≤ Q P m → ∀ t ∈ Icc (S.tIn l) (S.tOne l),
      ‖iteratedDerivWithin j (S.tilt (l - 1)) (S.Iwin (l - 1)) t‖ ≤
        C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
  intro j hj hjQ t ht
  have hl : 1 ≤ l := hm.trans hml
  have hC0 : 0 ≤ C j := zero_le_one.trans (hC.1 j)
  have hU0 := unitTwo_nonneg hA P N1 m j
  have hsm : ContDiffOn ℝ ∞ (S.tilt (l - 1)) (S.Iwin (l - 1)) :=
    transfer_tilt_smooth hS le_rfl (by omega)
  have hWI : S.Wwin l ⊆ S.Iwin (l - 1) := transfer_Wwin_subset_Iwin hS (by omega) (by omega)
  have hA_lt := hS.tIn_lt_tA hl
  have hB_lt := hS.tA_lt_tOne hl
  have hO_lt := hS.tOne_lt_tB hl
  rcases le_total t (S.tA l) with htA | htA
  · have htG : t ∈ Icc (S.tIn l) (S.tA l) := ⟨ht.1, htA⟩
    have hsub : Icc (S.tIn l) (S.tA l) ⊆ S.Iwin (l - 1) :=
      fun u hu ↦ hWI ⟨hu.1, hu.2.trans (hB_lt.le.trans hO_lt.le)⟩
    rw [← transfer_deriv_Icc hA_lt hsub hsm j htG,
        (tiltControl_growth hI (Q P m) hl).2.2 j hj hjQ t htG,
      norm_zero]
    exact mul_nonneg hC0 hU0
  · have htB : t ∈ Icc (S.tA l) (S.tOne l) := ⟨htA, ht.2⟩
    have hsub : Icc (S.tA l) (S.tOne l) ⊆ S.Iwin (l - 1) :=
      fun u hu ↦ hWI ⟨hA_lt.le.trans hu.1, hu.2.trans hO_lt.le⟩
    rw [← transfer_deriv_Icc hB_lt hsub hsm j htB]
    refine ((tiltControl_blend hI (Q P m) hl).2 j hj hjQ t htB).trans
        (mul_le_mul_of_nonneg_left ?_ hC0)
    split_ifs with h3
    · have hX0 : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ^ j :=
        pow_nonneg (AllOrdersControl.bao_rateX_pos hS _ hl).le j
      exact (mul_le_mul_of_nonneg_right (hsLam l (by omega)) hX0).trans
        (steerWeight_mul_rateX_pow_le_unitTwo hS hP hA (h18a m hm) hl hj hjQ)
    · rw [zero_mul]; exact hU0

/-- The tilt control on the steer, uniform in the stage, bounded by `unitTwo`. -/
private theorem tiltControl_steer_unitTwo {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (hA : A.Valid) (hcU1 : 1 ≤ A.cUnit) (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hX1 : rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 ≤ gaugePi P N1 1)
    {m l : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) :
    ∀ j : ℕ, 1 ≤ j → j ≤ Q P m → ∀ t ∈ Icc (S.tOne l) (S.tB l),
      ‖iteratedDerivWithin j (S.tilt l) (S.Iwin l) t‖ ≤
        C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
  intro j hj hjQ t ht
  have hl : 1 ≤ l := hm.trans hml
  have hC0 : 0 ≤ C j := zero_le_one.trans (hC.1 j)
  have hsm : ContDiffOn ℝ ∞ (S.tilt l) (S.Iwin l) := transfer_tilt_smooth hS le_rfl hl
  have hsub : Icc (S.tOne l) (S.tB l) ⊆ S.Iwin l := fun u hu ↦
    transfer_Wwin_subset_Iwin hS hl le_rfl
      ⟨((hS.tIn_lt_tA hl).trans (hS.tA_lt_tOne hl)).le.trans hu.1, hu.2⟩
  rw [← transfer_deriv_Icc (hS.tOne_lt_tB hl) hsub hsm j ht]
  refine ((tiltControl_steer hI (Q P m) hl).2 j hj hjQ t ht).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
  have hX0 : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l :=
    (AllOrdersControl.bao_rateX_pos hS _ hl).le
  split_ifs with h1
  · subst h1
    have hm1 : m = 1 := le_antisymm hml hm
    subst hm1
    calc P.sStar * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 ^ j
        ≤ 1 * gaugePi P N1 1 ^ j :=
          mul_le_mul hP.sStar_lt_one.le (pow_le_pow_left₀ hX0 hX1 j) (pow_nonneg hX0 j) zero_le_one
      _ ≤ unitTwo A.cUnit A.cQ (gaugePi P N1) 1 j := by
          unfold unitTwo
          refine mul_le_mul_of_nonneg_right ?_
              (pow_nonneg (TimeRegularity.SteeringSumsStatement.gaugePi_nonneg P N1 1) j)
          linarith [pow_nonneg hA.cQ_pos.le j]
  · exact steerWeight_mul_rateX_pow_le_unitTwo hS hP hA (h18a m hm) hl hj hjQ

/-- The gaps `ϑ_q` are controlled by `unitTwo`. -/
private theorem angleGapControl_unitTwo {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S) (hP : P.Admissible)
    (hA : A.Valid) (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hsLam : ∀ j : ℕ, 2 ≤ j → S.sTilt P N1 k j ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j)
    {m : ℕ} (hm : 2 ≤ m) :
    ∀ j : ℕ, 1 ≤ j → j ≤ Q P m → ∀ t ∈ S.Wwin m,
      ‖iteratedDerivWithin j (S.vartheta m) (S.Wwin m) t‖ ≤
        C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j := by
  intro j hj hjQ t ht
  have hm1 : 1 ≤ m := by omega
  have hC0 : 0 ≤ C j := zero_le_one.trans (hC.1 j)
  have hrow := ((transfer_row_E1 hI (Q P m) hm1) m hm le_rfl).2.2 j hj hjQ t ht
  have hone : clockQuot S.sigma (m - 1) m = 1 := by
    unfold clockQuot; exact div_self (hS.sigma_pos _).ne'
  have hlad : ladderSum (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k))
      (fun j' ↦ if m ≤ j' then S.sTilt P N1 k m * clockQuot S.sigma (m - 1) j' else 0) m j =
      S.sTilt P N1 k m * rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ^ j := by
    unfold ladderSum
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j' hj' ↦ ?_]
    · simp [hone]
    · have h' : ¬ m ≤ j' := by have := Finset.mem_range.1 hj'; omega
      simp [h']
  rw [hlad] at hrow
  refine hrow.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have hX0 : 0 ≤ rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) m ^ j :=
    pow_nonneg (AllOrdersControl.bao_rateX_pos hS _ hm1).le j
  exact (mul_le_mul_of_nonneg_right (hsLam m hm) hX0).trans
    (steerWeight_mul_rateX_pow_le_unitTwo hS hP hA (h18a m hm1) hm1 hj hjQ)

/-- `ŝ_{c,j} ≤ 1` when the tilt sizes are at most `1` and `σ` increases. -/
private theorem sHat_le_one {s sig : ℕ → ℝ} {c j : ℕ} (hc : 1 ≤ c) (hj : 2 ≤ j)
    (hs1 : ∀ i, 1 ≤ i → s i ≤ 1) (hsig : ∀ i, 0 < sig i) (hmono : Monotone sig) :
    sHat s sig c j ≤ 1 := by
  unfold sHat clockQuot
  have hq : sig (min j c - 1) / sig (j - 1) ≤ 1 := by
    rw [div_le_one (hsig _)]
    exact hmono (by omega)
  calc s (min j c) * (sig (min j c - 1) / sig (j - 1)) ≤ 1 * 1 :=
        mul_le_mul (hs1 _ (by omega)) hq (div_nonneg (hsig _).le (hsig _).le) zero_le_one
    _ = 1 := one_mul 1

/-- `ŝ_{c,j} ≤ λ_j` from the bounds of `s` and of the clock quotient by `λ`. -/
private theorem sHat_le_lam {s sig lam : ℕ → ℝ} {c j : ℕ} (hc : 1 ≤ c)
    (hs1 : ∀ i, 1 ≤ i → s i ≤ 1) (hsig : ∀ i, 0 < sig i)
    (hsl : j ≤ c → s j ≤ lam j) (hkl : c + 1 ≤ j → clockQuot sig (c - 1) j ≤ lam j) :
    sHat s sig c j ≤ lam j := by
  unfold sHat
  rcases Nat.lt_or_ge c j with h | h
  · rw [Nat.min_eq_right h.le]
    calc s c * clockQuot sig (c - 1) j ≤ 1 * clockQuot sig (c - 1) j :=
          mul_le_mul_of_nonneg_right (hs1 c hc)
            (by unfold clockQuot; exact div_nonneg (hsig _).le (hsig _).le)
      _ ≤ lam j := by rw [one_mul]; exact hkl (by omega)
  · rw [Nat.min_eq_left h]
    unfold clockQuot
    rw [div_self (hsig _).ne', mul_one]
    exact hsl h

/-- The angles `θ_{i,m}` are controlled by `unitTwo`. -/
private theorem pairAngleControl_unitTwo {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S)
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (hP : P.Admissible)
    (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma) (hCL : ∀ M, SchedClockLaw W P N1 S.sigma M)
    (hcU1 : 1 ≤ A.cUnit) (hcT0 : 0 ≤ cSharpTheta W)
    {m l p c κ : ℕ} (hm : 1 ≤ m) (hml : m ≤ l) (hpc : p < c) (hcl : c ≤ l) (hκ : 1 ≤ κ)
    (hκQ : κ ≤ Q P m)
    {t : ℝ} (ht : t ∈ S.Wwin l) :
    ‖iteratedDerivWithin κ (S.thetaPair p c) (S.Wwin l) t‖ ≤
      C κ * (cSharpTheta W * unitTwo A.cUnit A.cQ (gaugePi P N1) m κ) := by
  set X := rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)
  set lam := steerWeight P.cLam P.sStar (S.varpi P N1 k)
  set s := S.sTilt P N1 k with hs_def
  have hl : 1 ≤ l := hm.trans hml
  have hc1 : 1 ≤ c := by omega
  have hrow := transfer_row_E7theta hI (Q P m) hl p c hpc hcl
  have hder := hrow.2.2 κ hκ hκQ t ht
  refine hder.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hC.1 κ)))
  have hXpos : ∀ j, 1 ≤ j → 0 < X j := fun j hj ↦ mul_pos (hS.Lam_pos hj) (hS.Gam_pos hj)
  have hsig : ∀ i, 0 < S.sigma i := fun i ↦ hS.sigma_pos i
  have hmono : Monotone S.sigma := by
    refine monotone_nat_of_le_succ fun i ↦ ?_
    have h := (hS.sigma_separation (Nat.succ_pos i)).1
    rw [Nat.succ_sub_one] at h
    have hinv : (1 : ℝ) ≤ ε⁻¹ := one_le_inv_iff₀.2 ⟨hε.1, by linarith [hε.2]⟩
    calc S.sigma i = 1 * S.sigma i := (one_mul _).symm
      _ ≤ ε⁻¹ * S.sigma i := mul_le_mul_of_nonneg_right hinv (hsig i).le
      _ ≤ S.sigma (i + 1) := h
  have hs1 : ∀ i, 1 ≤ i → s i ≤ 1 := by
    intro i hi
    rcases Nat.lt_or_ge i 2 with h | h
    · obtain rfl : i = 1 := by omega
      simp only [hs_def, SkeletonReadout.sTilt, stageTilt, ite_eq_left (le_refl 1)]
      exact hP.sStar_lt_one.le
    · have := ((hSF i (hCL _)).2.2.1).1 i h le_rfl
      exact this.2.1.trans (by norm_num)
  have hslam : ∀ j, 2 ≤ j → s j ≤ lam j := fun j hj ↦
    (((hSF j (hCL _)).2.2.2.2.2.2.2.2.1).1 j hj le_rfl).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hkap : ∀ q j, q + 2 ≤ j → clockQuot S.sigma q j ≤ lam j := by
    intro q j hqj
    have h13 := ((hSF j (hCL _)).2.2.2.2.2.2.2.2.2.2.2.2.1) j (by omega) le_rfl
    have h2 : clockQuot S.sigma q j ≤ 1 / 2 * lam j := h13.2 q hqj
    have h0 : 0 ≤ lam j := by
      have h11 := ((hSF j (hCL _)).2.2.2.2.2.2.2.2.2.2.1).2.1 j (by omega) le_rfl
      exact h11.1.le
    linarith
  have hterm : ∀ j, j ≤ l →
      (if max (p + 1) 2 ≤ j then cSharpTheta W * sHat s S.sigma c j else 0) * X j ^ κ ≤
        cSharpTheta W * ((if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0) + crossTerm lam X κ j) := by
    intro j hjl
    by_cases hj : max (p + 1) 2 ≤ j
    · rw [ite_eq_left hj]
      have hj2 : 2 ≤ j := le_trans (le_max_right _ _) hj
      have hXk : 0 ≤ X j ^ κ := pow_nonneg (hXpos j (by omega)).le _
      have hct : crossTerm lam X κ j = lam j * X j ^ κ := by
        unfold crossTerm; rw [ite_eq_left (by omega)]
      rcases Nat.lt_or_ge j (m + 2) with hnear | _
      · rw [ite_eq_left ⟨by omega, by omega⟩, hct]
        have h1 : sHat s S.sigma c j ≤ 1 := sHat_le_one hc1 hj2 hs1 hsig hmono
        have hlam0 : 0 ≤ lam j * X j ^ κ :=
          mul_nonneg ((((hSF j (hCL _)).2.2.2.2.2.2.2.2.2.2.1).2.1 j hj2 le_rfl).1.le) hXk
        calc cSharpTheta W * sHat s S.sigma c j * X j ^ κ ≤ cSharpTheta W * 1 * X j ^ κ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hcT0) hXk
          _ ≤ cSharpTheta W * (X j ^ κ + lam j * X j ^ κ) := by nlinarith
      · have h2 : sHat s S.sigma c j ≤ lam j :=
          sHat_le_lam hc1 hs1 hsig (fun _ ↦ hslam j hj2)
            (fun hcj ↦ hkap (c - 1) j (by omega))
        have hnear0 : 0 ≤ (if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0) := by positivity
        rw [hct]
        calc cSharpTheta W * sHat s S.sigma c j * X j ^ κ ≤ cSharpTheta W * lam j * X j ^ κ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hcT0) hXk
          _ ≤ cSharpTheta W * ((if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0) + lam j * X j ^ κ) := by
              nlinarith
    · rw [ite_eq_right hj, zero_mul]
      refine mul_nonneg hcT0 (add_nonneg ?_ ?_)
      · split_ifs
        · exact pow_nonneg (hXpos j (by omega)).le _
        · exact le_rfl
      · unfold crossTerm; split_ifs with h1
        · exact mul_nonneg ((by
            rcases Nat.lt_or_ge j 2 with h | h
            · obtain rfl : j = 1 := by omega
              exact AllOrdersControl.main_steerWeight_nonneg hS hP _ le_rfl
            · exact (((hSF j (hCL _)).2.2.2.2.2.2.2.2.2.2.1).2.1 j h le_rfl).1.le)) (pow_nonneg
                  (hXpos j h1).le _)
        · exact le_rfl
  have hsumX : (∑ i ∈ Finset.Icc 1 (m + 1), X i ^ κ) ≤ gaugePi P N1 m ^ κ :=
    (((hSF (m + 1) (hCL _)).2.2.2.2.2.2.2.1).2.2.2.2.2.2.1 m hm le_rfl).2.2.2 κ hκ
  obtain ⟨hcs, hcsum⟩ := h18a m hm κ hκ hκQ
  have hct0 : ∀ j, 0 ≤ crossTerm lam X κ j := by
    intro j; unfold crossTerm; split_ifs with h1
    · refine mul_nonneg ?_ (pow_nonneg (hXpos j h1).le _)
      rcases Nat.lt_or_ge j 2 with h | h
      · obtain rfl : j = 1 := by omega
        exact AllOrdersControl.main_steerWeight_nonneg hS hP _ le_rfl
      · exact (((hSF j (hCL _)).2.2.2.2.2.2.2.2.2.2.1).2.1 j h le_rfl).1.le
    · exact le_rfl
  have hnear : (∑ j ∈ Finset.range (l + 1), (if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0)) ≤
      gaugePi P N1 m ^ κ := by
    calc (∑ j ∈ Finset.range (l + 1), (if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0))
        ≤ ∑ j ∈ Finset.range (l + m + 2), (if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ ↦ by
            split_ifs
            · exact pow_nonneg (hXpos j (by omega)).le _
            · exact le_rfl)
      _ = ∑ j ∈ Finset.Icc 1 (m + 1), X j ^ κ := by
          rw [← Finset.sum_filter]
          congr 1
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      _ ≤ gaugePi P N1 m ^ κ := hsumX
  have hfar : (∑ j ∈ Finset.range (l + 1), crossTerm lam X κ j) ≤ A.cQ ^ κ * gaugePi P N1 m ^ κ :=
    (hcs.sum_le_tsum (Finset.range (l + 1)) (fun j _ ↦ hct0 j)).trans hcsum
  have hPi1 : 1 ≤ gaugePi P N1 m := by
    have h8 := (hSF m (hCL _)).2.2.2.2.2.2.2.1
    exact ((h8.2.2.1 hm).2.2.1).trans (h8.2.2.2.1 m hm le_rfl)
  have hPiκ : 0 ≤ gaugePi P N1 m ^ κ := pow_nonneg (zero_le_one.trans hPi1) _
  unfold ladderSum
  calc (∑ j ∈ Finset.range (l + 1),
          (if max (p + 1) 2 ≤ j then cSharpTheta W * sHat s S.sigma c j else 0) * X j ^ κ)
      ≤ ∑ j ∈ Finset.range (l + 1),
          cSharpTheta W * ((if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0) + crossTerm lam X κ j) :=
        Finset.sum_le_sum fun j hj ↦ hterm j (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj)
    _ = cSharpTheta W * ((∑ j ∈ Finset.range (l + 1), (if 1 ≤ j ∧ j ≤ m + 1 then X j ^ κ else 0)) +
          ∑ j ∈ Finset.range (l + 1), crossTerm lam X κ j) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ cSharpTheta W * (gaugePi P N1 m ^ κ + A.cQ ^ κ * gaugePi P N1 m ^ κ) :=
        mul_le_mul_of_nonneg_left (add_le_add hnear hfar) hcT0
    _ ≤ cSharpTheta W * unitTwo A.cUnit A.cQ (gaugePi P N1) m κ := by
        refine mul_le_mul_of_nonneg_left ?_ hcT0
        unfold unitTwo
        nlinarith [hPiκ, hcU1]

/-- The constants `C_j (2 + cSharpTheta) + C'_1j` of item 2. -/
def tiltItemConst (W : StageWindows) (C CPi1 : ℕ → ℝ) (j : ℕ) : ℝ :=
  C j * (2 + cSharpTheta W) + CPi1 j

/-- Item 2 at one stage: every tilt `i ≤ m` has derivatives of order `1 ≤ k ≤ Q_m` at most
`C'_k unitTwo`. -/
private theorem norm_iteratedDerivWithin_tilt_le {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S)
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (hP : P.Admissible) (hW : W.Valid)
    (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma) (hCL : ∀ M, SchedClockLaw W P N1 S.sigma M)
    (hcU1 : 1 ≤ A.cUnit) (hcQ1 : 1 ≤ A.cQ)
    (CPi1 : ℕ → ℝ) (hCPi1 : IsConstSeq CPi1)
    (hPi1 : ∀ m, 1 ≤ m → Pi1 A CPi1 (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (hGB : ∀ m l : ℕ, 1 ≤ m → m ≤ l → 2 ≤ l → ∀ j, 1 ≤ j → j ≤ Q P m →
      ∀ t ∈ Icc (S.tIn l) (S.tOne l),
        ‖iteratedDerivWithin j (S.tilt (l - 1)) (S.Iwin (l - 1)) t‖ ≤
          C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)
    (hSw : ∀ m l : ℕ, 1 ≤ m → m ≤ l → ∀ j, 1 ≤ j → j ≤ Q P m →
      ∀ t ∈ Icc (S.tOne l) (S.tB l),
        ‖iteratedDerivWithin j (S.tilt l) (S.Iwin l) t‖ ≤
          C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)
    (hVt : ∀ m : ℕ, 2 ≤ m → ∀ j, 1 ≤ j → j ≤ Q P m → ∀ t ∈ S.Wwin m,
      ‖iteratedDerivWithin j (S.vartheta m) (S.Wwin m) t‖ ≤
        C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j) :
    ∀ m, 1 ≤ m → ∀ i, i ≤ m → ∀ κ, 1 ≤ κ → κ ≤ Q P m → ∀ t ∈ S.Iwin m,
      ‖iteratedDerivWithin κ (S.tilt i) (S.Iwin m) t‖ ≤
        tiltItemConst W C CPi1 κ * unitTwo A.cUnit A.cQ (gaugePi P N1) m κ := by
  intro m hm i him κ hκ hκQ t ht
  set U := unitTwo A.cUnit A.cQ (gaugePi P N1) m κ with hU_def
  have hcT0 : 0 ≤ cSharpTheta W :=
    (show 0 < cSharpTheta W by unfold cSharpTheta; linarith [hW.Cvth_gt]).le
  have hCκ : 0 ≤ C κ := zero_le_one.trans (hC.1 κ)
  have hCPi1κ : 0 ≤ CPi1 κ := zero_le_one.trans (hCPi1 κ)
  have hPi1m : 1 ≤ gaugePi P N1 m := by
    have h8 := (hSF m (hCL _)).2.2.2.2.2.2.2.1
    exact ((h8.2.2.1 hm).2.2.1).trans (h8.2.2.2.1 m hm le_rfl)
  have hU0 : 0 ≤ U := by
    simp only [hU_def, unitTwo]
    exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hPi1m) _)
  have hUQ : A.cQ ^ κ * gaugePi P N1 m ^ κ ≤ U := by
    change A.cQ ^ κ * gaugePi P N1 m ^ κ ≤ (A.cUnit + A.cQ ^ κ) * gaugePi P N1 m ^ κ
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (zero_le_one.trans hPi1m) _)
  have htheta : ∀ {l p c : ℕ}, m ≤ l → p < c → c ≤ l → ∀ u ∈ S.Wwin l,
      ‖iteratedDerivWithin κ (S.thetaPair p c) (S.Wwin l) u‖ ≤ C κ * (cSharpTheta W * U) :=
    fun hml hpc hcl u hu ↦ pairAngleControl_unitTwo hC hI hS hε hP h18a hSF hCL hcU1 hcT0
      hm hml hpc hcl hκ hκQ hu
  have hCU : 0 ≤ C κ * U := mul_nonneg hCκ hU0
  have hCTU : 0 ≤ C κ * (cSharpTheta W * U) := mul_nonneg hCκ (mul_nonneg hcT0 hU0)
  have hF2U : tiltItemConst W C CPi1 κ * U = 2 * (C κ * U) + C κ * (cSharpTheta W * U) +
      CPi1 κ * U := by
    cas
  have hF20 : 0 ≤ tiltItemConst W C CPi1 κ * U := by nlinarith
  have hgoal : ∀ x : ℝ, x ≤ 2 * (C κ * U) + C κ * (cSharpTheta W * U) →
      x ≤ tiltItemConst W C CPi1 κ * U := by
    intro x hx; rw [hF2U]; have := mul_nonneg hCPi1κ hU0; linarith
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h0 : S.tilt 0 = fun u ↦ -S.psi u := by rfl
    rw [h0, iteratedDerivWithin_fun_neg, norm_neg]
    have h1 := hPi1 m hm κ hκ hκQ t ht
    have h2 : CPi1 κ * (A.cQ ^ κ * gaugePi P N1 m ^ κ) ≤ CPi1 κ * U :=
      mul_le_mul_of_nonneg_left hUQ hCPi1κ
    have h3 : CPi1 κ * A.cQ ^ κ * gaugePi P N1 m ^ κ =
        CPi1 κ * (A.cQ ^ κ * gaugePi P N1 m ^ κ) := by ring
    rw [h3] at h1
    refine h1.trans (h2.trans ?_)
    rw [hF2U]; linarith
  obtain ⟨l, hml, htl⟩ := transfer_locate hS hm ht
  have hl : 1 ≤ l := hm.trans hml
  obtain ⟨hInA, hA1, h1B, -, -⟩ := hS.times_chain hl
  have hInB : S.tIn l < S.tB l := (hInA.trans hA1).trans h1B
  have hsm_i : ContDiffOn ℝ ∞ (S.tilt i) (S.Iwin m) := transfer_tilt_smooth hS him hm
  have hbr_i : iteratedDerivWithin κ (S.tilt i) (S.Iwin m) t =
      iteratedDerivWithin κ (S.tilt i) (S.Wwin l) t :=
        (transfer_deriv_window hS hm hml hsm_i κ htl).symm
  have hWl : S.Wwin l = Icc (S.tIn l) (S.tB l) := rfl
  have hUD : UniqueDiffOn ℝ (S.Wwin l) := uniqueDiffOn_Icc hInB
  have hsm_c : ∀ c, 1 ≤ c → c ≤ l → l ≤ c + 1 → ContDiffOn ℝ ∞ (S.tilt c) (S.Wwin l) :=
    fun c hc hcl _ ↦
    (transfer_tilt_smooth hS le_rfl hc).mono (transfer_Wwin_subset_Iwin hS hc hcl)
  have hdecomp : ∀ p c : ℕ, S.tilt p = fun u ↦ S.tilt c u + -S.thetaPair p c u := by
    intro p c; funext u; unfold SkeletonReadout.thetaPair; ring
  have hsplit : ∀ {p c : ℕ}, p < c → 1 ≤ c → c ≤ l → l ≤ c + 1 → p ≤ m →
      ‖iteratedDerivWithin κ (S.tilt p) (S.Wwin l) t‖ ≤
        ‖iteratedDerivWithin κ (S.tilt c) (S.Wwin l) t‖ + C κ * (cSharpTheta W * U) := by
    intro p c hpc hc hcl hlc _
    have hθs : ContDiffOn ℝ ∞ (S.thetaPair p c) (S.Wwin l) :=
      (transfer_row_E7theta hI (Q P m) hl p c hpc hcl).1
    have hf : ContDiffWithinAt ℝ κ (S.tilt c) (S.Wwin l) t :=
      ((hsm_c c hc hcl hlc) t htl).of_le (by exact_mod_cast le_top)
    have hg : ContDiffWithinAt ℝ κ (fun u ↦ -S.thetaPair p c u) (S.Wwin l) t :=
      ((hθs t htl).of_le (by exact_mod_cast le_top)).neg
    rw [hdecomp p c, iteratedDerivWithin_fun_add htl hUD hf hg, iteratedDerivWithin_fun_neg]
    calc ‖iteratedDerivWithin κ (S.tilt c) (S.Wwin l) t +
          -iteratedDerivWithin κ (S.thetaPair p c) (S.Wwin l) t‖
        ≤ ‖iteratedDerivWithin κ (S.tilt c) (S.Wwin l) t‖ +
          ‖-iteratedDerivWithin κ (S.thetaPair p c) (S.Wwin l) t‖ :=
          norm_add_le _ _
      _ ≤ _ := by rw [norm_neg]; exact add_le_add le_rfl (htheta hml hpc hcl t htl)
  have hctrl_S : S.tOne l ≤ t → ‖iteratedDerivWithin κ (S.tilt l) (S.Wwin l) t‖ ≤ C κ * U := by
    intro h1t
    rw [transfer_deriv_window hS hl le_rfl (transfer_tilt_smooth hS le_rfl hl) κ htl]
    exact hSw m l hm hml κ hκ hκQ t ⟨h1t, htl.2⟩
  have hctrl_GB : 2 ≤ l → t ≤ S.tOne l →
      ‖iteratedDerivWithin κ (S.tilt (l - 1)) (S.Wwin l) t‖ ≤ C κ * U := by
    intro hl2 ht1
    rw [transfer_deriv_window hS (show 1 ≤ l - 1 by omega) (show l - 1 ≤ l by omega)
      (transfer_tilt_smooth hS le_rfl (by omega)) κ htl]
    exact hGB m l hm hml hl2 κ hκ hκQ t ⟨htl.1, ht1⟩
  rw [hbr_i]
  rcases le_total (S.tOne l) t with h1t | ht1
  · rcases Nat.lt_or_ge i l with hil | hil
    · exact hgoal _ (by linarith [hsplit hil hl le_rfl (Nat.le_succ l) him, hctrl_S h1t])
    · obtain rfl : i = l := le_antisymm (him.trans hml) hil
      exact hgoal _ (by linarith [hctrl_S h1t])
  · rcases Nat.lt_or_ge l 2 with hl1 | hl2
    · obtain rfl : l = 1 := by omega
      obtain rfl : i = 1 := by omega
      have hsub : Icc (S.tIn 1) (S.tOne 1) ⊆ S.Wwin 1 := Icc_subset_Icc le_rfl h1B.le
      have hconst : ∀ u ∈ Icc (S.tIn 1) (S.tOne 1), S.tilt 1 u = P.sStar := by
        intro u hu
        have huI : u ∈ S.Iwin 1 := transfer_Wwin_subset_Iwin hS le_rfl le_rfl (hsub hu)
        have hθ : S.tilt 1 u - S.tilt 0 u = P.sStar := hS.theta01 huI
        have hψ : S.psi u = 0 := hS.a.2.2.2 u ⟨by linarith [hS.tIn_one, hu.1], hu.2⟩
        have ht0 : S.tilt 0 u = 0 := by
          unfold SkeletonReadout.tilt; rw [ite_eq_left rfl, hψ, neg_zero]
        linarith
      obtain rfl : m = 1 := le_antisymm hml hm
      have e1 := transfer_deriv_window hS hm le_rfl hsm_i κ htl
      have e2 :=
        transfer_deriv_Icc (hInA.trans hA1)
            (hsub.trans (transfer_Wwin_subset_Iwin hS le_rfl le_rfl))
        hsm_i κ (show t ∈ Icc (S.tIn 1) (S.tOne 1) from ⟨htl.1, ht1⟩)
      rw [e1, ← e2, LadderMem.iteratedDerivWithin_eq_zero_of_eqOn P.sStar hconst hκ
          ⟨htl.1, ht1⟩, norm_zero]
      exact hF20
    · rcases Nat.lt_or_ge i (l - 1) with hil | hil
      · have hA' := hsplit (show i < l - 1 from hil) (by omega) (by omega) (by omega) him
        have hB' := hctrl_GB hl2 ht1
        exact hgoal _ (by linarith)
      · rcases Nat.lt_or_ge i l with hil' | hil'
        · obtain rfl : i = l - 1 := by omega
          exact hgoal _ (by linarith [hctrl_GB hl2 ht1])
        · obtain rfl : i = l := le_antisymm (him.trans hml) hil'
          obtain rfl : i = m := le_antisymm him hml
          have hdec : S.tilt i = fun u ↦ S.tilt (i - 1) u + S.vartheta i u := by
            funext u; unfold SkeletonReadout.vartheta; ring
          have hf : ContDiffWithinAt ℝ κ (S.tilt (i - 1)) (S.Wwin i) t :=
            ((hsm_c (i - 1) (by omega) (by omega) (by omega)) t htl).of_le
              (by exact_mod_cast le_top)
          have hvs : ContDiffOn ℝ ∞ (S.vartheta i) (S.Wwin i) :=
            (transfer_row_E1 hI (Q P i) hl i hl2 le_rfl).1
          have hg : ContDiffWithinAt ℝ κ (S.vartheta i) (S.Wwin i) t :=
            (hvs t htl).of_le (by exact_mod_cast le_top)
          rw [hdec, iteratedDerivWithin_fun_add htl hUD hf hg]
          refine hgoal _ ((norm_add_le _ _).trans ?_)
          linarith [hctrl_GB hl2 ht1, hVt i hl2 κ hκ hκQ t htl]

/-- Item 2 for the constants `F2`. -/
private theorem tiltControl_of_phaseControls {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S)
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (hP : P.Admissible) (hW : W.Valid) (hA : A.Valid)
    (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma) (hCL : ∀ M, SchedClockLaw W P N1 S.sigma M)
    (hcU1 : 1 ≤ A.cUnit) (hcQ1 : 1 ≤ A.cQ)
    (CPi1 : ℕ → ℝ) (hCPi1 : IsConstSeq CPi1)
    (hPi1 : ∀ m, 1 ≤ m → Pi1 A CPi1 (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (hGB : ∀ m l : ℕ, 1 ≤ m → m ≤ l → 2 ≤ l → ∀ j, 1 ≤ j → j ≤ Q P m →
      ∀ t ∈ Icc (S.tIn l) (S.tOne l),
        ‖iteratedDerivWithin j (S.tilt (l - 1)) (S.Iwin (l - 1)) t‖ ≤
          C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)
    (hSw : ∀ m l : ℕ, 1 ≤ m → m ≤ l → ∀ j, 1 ≤ j → j ≤ Q P m →
      ∀ t ∈ Icc (S.tOne l) (S.tB l),
        ‖iteratedDerivWithin j (S.tilt l) (S.Iwin l) t‖ ≤
          C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)
    (hVt : ∀ m : ℕ, 2 ≤ m → ∀ j, 1 ≤ j → j ≤ Q P m → ∀ t ∈ S.Wwin m,
      ‖iteratedDerivWithin j (S.vartheta m) (S.Wwin m) t‖ ≤
        C j * unitTwo A.cUnit A.cQ (gaugePi P N1) m j)
    (C' : ℕ → ℝ) (hC' : ∀ j, tiltItemConst W C CPi1 j ≤ C' j) :
    ∀ m, 1 ≤ m → Pi2 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.tilt m := by
  intro m hm i him κ hκ hκQ t ht
  have h := norm_iteratedDerivWithin_tilt_le hC hI hS hε hP hW h18a hSF hCL hcU1 hcQ1 CPi1 hCPi1
      hPi1 hGB hSw hVt
    m hm i him κ hκ hκQ t ht
  refine h.trans (mul_le_mul_of_nonneg_right (hC' κ) ?_)
  have hPi1m : 1 ≤ gaugePi P N1 m := by
    have h8 := (hSF m (hCL _)).2.2.2.2.2.2.2.1
    exact ((h8.2.2.1 hm).2.2.1).trans (h8.2.2.2.1 m hm le_rfl)
  unfold unitTwo
  exact mul_nonneg (by have := hA.cUnit_pos; positivity) (pow_nonneg (zero_le_one.trans hPi1m) _)

/-- Item 2 for any constants at least `F2`. -/
theorem tiltControl_of_ladderBounds {W : StageWindows} {A : Letters} {P : DesignParams}
    {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {C : ℕ → ℝ} (hC : MasterConstFamily C)
    (hI : LadderBounds W P B ε N1 k S C) (hS : ReadoutFacts W P ε N1 k S)
    (hε : 0 < ε ∧ ε ≤ 1 / 4) (hP : P.Admissible) (hW : W.Valid) (hA : A.Valid)
    (h18a : ∀ m, 1 ≤ m → SteeringSumBound A P N1 k S m)
    (hSF : ScheduleFacts W P (1 / 2) N1 k S.sigma) (hCL : ∀ M, SchedClockLaw W P N1 S.sigma M)
    (hcU1 : 1 ≤ A.cUnit) (hcQ1 : 1 ≤ A.cQ)
    (CPi1 : ℕ → ℝ) (hCPi1 : IsConstSeq CPi1)
    (hPi1 : ∀ m, 1 ≤ m → Pi1 A CPi1 (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m)
    (C' : ℕ → ℝ) (hC' : ∀ j, tiltItemConst W C CPi1 j ≤ C' j) :
    ∀ m, 1 ≤ m → Pi2 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.tilt m := by
  have hsLam : ∀ j, 2 ≤ j → S.sTilt P N1 k j ≤ steerWeight P.cLam P.sStar (S.varpi P N1 k) j :=
    fun j hj ↦ (((hSF j (hCL _)).2.2.2.2.2.2.2.2.1).1 j hj le_rfl).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hX1 : rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 ≤ gaugePi P N1 1 := by
    have h8 := ((hSF 2 (hCL _)).2.2.2.2.2.2.2.1).2.2.2.2.2.2.1 1 le_rfl le_rfl
    have h := h8.2.2.1 1 le_rfl (by norm_num)
    have hPi : 0 ≤ gaugePi P N1 1 := by
      have := ((hSF 1 (hCL _)).2.2.2.2.2.2.2.1).2.2.1 le_rfl
      linarith [this.2.2.1]
    refine h.trans ?_
    have : (1 / 2 : ℝ) ^ (1 + 1 - 1) * gaugePi P N1 1 ≤ 1 * gaugePi P N1 1 :=
      mul_le_mul_of_nonneg_right (by norm_num) hPi
    linarith
  exact tiltControl_of_phaseControls hC hI hS hε hP hW hA h18a hSF hCL hcU1 hcQ1 CPi1 hCPi1 hPi1
    (fun m l hm hml h2l ↦ tiltControl_growthBlend_unitTwo hC hI hS hP hA h18a hsLam hm hml h2l)
    (fun m l hm hml ↦ tiltControl_steer_unitTwo hC hI hS hP hA hcU1 h18a hX1 hm hml)
    (fun m hm2 ↦ angleGapControl_unitTwo hC hI hS hP hA h18a hsLam hm2) C' hC'

open AffineCore.StageAnalysis SkeletonReadout Ladders TransferAux

end GaugeBoundsStatement
end AffineCore.TimeRegularity
end
