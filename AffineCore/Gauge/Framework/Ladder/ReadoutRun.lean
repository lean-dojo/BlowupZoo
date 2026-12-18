/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Gauge.Proofs.TimeRegularity.CovectorLengthSizes
import AffineCore.Skeleton.Construction.OrderChoice
import AffineCore.Skeleton.Framework.StageAnalysis.Facets
import Mathlib.Analysis.Real.Pi.Bounds

public import AffineCore.Gauge.Framework.Ladder.ReadoutRun.Schedule

/-!
# The protocol readout as a master run

`facts_of_std` proves `MasterRun.Facts` for the readout run `ofReadout` from the standing
hypotheses `StdHypS`, Lemma 4.17, the schedule facts at `ε` and `ε/4` and the smallness of `ε`
against the letter gauge. `rowsHold_zero` proves all rows at order zero, from smoothness and the
size bounds `sizes`, so that the master induction can start; the `zero_...` lemmas give the
smoothness of the readings on the stage windows and each row `E1` to `E7psi` at order zero. The run
itself and the `sched_...` and `readout_...` lemmas are in
`AffineCore.Gauge.Framework.Ladder.ReadoutRun.Schedule`.
-/

public section

noncomputable section
open Set
open scoped ContDiff
namespace AffineCore
open BoussinesqBlowup Ladders TimeRegularity
namespace MasterRun

/-- The tolerance of the standing hypotheses is at most `1/4`. -/
private theorem readout_eps_le_quarter {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) : ε ≤ 1 / 4 := by
  have h1 := h.eps_le
  have h2 : min (min (1 / 4 : ℝ) P.sStar) W.Ctl ≤ 1 / 4 :=
    (min_le_left _ _).trans (min_le_left _ _)
  linarith

/-- The landing time of a stage `q ≥ 1` lies in its window. -/
private theorem readout_tB_mem_Iwin {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {q : ℕ}
    (hq : 1 ≤ q) : S.tB q ∈ S.Iwin q := by
  have hts := readout_stage_times hS hq
  rw [SkeletonReadout.Iwin]
  exact ⟨by linarith [hts.1, hts.2.1, hts.2.2.1], hts.2.2.2.2.1⟩

/-- The log gains of the stages `j ≥ 1` are nonnegative. -/
private theorem readout_logGain_nonneg {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} (hN1 : 1 ≤ N1)
    {j : ℕ} (hj : 1 ≤ j) : 0 ≤ logGain P N1 k j := by
  rw [logGain, beta]
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (Construction.Cascade.OrderChoice.one_le_N P hN1 j hj))

/-- The planting tilts of the readout run are nonnegative. -/
private theorem readout_stageTilt_nonneg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (hN1 : 1 ≤ N1) (j : ℕ) :
    0 ≤ stageTilt P j (logGain P N1 k j) (S.sigma (j - 2)) (S.sigma (j - 1)) := by
  rw [stageTilt]
  split_ifs with hj
  · exact hP.sStar_pos.le
  · exact div_nonneg (mul_nonneg (readout_logGain_nonneg hN1 (by omega)) (hS.sigma_pos _).le)
      (hS.sigma_pos _).le

/-- The tilt amplitudes of the readout run are nonnegative. -/
private theorem readout_tiltAmplitude_nonneg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (hN1 : 1 ≤ N1) (j : ℕ) :
    0 ≤ tiltAmplitude P j (logGain P N1 k j) (S.sigma (j - 2)) (S.sigma (j - 1)) := by
  rw [tiltAmplitude]
  split_ifs with hj
  · exact mul_nonneg (mul_nonneg hP.cLam_pos.le hP.Lambda1_pos.le) hP.sStar_pos.le
  · exact mul_nonneg (readout_logGain_nonneg hN1 (by omega)) (readout_stageTilt_nonneg hS hP hN1 j)

/-- The clocks of the readout run are positive. -/
private theorem facts_of_std_X_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (j : ℕ) : 0 < rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) j := by
  rw [rateX]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hsin : 0 < Real.sin P.sStar :=
      Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
        (by linarith [hP.sStar_lt_one, Real.pi_gt_three])
    simp only [SkeletonReadout.Lam, SkeletonReadout.Gam, steerRate, stageRate, stageTilt,
      Nat.zero_le, ite_true, Nat.zero_sub]
    exact mul_pos hP.Lambda1_pos (mul_pos (hS.sigma_pos 0) hsin)
  · obtain ⟨-, -, -, -, -, hG, hL⟩ := readout_stage_times hS hj
    exact mul_pos hL hG

/-- The rates of the readout run are nonnegative. -/
private theorem readout_Gam_nonneg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (j : ℕ) :
    0 ≤ S.Gam P N1 k j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h0 : S.Gam P N1 k 0 = S.Gam P N1 k 1 := by rfl
    rw [h0]
    exact (readout_stage_times hS le_rfl).2.2.2.2.2.1.le
  · exact (readout_stage_times hS hj).2.2.2.2.2.1.le

/-- `z_+ ≥ 0` for an admissible design. -/
private theorem readout_zPlus_nonneg {P : DesignParams} (hP : P.Admissible) :
    0 ≤ P.cLam * P.Lambda1 * P.H2 * Real.sin P.sStar := by
  have h1 : 0 ≤ Real.sin P.sStar :=
    Real.sin_nonneg_of_nonneg_of_le_pi hP.sStar_pos.le
      (by linarith [hP.sStar_lt_one, Real.pi_gt_three])
  have h2 : (0 : ℝ) ≤ P.H2 := le_trans zero_le_one hP.one_le_H2
  exact mul_nonneg (mul_nonneg (mul_nonneg hP.cLam_pos.le hP.Lambda1_pos.le) h2) h1

/-- `N_q P_q(t_b) ≤ σ_q² / ζ_lo` for the readout run. -/
private theorem facts_of_std_NP_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hW : W.Valid) (hN1 : 1 ≤ N1) (q : ℕ) (hq : 1 ≤ q) :
    N P N1 q * S.Pamp q (S.tB q) ≤ S.sigma q ^ 2 / W.zetaLo := by
  have hI := readout_tB_mem_Iwin hS hq
  have hz : W.zetaLo ≤ ‖S.zeta q (S.tB q)‖ := (hS.zeta_window hq hI).1
  have hΘ : S.Theta q (S.tB q) < 0 := hS.theta_neg hq hI
  have hPq : 0 ≤ S.Pamp q (S.tB q) := by rw [SkeletonReadout.Pamp]; linarith
  have hA := (readout_acc_A_tB hS hq).2
  rw [SkeletonReadout.Aamp, ite_eq_right (Nat.one_le_iff_ne_zero.mp hq)] at hA
  have hN := readout_N_nonneg P (le_trans zero_le_one hN1) q
  rw [le_div_iff₀ hW.zetaLo_pos]
  calc N P N1 q * S.Pamp q (S.tB q) * W.zetaLo
      ≤ N P N1 q * S.Pamp q (S.tB q) * ‖S.zeta q (S.tB q)‖ :=
        mul_le_mul_of_nonneg_left hz (mul_nonneg hN hPq)
    _ = N P N1 q * ‖S.zeta q (S.tB q)‖ * S.Pamp q (S.tB q) := by ring
    _ ≤ S.sigma q ^ 2 := hA

/-- The first tilt of the readout run is `s_*` during growth and blend of stage one. -/
private theorem facts_of_std_phi_one_GB {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (t : ℝ)
    (ht : t ∈ Icc (S.tIn 1) (S.tOne 1)) : S.tilt 1 t = P.sStar := by
  obtain ⟨ht1, ht2⟩ := ht
  have hts := readout_stage_times hS (le_refl 1)
  have hI : t ∈ S.Iwin 1 := by
    rw [SkeletonReadout.Iwin]
    exact ⟨ht1, by linarith [hts.2.2.1, hts.2.2.2.2.1]⟩
  have e01 : S.thetaPair 0 1 t = P.sStar := hS.theta01 hI
  have hψ : S.psi t = 0 :=
    hS.psi_zero_early ⟨le_trans (le_trans zero_le_one (readout_one_le_tIn hS le_rfl)) ht1, ht2⟩
  have e2 : S.thetaPair 0 1 t = S.tilt 1 t + S.psi t := by
    simp only [SkeletonReadout.thetaPair, SkeletonReadout.tilt, ite_true,
        ite_eq_right one_ne_zero]
    ring
  linarith

/-- The equation of the angle gaps of the readout run. -/
private theorem facts_of_std_angle_ode {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (h417 : AngleForm P N1 k S) (l q : ℕ) (hq : 2 ≤ q) (hql : q ≤ l)
    (t : ℝ) (ht : t ∈ Icc (S.tIn l) (S.tB l)) :
    HasDerivWithinAt (S.vartheta q)
      (-(S.Omega (q - 1) t * Real.sin (S.vartheta q t) * Real.sin (S.vartheta q t)) -
        ∑ p ∈ Finset.Icc 1 (q - 2), S.Omega p t * Real.sin (S.vartheta q t) *
          Real.sin (S.thetaPair p q t + S.thetaPair p (q - 1) t))
      (Icc (S.tIn l) (S.tB l)) t := by
  have h1 := (h417 l (by omega)).2.1 q hq hql t ht
  refine h1.congr_deriv ?_
  have hI : Finset.Ico 1 (q - 1) = Finset.Icc 1 (q - 2) := by rfl
  rw [hI, Finset.mul_sum, pow_two]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

/-- The equation of the log covector lengths of the readout run. -/
private theorem facts_of_std_rho_ode {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (h417 : AngleForm P N1 k S) (l q : ℕ) (hq : 2 ≤ q) (hql : q ≤ l)
    (t : ℝ) (ht : t ∈ Icc (S.tIn l) (S.tB l)) :
    HasDerivWithinAt (S.rho q)
      (1 / 2 * (S.Omega (q - 1) t * Real.sin (2 * S.vartheta q t)) +
        1 / 2 * ∑ p ∈ Finset.Icc 1 (q - 2), S.Omega p t * Real.sin (2 * S.thetaPair p q t))
      (Icc (S.tIn l) (S.tB l)) t := by
  have h1 := (h417 l (by omega)).2.2.1.1 q (by omega) hql t ht
  refine h1.congr_deriv ?_
  have hI : Finset.Ico 1 (q - 1) = Finset.Icc 1 (q - 2) := by rfl
  have hθ : S.thetaPair (q - 1) q t = S.vartheta q t := rfl
  rw [show Finset.Ico 1 q = Finset.Ico 1 (q - 1 + 1) by rw [show q - 1 + 1 = q by omega],
    Finset.sum_Ico_succ_top (by omega : 1 ≤ q - 1), hI, hθ]
  ring

/-- Older tilts of the readout run in terms of the newest tilt and the pair angles. -/
private theorem facts_of_std_phi_split (S : SkeletonReadout) (l p : ℕ) (_ : 1 ≤ p) :
    (p + 1 < l → ∀ t ∈ Icc (S.tIn l) (S.tOne l),
        S.tilt p t = S.tilt (l - 1) t - S.thetaPair p (l - 1) t) ∧
      (p < l → ∀ t ∈ Icc (S.tOne l) (S.tB l), S.tilt p t = S.tilt l t - S.thetaPair p l t) := by
  constructor <;>
  · intro _ t _
    rw [SkeletonReadout.thetaPair]
    ring

/-- The bound on the inverse frequency factors of the readout run. -/
private theorem facts_of_std_Ninv_le {W : StageWindows} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (h : StdHypS W P B ε N1 k S) (hN1 : 1 ≤ N1)
    (q : ℕ) (hq : 1 ≤ q) :
    (N P N1 q)⁻¹ ≤ W.zetaHi * (1 + ε) * S.Pamp q (S.tB q) / ((1 - ε) * S.sigma q ^ 2) := by
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hI := readout_tB_mem_Iwin hS hq
  have hz : ‖S.zeta q (S.tB q)‖ ≤ W.zetaHi := (hS.zeta_window hq hI).2
  have hΘ : S.Theta q (S.tB q) < 0 := hS.theta_neg hq hI
  have hPq : 0 ≤ S.Pamp q (S.tB q) := by rw [SkeletonReadout.Pamp]; linarith
  have hA := (readout_acc_A_tB hS hq).1
  rw [SkeletonReadout.Aamp, ite_eq_right (Nat.one_le_iff_ne_zero.mp hq)] at hA
  have hN := readout_N_nonneg P (le_trans zero_le_one hN1) q
  have hε1 : ε ≤ 1 / 4 := readout_eps_le_quarter h
  have hε0 := h.eps_pos.le
  have hσ := hS.sigma_pos q
  have hY : 0 < (1 - ε) * S.sigma q ^ 2 := mul_pos (by linarith) (pow_pos hσ 2)
  have hkey : (1 - ε) * S.sigma q ^ 2 ≤ N P N1 q * (W.zetaHi * (1 + ε) * S.Pamp q (S.tB q)) :=
    calc (1 - ε) * S.sigma q ^ 2 ≤ N P N1 q * ‖S.zeta q (S.tB q)‖ * S.Pamp q (S.tB q) := hA
      _ ≤ N P N1 q * W.zetaHi * S.Pamp q (S.tB q) := by
        have := mul_le_mul_of_nonneg_left hz (mul_nonneg hN hPq)
        nlinarith
      _ ≤ N P N1 q * (W.zetaHi * (1 + ε) * S.Pamp q (S.tB q)) := by
        have h0 : 0 ≤ N P N1 q * W.zetaHi * S.Pamp q (S.tB q) :=
          mul_nonneg (mul_nonneg hN (le_trans (norm_nonneg _) hz)) hPq
        nlinarith
  have hNpos : 0 < N P N1 q := by
    rcases hN.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, zero_mul] at hkey; exact absurd hkey (not_le.mpr hY)
  rw [inv_le_iff_one_le_mul₀' hNpos, ← mul_div_assoc, one_le_div hY]
  exact hkey

/-- `𝒢_1` of the readout run is the unit `σ_0 Γ_1`. -/
private theorem facts_of_std_G_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (l : ℕ) (hl : 1 ≤ l) (t : ℝ) (ht : t ∈ Icc (S.tIn l) (S.tB l)) :
    S.calG P N1 k 1 t = unitU S.sigma (S.Gam P N1 k) 1 := by
  have e01 : S.thetaPair 0 1 t = P.sStar :=
    hS.theta01 (readout_window_subset_Iwin hS le_rfl hl ht)
  have hσ : S.sigma 0 ^ 2 = P.A0 := by
    rw [hS.sigma_zero, DesignParams.sigma0, Real.sq_sqrt (le_trans zero_le_one hP.one_le_A0)]
  simp only [SkeletonReadout.calG, Finset.sum_range_one, SkeletonReadout.ramp,
    SkeletonReadout.Aamp, unitU, SkeletonReadout.Gam, stageRate, stageTilt,
    le_refl, ite_true, Nat.sub_self, e01]
  rw [← hσ]
  ring

/-- The previous tilt of the readout run is zero during growth. -/
private theorem facts_of_std_phi_zero_G {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hW : W.Valid) (l : ℕ) (hl : 1 ≤ l) (t : ℝ) (ht : t ∈ Icc (S.tIn l) (S.tA l)) :
    S.tilt (l - 1) t = 0 := by
  obtain ⟨ht1, ht2⟩ := ht
  have hts := readout_stage_times hS hl
  rcases Nat.eq_or_lt_of_le hl with h1 | h1
  · subst h1
    have hψ : S.psi t = 0 :=
      hS.psi_zero_early ⟨le_trans (le_trans zero_le_one (readout_one_le_tIn hS le_rfl)) ht1,
        by linarith [hts.2.1]⟩
    simp [SkeletonReadout.tilt, hψ]
  · have hj : 1 ≤ l - 1 := by omega
    have hts' := readout_stage_times hS hj
    have hl' : l - 1 + 1 = l := by omega
    have hhold := hS.hold_zero hj (t := t) ⟨by rw [hts'.2.2.2.1, hl']; exact ht1,
        by rw [hl']; exact ht2⟩
    have hI : t ∈ S.Iwin (l - 1) := by
      rw [SkeletonReadout.Iwin]
      refine ⟨?_, by linarith [hts.2.1, hts.2.2.1, hts.2.2.2.2.1]⟩
      have := hts'.2.2.2.1
      rw [hl'] at this
      linarith [hts'.1, hts'.2.1, hts'.2.2.1]
    have hpol := (hS.zeta_polar hj hI).1
    have hφ := (hS.zeta_polar hj hI).2
    have hz : 0 < ‖S.zeta (l - 1) t‖ :=
      lt_of_lt_of_le hW.zetaLo_pos (hS.zeta_window hj hI).1
    have h0 : (S.zeta (l - 1) t) 0 = ‖S.zeta (l - 1) t‖ * Real.sin (S.phi (l - 1) t) := by
      conv_lhs => rw [hpol]
      simp [(Mat2.unitAt_coord _).1]
    rw [hhold.2] at h0
    have hsin : Real.sin (S.phi (l - 1) t) = 0 := by grind
    rw [SkeletonReadout.tilt, ite_eq_right (by omega)]
    rw [abs_lt] at hφ
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).mp hsin

/-- The previous tilt of the readout run is zero during the blend of the first two stages. -/
private theorem facts_of_std_phi_zero_Bl12 {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (h417 : AngleForm P N1 k S) (l : ℕ) (hl : 1 ≤ l) (hl2 : l ≤ 2)
    (t : ℝ) (ht : t ∈ Icc (S.tA l) (S.tOne l)) : S.tilt (l - 1) t = 0 := by
  have ht' : t ∈ S.Gwin l ∪ S.Blwin l := Or.inr ht
  rcases Nat.eq_or_lt_of_le hl with h1 | h1
  · subst h1
    have hψ := ((h417 1 le_rfl).2.2.2.2.2.1.2.1 rfl).1 t ht'
    simp [SkeletonReadout.tilt, hψ]
  · have h2 : l = 2 := by omega
    subst h2
    have hφ := (((h417 2 (by norm_num)).2.2.2.2.2.1.2.2 rfl) t ht').2.1
    simpa [SkeletonReadout.tilt] using hφ

/-- The first tilt of the readout run during the first steer, from the steer prescription. -/
private theorem facts_of_std_phi_S1 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (h417 : AngleForm P N1 k S) (t : ℝ) (ht : t ∈ Icc (S.tOne 1) (S.tB 1)) :
    S.tilt 1 t = Real.arcsin (Real.sin P.sStar *
        (1 - P.eta (S.Gam P N1 k 1 * (t - S.tOne 1))) -
      S.lam 1 * P.eta2 (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) 1 * (t - S.tOne 1) -
        SkeletonReadout.Lam P N1 k 1)) := by
  have h1 := ((h417 1 le_rfl).2.2.2.2.2.1.2.1 rfl).2 t ht
  rw [SkeletonReadout.tilt, ite_eq_right one_ne_zero, h1, SkeletonReadout.Zsteer,
    SkeletonReadout.ZsteerAt]
  have hts := readout_stage_times hS (le_refl 1)
  have hΓ : S.Gam P N1 k 1 ≠ 0 := hts.2.2.2.2.2.1.ne'
  have hI : S.tOne 1 ∈ S.Iwin 1 := by
    rw [SkeletonReadout.Iwin]
    exact ⟨by linarith [hts.1, hts.2.1], by linarith [hts.2.2.1, hts.2.2.2.2.1]⟩
  have hpol1 := (hS.zeta_polar le_rfl hI).1
  have hnorm : ‖S.zeta 1 (S.tOne 1)‖ = 1 := hS.zeta_one_unit hI
  have e01 : S.thetaPair 0 1 (S.tOne 1) = P.sStar := hS.theta01 hI
  have hψ : S.psi (S.tOne 1) = 0 :=
    hS.psi_zero_early ⟨by linarith [readout_one_le_tIn hS (le_refl 1), hts.1, hts.2.1], le_rfl⟩
  have hφ : S.phi 1 (S.tOne 1) = P.sStar := by
    simp only [SkeletonReadout.thetaPair, SkeletonReadout.tilt, ite_true,
        ite_eq_right one_ne_zero,
      hψ] at e01
    linarith
  have h0 : (S.zeta 1 (S.tOne 1)) 0 = Real.sin P.sStar := by
    conv_lhs => rw [hpol1]
    simp [(Mat2.unitAt_coord _).1, hnorm, hφ]
  have harg : SkeletonReadout.Lam P N1 k 1 * S.Gam P N1 k 1 *
      (t - S.tOne 1 - (S.Gam P N1 k 1)⁻¹)
      = SkeletonReadout.Lam P N1 k 1 * S.Gam P N1 k 1 * (t - S.tOne 1) -
        SkeletonReadout.Lam P N1 k 1 := by grind
  rw [h0, hnorm, harg, rateX]
  congr 1
  ring

/-- The newest tilt of the readout run during the steer, from the steer prescription. -/
private theorem facts_of_std_phi_S {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (h417 : AngleForm P N1 k S) (l : ℕ) (hl : 2 ≤ l) (t : ℝ)
    (ht : t ∈ Icc (S.tOne l) (S.tB l)) :
    S.tilt l t = Real.arcsin (((S.zeta l (S.tOne l)) 0 *
        (1 - P.eta (S.Gam P N1 k l * (t - S.tOne l))) -
      S.lam l * ‖S.zeta l (S.tOne l)‖ *
        P.eta2 (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l * (t - S.tOne l) -
          SkeletonReadout.Lam P N1 k l)) * Real.exp (-(S.rho l t))) := by
  have h1 := ((h417 l (by omega)).2.2.2.2.2.1.1 hl).2.2.2 t ht
  rw [SkeletonReadout.tilt, ite_eq_right (by omega), h1, SkeletonReadout.Zsteer,
    SkeletonReadout.ZsteerAt, rateX]
  have hΓ : S.Gam P N1 k l ≠ 0 := (readout_stage_times hS (by omega : 1 ≤ l)).2.2.2.2.2.1.ne'
  have harg : SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l *
      (t - S.tOne l - (S.Gam P N1 k l)⁻¹)
      = SkeletonReadout.Lam P N1 k l * S.Gam P N1 k l * (t - S.tOne l) -
        SkeletonReadout.Lam P N1 k l := by grind
  rw [harg]

/-- The ramps of the stages `i` with `i + 1 ≤ l` are one on the window of stage `l`. -/
private theorem readout_ramp_eq_one_of_lt {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {i l : ℕ}
    (hi : 1 ≤ i) (hil : i + 1 ≤ l) {t : ℝ} (ht : t ∈ Icc (S.tIn l) (S.tB l)) :
    S.ramp P N1 k i t = 1 := by
  refine hS.ramp_eq_one hi (readout_window_subset_Iwin hS hi (by omega) ht) ?_
  have h1 := hS.ramp_inside_growth hi
  have h2 := (readout_stage_times hS hi).2.2.2.1
  have h3 : S.tIn (i + 1) ≤ S.tIn l :=
    TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega) (by omega)
  have h4 := (readout_stage_times hS hi).2.1
  have h5 := (readout_stage_times hS hi).2.2.1
  linarith [ht.1]

/-- `θ_{0,k} = s_* + Σ_{2 ≤ q ≤ k} ϑ_q` for the readout run. -/
private theorem facts_of_std_theta0_sum {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (l k' : ℕ) (hk : 1 ≤ k') (hkl : k' ≤ l) (t : ℝ) (ht : t ∈ Icc (S.tIn l) (S.tB l)) :
    S.thetaPair 0 k' t = P.sStar + ∑ q ∈ Finset.Icc 2 k', S.vartheta q t := by
  have e01 : S.thetaPair 0 1 t = P.sStar :=
    hS.theta01 (readout_window_subset_Iwin hS le_rfl (hk.trans hkl) ht)
  rcases Nat.eq_or_lt_of_le hk with h1 | h1
  · subst h1
    rw [e01, show Finset.Icc 2 1 = ∅ from Finset.Icc_eq_empty_of_lt one_lt_two,
      Finset.sum_empty, add_zero]
  · have e2 : ∑ q ∈ Finset.Icc 2 k', S.vartheta q t = S.tilt k' t - S.tilt 1 t := by
      simp only [SkeletonReadout.vartheta]
      exact readout_sum_telescope (fun q ↦ S.tilt q t) h1
    rw [e2, ← e01, SkeletonReadout.thetaPair, SkeletonReadout.thetaPair]
    ring

/-- `𝒢_q = A_0 sin θ_{0,q} + Σ_{i < q} A_i sin θ_{i,q}` for the readout run. -/
private theorem facts_of_std_G_eq {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (l q : ℕ) (hq : 1 ≤ q) (hql : q ≤ l) (t : ℝ) (ht : t ∈ Icc (S.tIn l) (S.tB l)) :
    S.calG P N1 k q t = P.A0 * Real.sin (S.thetaPair 0 q t) +
      ∑ i ∈ Finset.Icc 1 (q - 1), S.Aamp P N1 i t * Real.sin (S.thetaPair i q t) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [SkeletonReadout.calG, Finset.sum_range_succ', Nat.add_sub_cancel,
    show Finset.Icc 1 q' = Finset.Ico 1 (q' + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  have e0 : S.ramp P N1 k 0 t * S.Aamp P N1 0 t * Real.sin (S.thetaPair 0 (q' + 1) t)
      = P.A0 * Real.sin (S.thetaPair 0 (q' + 1) t) := by
    simp [SkeletonReadout.ramp, SkeletonReadout.Aamp]
  rw [e0, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [add_comm 1 i, readout_ramp_eq_one_of_lt hS (i := i + 1) (by omega) (by omega) ht, one_mul]

/-- The range of the kick strengths of the readout run for `l ≥ 2`. -/
private theorem facts_of_std_lam_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) (hN1 : 1 ≤ N1) (l : ℕ) (hl : 2 ≤ l) :
    0 ≤ S.lam l ∧ S.lam l * ‖S.zeta l (S.tOne l)‖ ≤
      P.cLam * W.zetaHi * steerWeight P.cLam P.sStar (S.varpi P N1 k) l := by
  have hlam : S.lam l ∈ Icc 0 (S.lamMax P N1 k l) := hS.lam_range (by omega)
  refine ⟨hlam.1, ?_⟩
  have hts := readout_stage_times hS (by omega : 1 ≤ l)
  have hI : S.tOne l ∈ S.Iwin l := by
    rw [SkeletonReadout.Iwin]
    exact ⟨by linarith [hts.1, hts.2.1], by linarith [hts.2.2.1, hts.2.2.2.2.1]⟩
  have hz : ‖S.zeta l (S.tOne l)‖ ≤ W.zetaHi := (hS.zeta_window (by omega) hI).2
  have hL : 0 ≤ logGain P N1 k l := readout_logGain_nonneg hN1 (by omega)
  have hs0 : 0 ≤ S.sTilt P N1 k l := readout_stageTilt_nonneg hS hP hN1 l
  have hmax : S.lamMax P N1 k l ≤ P.cLam * S.varpi P N1 k l := by
    change steerRange P l (logGain P N1 k l) (S.sigma (l - 2)) (S.sigma (l - 1)) ≤
      P.cLam * tiltAmplitude P l (logGain P N1 k l) (S.sigma (l - 2)) (S.sigma (l - 1))
    rw [steerRange, tiltAmplitude, ite_eq_right (by omega), ite_eq_right (by omega), mul_assoc]
    refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sin_le ?_) hL) hP.cLam_pos.le
    exact hs0
  have hsw : steerWeight P.cLam P.sStar (S.varpi P N1 k) l = S.varpi P N1 k l := rfl
  rw [hsw]
  calc S.lam l * ‖S.zeta l (S.tOne l)‖ ≤ S.lamMax P N1 k l * W.zetaHi :=
        mul_le_mul hlam.2 hz (norm_nonneg _) (hlam.1.trans hlam.2)
    _ ≤ P.cLam * S.varpi P N1 k l * W.zetaHi :=
        mul_le_mul_of_nonneg_right hmax (le_trans (norm_nonneg _) hz)
    _ = P.cLam * W.zetaHi * S.varpi P N1 k l := by ring

/-- The range of the first kick strength of the readout run. -/
private theorem facts_of_std_lam_one_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S)
    (hP : P.Admissible) : 0 ≤ S.lam 1 ∧ S.lam 1 ≤ P.Lambda1 * P.sStar := by
  have hlam : S.lam 1 ∈ Icc 0 (S.lamMax P N1 k 1) := hS.lam_range le_rfl
  have h1 := (readout_acc_lam_one hS).2
  exact ⟨hlam.1,
    h1.trans (mul_le_mul_of_nonneg_left (Real.sin_le hP.sStar_pos.le) hP.Lambda1_pos.le)⟩

/-- The facts of the readout run, from the standing hypotheses, Lemma 4.17, the schedule facts at
`ε` and `ε/4`, `Λ_1 ≥ 1` and `ε g^8 ≤ 1`. -/
theorem facts_of_std {W : StageWindows} {A : Letters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : StdHypS W P B ε N1 k S) (hA : A.Valid) (hN1 : 1 ≤ N1)
    (h417 : AngleForm P N1 k S) (hsched : ScheduleFacts W P ε N1 k S.sigma)
    (hsched4 : ScheduleFacts W P (ε / 4) N1 k S.sigma) (hΛ : 1 ≤ P.Lambda1)
    (hgauge : ε * letterGauge W A P ^ 8 ≤ 1) :
    (ofReadout W A P B ε N1 k S).Facts := by
  have hS : StageAnalysis.ReadoutFacts W P ε N1 k S := h.facts
  have hP := h.admissible
  have hHolds := h.holds
  obtain ⟨hη, hη2, -, -, -, -, hηmono, hη2mono, -, -, -, -, hBnonneg⟩ := hHolds
  have hnu : ∀ j : ℕ, B.etaN j ≤ nuOf B j ∧ B.eta2N j ≤ nuOf B j := by
    intro j
    have h1 := hηmono (Nat.le_succ j)
    have h2 := hη2mono (Nat.le_succ j)
    have h3 := (hBnonneg (j + 1)).1
    have h4 := (hBnonneg (j + 1)).2.1
    rw [nuOf_apply]
    constructor
    · exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (by linarith) (le_max_right _ _)
  exact {
    hW := h.valid
    hA := hA
    hP := hP
    X_pos := facts_of_std_X_pos hS hP
    X_mono := sched_X_mono h hsched
    sig_pos := hS.sigma_pos
    s_nonneg := readout_stageTilt_nonneg hS hP hN1
    Gam_nonneg := readout_Gam_nonneg hS
    Gam_pos := fun j hj ↦ (readout_stage_times hS hj).2.2.2.2.2.1
    psi_smooth := fun l hl ↦ (readout_acc_psi_smooth hS).mono (readout_window_subset_Ico hS hl)
    phi_smooth := fun l j hl hjl ↦ by
      change ContDiffOn ℝ ∞ (S.tilt j) (Icc (S.tIn l) (S.tB l))
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have e : S.tilt 0 = fun t ↦ -S.psi t := funext fun t ↦ by simp [SkeletonReadout.tilt]
        rw [e]
        exact ((readout_acc_psi_smooth hS).mono (readout_window_subset_Ico hS hl)).neg
      · have e : S.tilt j = S.phi j :=
          funext fun t ↦ by rw [SkeletonReadout.tilt, ite_eq_right (Nat.pos_iff_ne_zero.mp hj)]
        rw [e]
        exact (StageAnalysis.ReadoutFacts.phi_smooth hS hj).mono
            (readout_window_subset_Iwin hS hj hjl)
    varpi_nonneg := readout_tiltAmplitude_nonneg hS hP hN1
    cLam_nonneg := hP.cLam_pos.le
    sStar_nonneg := hP.sStar_pos.le
    zPlus_nonneg := readout_zPlus_nonneg hP
    eps_nonneg := h.eps_pos.le
    P_end_nonneg := fun q hq ↦ by
      change 0 ≤ S.Pamp q (S.tB q)
      have hΘ := hS.theta_neg hq (readout_tB_mem_Iwin hS hq)
      rw [SkeletonReadout.Pamp]
      linarith
    tIn_lt_tA := fun l hl ↦ (readout_stage_times hS hl).1
    tA_lt_t1 := fun l hl ↦ (readout_stage_times hS hl).2.1
    t1_lt_tB := fun l hl ↦ (readout_stage_times hS hl).2.2.1
    eta_smooth := hP.eta_smooth
    eta2_smooth := hP.eta2_smooth
    eta_dom := fun j x ↦ by
      have h1 := hη j x
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hnu j).1
    eta2_dom := fun j x ↦ by
      have h1 := hη2 j x
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (hnu j).2
    sig0_sq := by
      change S.sigma 0 ^ 2 = P.A0
      rw [hS.sigma_zero, DesignParams.sigma0, Real.sq_sqrt (le_trans zero_le_one hP.one_le_A0)]
    Nsch_nonneg := fun q ↦ readout_N_nonneg P (le_trans zero_le_one hN1) q
    NP_le := facts_of_std_NP_le hS h.valid hN1
    A0_small := sched_A0_small h hsched
    Omega_blend_small := fun l hl t ht ↦
      (readout_acc_blend_small hS (by omega : 2 ≤ l) ht).2
    phi_one_GB := facts_of_std_phi_one_GB hS
    Gam_one_eq := by rfl
    X_one_eq := by rfl
    Lambda1_ge := h.compatible.Lambda1_ge
    varpi_one_eq := by rfl
    angle_ode := facts_of_std_angle_ode h417
    rho_ode := facts_of_std_rho_ode h417
    zetaAbs_eq_exp := fun l q hq hql t ht ↦ by
      change ‖S.zeta q t‖ = Real.exp (S.rho q t)
      have h1 := (hS.zeta_window (le_trans one_le_two hq)
        (readout_window_subset_Iwin hS (le_trans one_le_two hq) hql ht)).1
      rw [SkeletonReadout.rho, Real.exp_log (lt_of_lt_of_le h.valid.zetaLo_pos h1)]
    Omega_ode := fun l p hp hpl t ht ↦ by
      have h1 := (h417 l (by omega)).2.2.2.2.1.1 p hp (by omega) t ht
      refine h1.congr_deriv ?_
      change _ = -(S.Aamp P N1 p t * Real.sin (S.tilt p t))
      ring
    phi_split := facts_of_std_phi_split S
    Ninv_nonneg := fun q ↦ inv_nonneg.mpr (readout_N_nonneg P (le_trans zero_le_one hN1) q)
    Ninv_le := facts_of_std_Ninv_le h hN1
    P_ode := fun l q hq hql t ht ↦ by
      obtain ⟨h1, h2⟩ := (h417 l (by omega)).2.2.2.1 q hq (by omega) t ht
      refine h1.congr_deriv ?_
      change _ = -((N P N1 q)⁻¹ * S.calG P N1 k q t * ‖S.zeta q t‖⁻¹ * S.Omega q t)
      rw [h2]
      ring
    G_one := facts_of_std_G_one hS hP
    zetaAbs_one := fun l hl t ht ↦
      hS.zeta_one_unit (readout_window_subset_Iwin hS le_rfl hl ht)
    phi_zero_G := facts_of_std_phi_zero_G hS h.valid
    phi_zero_Bl12 := facts_of_std_phi_zero_Bl12 h417
    phi_S1 := facts_of_std_phi_S1 hS h417
    phi_S := facts_of_std_phi_S hS h417
    blend_ode := fun l hl t ht ↦ by
      have h1 := ((h417 l (by omega)).2.2.2.2.2.1.1 (by omega)).2.2.1 t ht
      have e : S.tilt (l - 1) = S.phi (l - 1) :=
        funext fun t ↦ by rw [SkeletonReadout.tilt, ite_eq_right (by omega)]
      change HasDerivWithinAt (S.tilt (l - 1)) _ (Icc (S.tA l) (S.tOne l)) t
      rw [e]
      refine h1.congr_deriv ?_
      obtain ⟨ht1, ht2⟩ : S.tA l ≤ t ∧ t ≤ S.tOne l := ht
      have hts := readout_stage_times hS (by omega : 1 ≤ l)
      exact readout_blend_value_eq S P N1 k l t hl fun i hi hil ↦
        readout_ramp_eq_one_of_lt hS (l := l) hi (by omega)
          ⟨by linarith [hts.1], by linarith [hts.2.2.1]⟩
    phi_top_GB := fun l _ t _ ↦ by
      change S.tilt l t = S.tilt (l - 1) t + S.vartheta l t
      rw [SkeletonReadout.vartheta]
      ring
    Y_ode := fun l hl t ht ↦ by
      obtain ⟨h1, h2, h3⟩ := (h417 l hl).2.2.2.2.2.2.2 t ht
      refine h1.congr_deriv ?_
      change _ =
          (BoussinesqBlowup.Layer.ampGen (S.calG P N1 k l t / (S.sigma (l - 1) * ‖S.zeta l t‖))
        (S.sigma (l - 1) * ‖S.zeta l t‖ * Real.sin (S.tilt l t))) (S.Ytop P N1 l t)
      rw [Mat2.ofEntries_antidiag, h2, h3, SkeletonReadout.tilt, ite_eq_right (by omega)]
    theta0_sum := facts_of_std_theta0_sum hS
    theta_sum := fun l p k' _ hpk _ t _ ↦ by
      change S.thetaPair p k' t = ∑ q ∈ Finset.Icc (p + 1) k', S.vartheta q t
      simp only [SkeletonReadout.thetaPair, SkeletonReadout.vartheta]
      exact (readout_sum_telescope (fun q ↦ S.tilt q t) hpk).symm
    A_eq := fun l q hq _ t _ ↦ by
      change S.Aamp P N1 q t = N P N1 q * ‖S.zeta q t‖ * S.Pamp q t
      rw [SkeletonReadout.Aamp, ite_eq_right (Nat.one_le_iff_ne_zero.mp hq)]
    G_eq := facts_of_std_G_eq hS
    psi_zero_1 := fun t ht ↦
      hS.psi_zero_early ⟨le_trans (le_trans zero_le_one (readout_one_le_tIn hS le_rfl)) ht.1,
        ht.2⟩
    psi_eq_GB := fun l _ t _ ↦ by
      change S.psi t = S.thetaPair 0 (l - 1) t - S.tilt (l - 1) t
      simp only [SkeletonReadout.thetaPair, SkeletonReadout.tilt]
      split_ifs <;> ring
    psi_eq_S := fun l _ t _ ↦ by
      change S.psi t = S.thetaPair 0 l t - S.tilt l t
      simp only [SkeletonReadout.thetaPair, SkeletonReadout.tilt]
      split_ifs <;> ring
    zeta1T1_le := fun l hl ↦ readout_zeta1T1_le' hS hl
    lam_le := facts_of_std_lam_le hS hP hN1
    lam_one_le := facts_of_std_lam_one_le hS hP
    zPlus_le_half := h.compatible.zPlus_le.trans (by norm_num)
    Z1_size := readout_Z1_size hS h.valid hP h.compatible
    Gam_le_X := sched_Gam_le_X h hsched hΛ
    s_sig_le_Gam := sched_s_sig_le_Gam h hsched
    sig_steer_le_X := sched_sig_steer_le_X h hsched
    sig_le_eps_sig_succ := sched_sig_le_eps_sig_succ h hsched
    Gam_le_eps_Gam_succ := sched_Gam_le_eps_Gam_succ h hsched
    sig_sum_le := sched_sig_sum_le h hsched
    sig_s_sum_le := sched_sig_s_sum_le h hN1 hsched
    s_sig_sq_sum_le := sched_s_sig_sq_sum_le h hN1 hsched
    Gam_le_eps_X := sched_Gam_le_eps_X h hsched
    eps_le_one := (readout_eps_le_quarter h).trans (by norm_num)
    eps_gauge := hgauge
    kap_sum_le := sched_kap_sum_le h hsched
    s_tail_le := sched_s_tail_le h hN1 hsched
    sig_sum_prev_le := sched_sig_sum_prev_le_quarter h hsched4
    sHat_sum_le := fun p kk l hpk ↦ by
      change _ ≤ (1 + 4 * ε) * S.sTilt P N1 k (p + 1)
      exact (sched_sHat_sum_le h hN1 hsched p kk l hpk).trans
        (mul_le_mul_of_nonneg_right (by linarith [h.eps_pos.le]) (sched_sTilt_nonneg h hN1 _))
    s_sig_sq_sum_le_Gam := sched_s_sig_sq_sum_le_Gam h hN1 hsched
    s_le_eps := sched_s_le_eps h hsched
    s_le_eps_steer := sched_s_le_eps_steer h hsched
    varpi_le_eps := sched_varpi_le_eps h hsched
    steer_le_eps := sched_steer_le_eps h hsched
    frak_s_le := sched_frak_s_le h hN1 hsched
    X_le_eps_X_succ := sched_X_le_eps_X_succ h hsched
    sStar_pos := hP.sStar_pos
    sStar_le_one := hP.sStar_lt_one.le
    clockQuot_le_eps_steer := sched_clockQuot_le_eps_steer h hsched
    ampE2_sum_small := sched_ampE2_sum_small h hsched }

section OrderZeroPack
open Real

/-- A smooth function bounded by `S` is laddered at order zero. -/
private theorem isLaddered_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : ℕ → ℝ}
    {t₁ t₂ : ℝ} {f : ℝ → E} {S : ℝ} {X a : ℕ → ℝ} {l : ℕ}
    (hf : ContDiffOn ℝ ∞ f (Icc t₁ t₂)) (hS : ∀ t ∈ Icc t₁ t₂, ‖f t‖ ≤ S) :
    IsLaddered C 0 t₁ t₂ f S X a l :=
  ⟨hf, hS, fun k hk hk0 ↦ absurd hk0 (by omega)⟩

/-- The tilt reading of a layer is its tilt. -/
private theorem zero_tilt_of_ne_zero (S : SkeletonReadout) {j : ℕ} (hj : j ≠ 0) :
    S.tilt j = S.phi j := by
  funext t; simp [SkeletonReadout.tilt, hj]

/-- The tilt reading of the base is `-ψ`. -/
private theorem zero_tilt_zero (S : SkeletonReadout) : S.tilt 0 = fun t ↦ -S.psi t := by rfl

/-- Tilts are smooth on each later stage window. -/
private theorem zero_phi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j l : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) : ContDiffOn ℝ ∞ (S.phi j) (Icc (S.tIn l) (S.tB l)) :=
  (StageAnalysis.ReadoutFacts.phi_smooth hS hj).mono (readout_window_subset_Iwin hS hj hjl)

/-- Covectors are smooth on each later stage window. -/
private theorem zero_zeta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j l : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) : ContDiffOn ℝ ∞ (S.zeta j) (Icc (S.tIn l) (S.tB l)) :=
  (StageAnalysis.ReadoutFacts.zeta_smooth hS hj).mono (readout_window_subset_Iwin hS hj hjl)

/-- Amplitudes `Θ_j` are smooth on each later stage window. -/
private theorem zero_Theta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j l : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) : ContDiffOn ℝ ∞ (S.Theta j) (Icc (S.tIn l) (S.tB l)) :=
  (StageAnalysis.ReadoutFacts.Theta_smooth hS hj).mono (readout_window_subset_Iwin hS hj hjl)

/-- Vorticity amplitudes are smooth on each later stage window. -/
private theorem zero_Omega_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j l : ℕ} (hj : 1 ≤ j)
    (hjl : j ≤ l) : ContDiffOn ℝ ∞ (S.Omega j) (Icc (S.tIn l) (S.tB l)) :=
  (StageAnalysis.ReadoutFacts.Omega_smooth hS hj).mono (readout_window_subset_Iwin hS hj hjl)

/-- The stirring angle is smooth on each stage window. -/
private theorem zero_psi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l) :
    ContDiffOn ℝ ∞ S.psi (Icc (S.tIn l) (S.tB l)) :=
  (readout_acc_psi_smooth hS).mono (readout_window_subset_Ico hS hl)

/-- Tilt readings are smooth on each stage window. -/
private theorem zero_tilt_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {j l : ℕ} (hl : 1 ≤ l)
    (hjl : j ≤ l) : ContDiffOn ℝ ∞ (S.tilt j) (Icc (S.tIn l) (S.tB l)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; rw [zero_tilt_zero]; exact (zero_psi_smooth hS hl).neg
  · rw [zero_tilt_of_ne_zero S (by omega)]; exact zero_phi_smooth hS hj hjl

/-- Covectors do not vanish on later stage windows, by the covector window. -/
private theorem zero_zeta_ne {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid) {j l : ℕ}
    (hj : 1 ≤ j) (hjl : j ≤ l) : ∀ t ∈ Icc (S.tIn l) (S.tB l), S.zeta j t ≠ 0 := fun t ht h0 ↦ by
  have hlo := (hS.zeta_window hj (readout_window_subset_Iwin hS hj hjl ht)).1
  rw [h0, norm_zero] at hlo
  exact absurd hlo (not_le.mpr hW.zetaLo_pos)

/-- Covector lengths are smooth on later stage windows. -/
private theorem zero_zetaAbs_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid) {j l : ℕ}
    (hj : 1 ≤ j) (hjl : j ≤ l) : ContDiffOn ℝ ∞ (fun t ↦ ‖S.zeta j t‖) (Icc (S.tIn l) (S.tB l)) :=
  (zero_zeta_smooth hS hj hjl).norm ℝ (zero_zeta_ne hS hW hj hjl)

/-- Gradient amplitudes are smooth on later stage windows. -/
private theorem zero_Aamp_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid) {j l : ℕ}
    (hjl : j ≤ l) : ContDiffOn ℝ ∞ (S.Aamp P N1 j) (Icc (S.tIn l) (S.tB l)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    exact (contDiffOn_const (c := P.A0)).congr fun t _ ↦ by simp [SkeletonReadout.Aamp]
  · have e : S.Aamp P N1 j = fun t ↦ N P N1 j * ‖S.zeta j t‖ * S.Pamp j t := by
      funext t; simp [SkeletonReadout.Aamp, show j ≠ 0 by omega]
    rw [e]
    refine (contDiffOn_const.mul (zero_zetaAbs_smooth hS hW hj hjl)).mul ?_
    exact (zero_Theta_smooth hS hj hjl).neg.congr fun t _ ↦ by simp [SkeletonReadout.Pamp]

/-- Ramps are smooth on any set. -/
private theorem zero_ramp_smooth {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (hP : P.Admissible) (j : ℕ) (s : Set ℝ) :
    ContDiffOn ℝ ∞ (S.ramp P N1 k j) s := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    exact (contDiffOn_const (c := (1 : ℝ))).congr fun t _ ↦ by simp [SkeletonReadout.ramp]
  · have e : S.ramp P N1 k j = fun t ↦ P.eta (S.Gam P N1 k j * (t - S.tIn j)) := by
      funext t; simp [SkeletonReadout.ramp, show j ≠ 0 by omega]
    rw [e]
    exact (hP.eta_smooth.comp (by fun_prop)).contDiffOn

/-- Row `E1` at order zero. -/
private theorem zero_E1 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ}
    (hZ : SizesZ1 W P N1 k S l) (C X : ℕ → ℝ) :
    RowE1 W C 0 l (S.tIn l) (S.tB l) X S.sigma (S.sTilt P N1 k) S.vartheta := by
  intro q hq hql
  refine isLaddered_zero ?_ fun t ht ↦ ?_
  · have e : S.vartheta q = fun t ↦ S.phi q t - S.phi (q - 1) t := by
      funext t
      change S.tilt q t - S.tilt (q - 1) t = _
      rw [zero_tilt_of_ne_zero S (by omega), zero_tilt_of_ne_zero S (by omega)]
    rw [e]
    exact (zero_phi_smooth hS (by omega) hql).sub (zero_phi_smooth hS (by omega) (by omega))
  · have hpos : 0 < S.vartheta q t :=
      readout_acc_vartheta_pos hS hq (readout_window_subset_Iwin hS (by omega) hql ht)
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact (hZ q hq hql t ht).2

/-- Row `E2rho` at order zero. -/
private theorem zero_E2rho {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid)
    (hε : ε ≤ 1 / 4) {l : ℕ} (C X : ℕ → ℝ) :
    RowE2rho W C 0 l (S.tIn l) (S.tB l) X S.sigma (S.Gam P N1 k) S.rho := by
  intro q hq hql
  have hq1 : 1 ≤ q := by omega
  refine isLaddered_zero ?_ fun t ht ↦ ?_
  · exact ((zero_zetaAbs_smooth hS hW hq1 hql).log fun t ht ↦
      (norm_ne_zero_iff.mpr (zero_zeta_ne hS hW hq1 hql t ht))).congr fun t _ ↦ rfl
  · have hhi := (hS.zeta_window hq1 (readout_window_subset_Iwin hS hq1 hql ht)).2
    have hlo' := (hS.zeta_window_eps hq1 (readout_window_subset_Iwin hS hq1 hql ht)).1
    have hzpos : 0 < ‖S.zeta q t‖ := by linarith
    have hup : S.rho q t ≤ W.rhoPlus := Real.log_le_log hzpos hhi
    have hdown : -W.rhoPlus ≤ S.rho q t := by
      have h34 : (3 : ℝ) / 4 ≤ ‖S.zeta q t‖ := by linarith
      have hlog : Real.log (3 / 4) ≤ S.rho q t := Real.log_le_log (by norm_num) h34
      have hhi' : Real.log (3 / 2) ≤ W.rhoPlus :=
        Real.log_le_log (by norm_num) hW.zetaHi_gt.le
      have hprod : 0 ≤ Real.log (3 / 4) + Real.log (3 / 2) := by cega
      linarith
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hdown, hup⟩

/-- Row `E2zeta` at order zero. -/
private theorem zero_E2zeta {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid) {l : ℕ}
    (hZ : SizesZ2 W ε S l) (C X : ℕ → ℝ) :
    RowE2zeta W C 0 l (S.tIn l) (S.tB l) X S.sigma (S.Gam P N1 k) (fun q t ↦ ‖S.zeta q t‖) := by
  intro q hq hql
  have hq1 : 1 ≤ q := by omega
  refine ⟨isLaddered_zero (zero_zetaAbs_smooth hS hW hq1 hql) fun t ht ↦ ?_,
    isLaddered_zero ?_ fun t ht ↦ ?_⟩
  · rw [norm_norm]; exact (hZ.1 q hq hql t ht).2.2.1
  · exact ((zero_zetaAbs_smooth hS hW hq1 hql).inv fun t ht ↦
      norm_ne_zero_iff.mpr (zero_zeta_ne hS hW hq1 hql t ht)).congr fun t _ ↦ rfl
  · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact (hZ.1 q hq hql t ht).2.2.2

/-- Row `E3` at order zero. -/
private theorem zero_E3 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ}
    (hZ : SizesZ3 W P ε N1 S l) (C X : ℕ → ℝ) :
    RowE3 ε C 0 l (S.tIn l) (S.tB l) X S.sigma S.tB S.Pamp := by
  intro q hq hql
  refine isLaddered_zero ?_ fun t ht ↦ ?_
  · exact (zero_Theta_smooth hS hq (by omega)).neg.congr fun t _ ↦ by rfl
  · obtain ⟨hpos, hle⟩ := (hZ q hq hql).2.1 t ht
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hle

/-- Row `E4` at order zero. -/
private theorem zero_E4 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid) {l : ℕ}
    (hZ : SizesZ4 W ε S l) (C X : ℕ → ℝ) :
    RowE4 W C 0 l (S.tIn l) (S.tB l) X S.sigma S.Omega := by
  intro p hp hpl
  refine isLaddered_zero (zero_Omega_smooth hS hp (by omega)) fun t ht ↦ ?_
  obtain ⟨hhold, -, hafter, -⟩ := hZ p hp hpl t ht
  rcases le_or_gt (S.tA (p + 1)) t with hA | hA
  · exact hafter hA
  · have hCW : 0 ≤ W.CW := by linarith [hW.CW_gt, hW.vbar_gt]
    have hσ : 0 ≤ W.CW * S.sigma p := mul_nonneg hCW (hS.sigma_pos p).le
    have hpl' : l = p + 1 := by
      by_contra hne
      have h2 : p + 2 ≤ l := by omega
      have h := TimeRegularity.SizesZ2Closed.tIn_mono hS (by omega : 1 ≤ p + 2) h2
      have h4 := (readout_stage_times hS (by omega : 1 ≤ p + 1)).2.2.2.1
      have h5 := (readout_stage_times hS (by omega : 1 ≤ p + 1)).2.2.1
      have h6 := (readout_stage_times hS (by omega : 1 ≤ p + 1)).2.1
      have : S.tIn l ≤ t := ht.1
      linarith
    have hB : S.tB p = S.tIn (p + 1) := (readout_stage_times hS hp).2.2.2.1
    have hmem : t ∈ Icc (S.tB p) (S.tA (p + 1)) := ⟨by rw [hB, ← hpl']; exact ht.1, hA.le⟩
    rw [hhold hmem, norm_zero]
    exact hσ

/-- Row `E5` at order zero. -/
private theorem zero_E5 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l)
    (hZ : SizesZ5 W P ε N1 k S l) (C X : ℕ → ℝ) :
    RowE5 W P ε C 0 l S.tIn S.tA S.tOne S.tB X (S.sTilt P N1 k) (S.varpi P N1 k) S.tilt := by
  obtain ⟨h1, h2, h3, _, _⟩ := readout_stage_times hS hl
  have hG : Icc (S.tIn l) (S.tA l) ⊆ Icc (S.tIn l) (S.tB l) := Icc_subset_Icc le_rfl (by linarith)
  have hBl : Icc (S.tA l) (S.tOne l) ⊆ Icc (S.tIn l) (S.tB l) :=
    Icc_subset_Icc h1.le (by linarith)
  have hSw : Icc (S.tOne l) (S.tB l) ⊆ Icc (S.tIn l) (S.tB l) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hold : ContDiffOn ℝ ∞ (S.tilt (l - 1)) (Icc (S.tIn l) (S.tB l)) :=
    zero_tilt_smooth hS hl (by omega)
  have htop : ContDiffOn ℝ ∞ (S.tilt l) (Icc (S.tIn l) (S.tB l)) := zero_tilt_smooth hS hl le_rfl
  obtain ⟨zG, zB12, zB3, zS2, zS1⟩ := hZ
  refine ⟨isLaddered_zero (hold.mono hG) fun t ht ↦ ?_,
    fun hl2 ↦ isLaddered_zero (hold.mono hBl) fun t ht ↦ ?_,
    fun hl3 ↦ isLaddered_zero (hold.mono hBl) fun t ht ↦ zB3 hl3 t ht,
    fun hl2 ↦ isLaddered_zero (htop.mono hSw) fun t ht ↦ ((zS2 hl2).1 t ht).1,
    fun hl1 ↦ isLaddered_zero (htop.mono hSw) fun t ht ↦ ((zS1 hl1) t ht).2.2⟩
  · rw [zG t ht, norm_zero]
  · rw [zB12 hl2 t ht, norm_zero]

/-- Row `E6` at order zero. -/
private theorem zero_E6 {W : StageWindows} {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ}
    (hl : 1 ≤ l) (hZ : SizesZ6 W P B ε N1 k S l) (C X : ℕ → ℝ) :
    RowE6 W C 0 l (S.tIn l) (S.tB l) X S.Pamp (S.Ytop P N1) := by
  refine ⟨?_, fun t ht ↦ (hZ.1 t ht).1.trans (hZ.1 t ht).2.1, fun k hk hk0 ↦ absurd hk0 (by omega)⟩
  have e : S.Ytop P N1 l = fun t ↦
      S.Theta l t • e 0 + (S.sigma (l - 1) * S.Omega l t / N P N1 l) • e 1 := by rfl
  rw [e]
  exact ((zero_Theta_smooth hS hl le_rfl).smul contDiffOn_const).add
    (((contDiffOn_const.mul (zero_Omega_smooth hS hl le_rfl)).div_const _).smul contDiffOn_const)

/-- Row `E7theta` at order zero. -/
private theorem zero_E7theta {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid)
    (hP : P.Admissible) {l : ℕ} (hl : 1 ≤ l) (hZ : SizesZ7 W P ε N1 k S l)
    (hs : ∀ j, 0 ≤ S.sTilt P N1 k j) (C X : ℕ → ℝ) :
    RowE7theta W P ε C 0 l (S.tIn l) (S.tB l) X S.sigma (S.sTilt P N1 k) S.thetaPair := by
  intro p kk hpk hkl
  refine isLaddered_zero ?_ fun t ht ↦ ?_
  · have e : S.thetaPair p kk = fun t ↦ S.tilt kk t - S.tilt p t := by funext t; rfl
    rw [e]
    exact (zero_tilt_smooth hS hl hkl).sub (zero_tilt_smooth hS hl (by omega))
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      obtain ⟨hlo, hhi⟩ := (hZ t ht).2 kk (by omega) hkl
      rw [ite_eq_left rfl, Real.norm_eq_abs, abs_of_nonneg (hP.sStar_pos.le.trans hlo)]
      exact hhi
    · obtain ⟨hlo, hhi⟩ := (hZ t ht).1 p kk hp hpk hkl
      rw [ite_eq_right (by omega), Real.norm_eq_abs,
        abs_of_nonneg ((mul_nonneg hW.cvth_pos.le (hs _)).trans hlo)]
      exact hhi

/-- Row `E7A` at order zero. -/
private theorem zero_E7A {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid)
    (hε : ε ≤ 1) {l : ℕ} (hZ : SizesZ8 P ε N1 S l) (C X : ℕ → ℝ) :
    RowE7A W ε C 0 l (S.tIn l) (S.tB l) X S.sigma (S.Gam P N1 k) (S.Aamp P N1) := by
  intro q hq hql
  refine isLaddered_zero (zero_Aamp_smooth hS hW (by omega)) fun t ht ↦ ?_
  obtain ⟨hlo, hhi⟩ := (hZ q hq hql).1 t ht
  have h0 : 0 ≤ S.Aamp P N1 q t :=
    le_trans (mul_nonneg (by simp [Window.relTol]; linarith) (sq_nonneg _)) hlo
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  simpa [Window.relTol] using hhi

/-- Row `E7G` at order zero. -/
private theorem zero_E7G {W : StageWindows} {P : DesignParams} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hW : W.Valid)
    (hP : P.Admissible) (hε0 : 0 ≤ ε) {l : ℕ} (hl : 1 ≤ l) (hZ : SizesZ9 P ε N1 k S l)
    (C X : ℕ → ℝ) :
    RowE7G W ε C 0 l (S.tIn l) (S.tB l) X S.sigma (S.Gam P N1 k) (S.calG P N1 k) := by
  intro q hq hql
  have hσ : ∀ j, 0 < S.sigma j := hS.sigma_pos
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun j _ _ ↦ ?_, fun _ ↦ by
      simpa [TimeRegularity.epsGPrev] using hε0,
    by simp [TimeRegularity.epsGOld, hε0], fun _ _ ↦ rfl, isLaddered_zero ?_ fun t ht ↦ ?_⟩
  · exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one hε0) (zero_le_one.trans hW.Cvth_gt.le))
      (div_nonneg (hσ _).le (hσ _).le)
  · have e : S.calG P N1 k q = fun t ↦ ∑ i ∈ Finset.range q,
        S.ramp P N1 k i t * S.Aamp P N1 i t * Real.sin (S.thetaPair i q t) := by rfl
    rw [e]
    refine ContDiffOn.sum fun i hi ↦ ?_
    have hiq : i < q := Finset.mem_range.mp hi
    refine ((zero_ramp_smooth hP i _).mul (zero_Aamp_smooth hS hW (by omega))).mul ?_
    exact ((zero_tilt_smooth hS hl hql).sub (zero_tilt_smooth hS hl (by omega))).sin
  · obtain ⟨hpos, hle, -⟩ := hZ q hq hql t ht
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hle

/-- Row `E7psi` at order zero. -/
private theorem zero_E7psi {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 1 ≤ l)
    (hZ : sizes_Z10 W P S l) (C X : ℕ → ℝ) :
    RowE7psi P C 0 l (S.tIn l) (S.tB l) X (S.varpi P N1 k) S.psi :=
  isLaddered_zero (zero_psi_smooth hS hl) fun t ht ↦ (hZ t ht).2

/-- All rows of the readout run at order zero, from the Lemma S facts, `ε ≤ 1/4` and the size
bounds. -/
theorem rowsHold_zero {W : StageWindows} {A : Letters} {P : DesignParams} {B : ProfileBounds}
    {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} (H : (ofReadout W A P B ε N1 k S).Facts)
    (hS : StageAnalysis.ReadoutFacts W P ε N1 k S) (hε : ε ≤ 1 / 4)
    (hZ : ∀ l : ℕ, 1 ≤ l → Sizes W P B ε N1 k S l) (C : CSeq) :
    RowsHold ((ofReadout W A P B ε N1 k S).rowSystem H) C 0 := by
  have hW : W.Valid := H.hW
  have hP : P.Admissible := H.hP
  have hs : ∀ j, 0 ≤ S.sTilt P N1 k j := H.s_nonneg
  refine (rowsHold_iff H C 0).mpr fun l hl ↦ ?_
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10⟩ := hZ l hl
  exact ⟨zero_E1 hS z1 _ _, zero_E2rho hS hW hε _ _, zero_E2zeta hS hW z2 _ _, zero_E3 hS z3 _ _,
    zero_E4 hS hW z4 _ _, zero_E5 hS hl z5 _ _, zero_E6 hS hl z6 _ _,
    zero_E7theta hS hW hP hl z7 hs _ _, zero_E7A hS hW (by linarith) z8 _ _,
    zero_E7G hS hW hP H.eps_nonneg hl z9 _ _, zero_E7psi hS hl z10 _ _⟩

end OrderZeroPack

end MasterRun

end AffineCore
