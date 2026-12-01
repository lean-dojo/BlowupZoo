/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAnalysis.SchedFacets

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.ScheduleAuxS2
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The schedule facts S3, S6 and S9

Beyond explicit thresholds on `log N1`, the clock law gives S6
(`logGain j^4 sig (j - 2)^2 ≤ εs sig (j - 1)`, `sched_S6_at`), S3 (the tilts and tilt amplitudes are
small against `εs s*`, using `tiltAmp_le_at`) and, with S3, S9 (the closed forms and windows of the
rates and tilt amplitudes).
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleItemsS3

open ScheduleAux
open ScheduleAuxS2 (thresholdPow small_of_threshold)

/-- The threshold `1 / (5 εs)` for S9. -/
private def thresholdS9 (εs : ℝ) : ℝ := 1 / (5 * εs)

/-- Beyond some `Nstar`, the clock law with S3 implies the schedule fact S9. -/
theorem sched_S9_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) →
      SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
      SchedS9 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k)
        (tiltAmpAlong P N1 k sig) m := by
  have _hW' := hW
  refine ⟨Real.exp (thresholdS9 εs), fun N1 hN1 k _ sig m hclk hS3 ↦ ?_⟩
  have hT : 0 ≤ thresholdS9 εs := by unfold thresholdS9; positivity
  obtain ⟨h1, hlogN1⟩ := ScheduleAuxS2.first_carrier_large hT hN1
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hL1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ εs * logGain P N1 k j ∧ 1 ≤ logGain P N1 k j ∧
      0 ≤ logGain P N1 k j := by
    intro j hj
    have ha := five_log_le_logGain P N1 k j (log_N_nonneg P N1 h0 h1 j)
    have hb := log_N1_le_log_N P N1 h0 h1 j hj
    have hc : 1 / (5 * εs) ≤ Real.log N1 := hlogN1
    rw [div_le_iff₀ (by positivity)] at hc
    have hd : 1 ≤ εs * logGain P N1 k j := by nlinarith
    have he : 1 ≤ logGain P N1 k j := by nlinarith
    exact ⟨hd, he, by linarith⟩
  refine ⟨fun j hj2 hjm ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨hεL, hLge1, hL0⟩ := hL1 j (by omega)
    have hσ' : 0 < sig (j - 1) := SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)
    have hσ'' : 0 ≤ sig (j - 2) := ScheduleAuxS2.clock_pred_two_nonneg hclk j hj2 hjm
    obtain ⟨hs0, hsε, hϖ, -, -, -, -⟩ := hS3.1 j hj2 hjm
    set L := logGain P N1 k j
    have htilt : tiltAlong P N1 k sig j = stageTilt P j L (sig (j - 2)) (sig (j - 1)) := rfl
    have hrate : rateAlong P N1 k sig j = stageRate P j L (sig (j - 2)) (sig (j - 1)) := rfl
    have hLam : steerRateAlong P N1 k j = L := steerRate_eq P j hj2 L
    have hX : TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) j =
        L * rateAlong P N1 k sig j := by
      unfold TimeRegularity.rateX; rw [hLam]
    have hW' : TimeRegularity.steerWeight P.cLam P.sStar (tiltAmpAlong P N1 k sig) j =
        L * tiltAlong P N1 k sig j := by cas
    set s := tiltAlong P N1 k sig j
    set Γ := rateAlong P N1 k sig j
    have h_id : s * sig (j - 1) = L * sig (j - 2) := by
      rw [htilt]; exact stageTilt_mul_clock P j hj2 L _ _ hσ'.ne'
    have h_up : Γ ≤ L * sig (j - 2) := by
      rw [hrate]; exact stageRate_le P j hj2 L _ _ hL0 hσ'' hσ'
    have h_low6 : (1 - s ^ 2 / 6) * (L * sig (j - 2)) ≤ Γ := by
      rw [hrate, htilt]; exact stageRate_ge P j hj2 L _ _ hL0 hσ'' hσ'
    have hLσ : 0 ≤ L * sig (j - 2) := mul_nonneg hL0 hσ''
    have hs2 : s ^ 2 / 6 ≤ εs ^ 2 / 6 := by
      have : s ^ 2 ≤ εs ^ 2 := pow_le_pow_left₀ hs0.le hsε 2
      linarith
    have h_low : (1 - εs) * (L * sig (j - 2)) ≤ Γ := by
      have : (1 - εs) ≤ (1 - s ^ 2 / 6) := by nlinarith
      exact (mul_le_mul_of_nonneg_right this hLσ).trans h_low6
    have hΓ0 : 0 ≤ Γ := le_trans (mul_nonneg (by linarith) hLσ) h_low
    have h_inv : L * sig (j - 2) ≤ (1 + εs) * Γ := by
      have hA : 1 ≤ (1 + εs) * (1 - εs ^ 2 / 6) := by nlinarith
      have hB : (1 - εs ^ 2 / 6) * (L * sig (j - 2)) ≤ Γ := by
        have : (1 - εs ^ 2 / 6) ≤ (1 - s ^ 2 / 6) := by linarith
        exact (mul_le_mul_of_nonneg_right this hLσ).trans h_low6
      calc L * sig (j - 2) ≤ (1 + εs) * (1 - εs ^ 2 / 6) * (L * sig (j - 2)) :=
            le_mul_of_one_le_left hLσ hA
        _ = (1 + εs) * ((1 - εs ^ 2 / 6) * (L * sig (j - 2))) := by ring
        _ ≤ (1 + εs) * Γ := by gcongr
    refine ⟨h_id, h_up, h_low, ?_, ?_, hX, ?_, ?_, ?_, hW', ?_, ?_, ?_, ?_, ?_⟩
    · rw [h_id]; exact h_up
    · rw [h_id]; exact h_inv
    · rw [hX]
      calc L * Γ ≤ L * (L * sig (j - 2)) := by gcongr
        _ = L ^ 2 * sig (j - 2) := by ring
    · rw [hX]
      calc (1 - εs) * (L ^ 2 * sig (j - 2)) = L * ((1 - εs) * (L * sig (j - 2))) := by ring
        _ ≤ L * Γ := by gcongr
    · rw [hX]
      calc Γ = 1 * Γ := (one_mul _).symm
        _ ≤ εs * L * Γ := by gcongr
        _ = εs * (L * Γ) := by ring
    · rw [hX, hW']
      calc L * Γ ≤ L * (L * sig (j - 2)) := by gcongr
        _ = L * s * sig (j - 1) := by rw [← h_id]; ring
    · rw [hX, hW']
      calc L * s * sig (j - 1) = L * (L * sig (j - 2)) := by rw [← h_id]; ring
        _ ≤ L * ((1 + εs) * Γ) := by gcongr
        _ = (1 + εs) * (L * Γ) := by ring
    · rw [hW']
      exact le_mul_of_one_le_left hs0.le hLge1
    · rw [hW']
      calc s = 1 * s := (one_mul _).symm
        _ ≤ εs * L * s := by gcongr
        _ = εs * (L * s) := by ring
    · rw [hW', hX]; ring
  · have hΓ1 : rateAlong P N1 k sig 1 = sig 0 * Real.sin P.sStar := stageRate_one P _ _ _
    have hσ0 : sig 0 = P.sigma0 := by rw [ScheduleAuxS2.clock_zero hclk]; rfl
    have hσ0' : 0 ≤ P.sigma0 := Real.sqrt_nonneg _
    have hΛ : steerRateAlong P N1 k 1 = P.Lambda1 := by rfl
    have hX1 : TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) 1 =
        P.Lambda1 * rateAlong P N1 k sig 1 := by rfl
    obtain ⟨hlo, hhi⟩ := stageRate_one_bounds P (logGain P N1 k 1) (sig (1 - 2)) (sig 0)
      (by rw [hσ0]; exact hσ0') hP.sStar_pos
    have hr : rateAlong P N1 k sig 1 = stageRate P 1 (logGain P N1 k 1) (sig (1 - 2)) (sig 0) := rfl
    rw [← hr, hσ0] at hlo hhi
    refine ⟨by rw [hΓ1, hσ0], by nlinarith [hlo], hhi, hX1, ?_⟩
    rw [hX1]
    exact mul_le_mul_of_nonneg_left hhi hP.Lambda1_pos.le

/-- From `σ^2 ≤ C Nj^b`, `σ^2 ≤ C e^{b log Nj}`. -/
private theorem clock_upper_exp_sq (C Nj σ b : ℝ) (hN : 0 < Nj) (h : σ ^ 2 ≤ C * Nj ^ b) :
    σ ^ 2 ≤ C * Real.exp (b * Real.log Nj) := by
  rw [Real.rpow_def_of_pos hN, mul_comm (Real.log Nj)] at h
  exact h

/-- The threshold on `log N1` for S6. -/
def thresholdS6 (W : StageWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (max 2 ((Q P 2 : ℝ)))
    (max (thresholdPow ((Q P 2 : ℝ) ^ 8 * P.A0) (1 / 16) (εs * Real.sqrt W.cSig) 4)
      (thresholdPow (256 * W.CSig) (1 / 16) (εs * Real.sqrt W.cSig) 16))

/-- Beyond the S6 threshold, `logGain j^4 sig (j - 2)^2 ≤ εs sig (j - 1)` for `2 ≤ j ≤ m`. -/
private theorem sched_S6_at {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ}
    {m : ℕ} (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (hk : KAdmissible P k) (h1 : 1 ≤ N1)
    (hy : thresholdS6 W P εs ≤ Real.log N1) (hclk : SchedClockLaw W P N1 sig (m - 1)) (j : ℕ)
    (hj2 : 2 ≤ j) (hjm : j ≤ m) : logGain P N1 k j ^ 4 * sig (j - 2) ^ 2 ≤ εs * sig (j - 1) := by
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hq : 200 ≤ P.q0 := hP.q0_large
  have hc : 0 < W.cSig := Real.exp_pos _
  have hC : 0 < W.CSig := by
    unfold StageWindows.CSig
    exact mul_pos (by linarith [hW.zetaHi_gt]) (Real.exp_pos _)
  have hA0 : 0 < P.A0 := zero_lt_one.trans_le hP.one_le_A0
  have hsc : 0 < Real.sqrt W.cSig := Real.sqrt_pos.2 hc
  have hQ2pos : 0 < (Q P 2 : ℝ) := by
    have : 0 < Q P 2 := by unfold Q; omega
    exact_mod_cast this
  have hy2 : 2 ≤ Real.log N1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hy
  have hyQ : (Q P 2 : ℝ) ≤ Real.log N1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hy
  have hyA : thresholdPow ((Q P 2 : ℝ) ^ 8 * P.A0) (1 / 16) (εs * Real.sqrt W.cSig) 4 ≤
      Real.log N1 :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hyB : thresholdPow (256 * W.CSig) (1 / 16) (εs * Real.sqrt W.cSig) 16 ≤ Real.log N1 :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have hσ' : 0 < sig (j - 1) := SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)
  have hwin' := (hclk.2 (j - 1) (by omega) (by omega)).2.1
  have hNpos : ∀ i : ℕ, 0 < N P N1 i := fun i ↦ zero_lt_one.trans_le (one_le_N P N1 h0 h1 i)
  have hlow := clock_lower_exp W.cSig (N P N1 (j - 1)) (sig (j - 1)) beta hc.le
      (hNpos _) hσ'.le hwin'
  rcases Nat.lt_or_ge j 3 with hlt | hge
  · have hj : j = 2 := by omega
    subst hj
    have hs0 : sig (2 - 2) = Real.sqrt P.A0 := ScheduleAuxS2.clock_zero hclk
    have hN1 : N P N1 (2 - 1) = N1 := rfl
    rw [hN1] at hlow
    have hL : logGain P N1 k 2 ≤ (Q P 2 : ℝ) ^ 2 * Real.log N1 :=
      logGain_le_Qsq_log_pred P N1 k hk hq h0 h1 0
    have hL0 : 0 ≤ logGain P N1 k 2 :=
      le_trans (mul_nonneg (by norm_num) (log_N_nonneg P N1 h0 h1 2))
        (five_log_le_logGain P N1 k 2 (log_N_nonneg P N1 h0 h1 2))
    have hsmall := small_of_threshold ((Q P 2 : ℝ) ^ 8 * P.A0) (1 / 16) (εs * Real.sqrt W.cSig)
      (Real.log N1) 4 (mul_pos (pow_pos hQ2pos 8) hA0) (by norm_num) (mul_pos hε hsc) hyA
    rw [hs0, Real.sq_sqrt (zero_le_one.trans hP.one_le_A0)]
    calc logGain P N1 k 2 ^ 4 * P.A0 ≤ ((Q P 2 : ℝ) ^ 2 * Real.log N1) ^ 4 * P.A0 := by gcongr
      _ = ((Q P 2 : ℝ) ^ 8 * P.A0 * Real.log N1 ^ 4 * Real.exp (-(1 / 16 * Real.log N1))) *
            Real.exp (beta / 2 * Real.log N1) := by
          rw [mul_assoc _ (Real.exp _), ← Real.exp_add, beta]
          rw [show -(1 / 16 * Real.log N1) + 1 / 8 / 2 * Real.log N1 = 0 by ring, Real.exp_zero]
          ring
      _ ≤ (εs * Real.sqrt W.cSig) * Real.exp (beta / 2 * Real.log N1) := by gcongr
      _ = εs * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1)) := by ring
      _ ≤ εs * sig (2 - 1) := by gcongr
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have e1 : i + 3 - 1 = i + 2 := by omega
    have e2 : i + 3 - 2 = i + 1 := by omega
    rw [e1] at hlow hσ' ⊢
    rw [e2]
    have hσ''pos : 0 < sig (i + 1) := SchedClockLaw.pos hclk (j := i + 1) (by omega) (by omega)
    have hwin'' := (hclk.2 (i + 1) (by omega) (by omega)).2.2
    have hup := clock_upper_exp_sq W.CSig (N P N1 (i + 1)) (sig (i + 1)) beta (hNpos _) hwin''
    set x := Real.log (N P N1 (i + 1))
    have hxy : Real.log N1 ≤ x := log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)
    have hx0 : 0 ≤ x := le_trans (by norm_num) (hy2.trans hxy)
    have hL := ScheduleAuxS2.logGain_le_four_pow P N1 k hk hq h0 h1 hyQ hy2 i
    have hL0 : 0 ≤ logGain P N1 k (i + 3) :=
      le_trans (mul_nonneg (by norm_num) (log_N_nonneg P N1 h0 h1 (i + 3)))
        (five_log_le_logGain P N1 k (i + 3) (log_N_nonneg P N1 h0 h1 (i + 3)))
    have hl2 : Real.log (N P N1 (i + 2)) = (Q P (i + 2) : ℝ) * x := log_N_add_two P N1 i
    have hQ3 : (3 : ℝ) ≤ (Q P (i + 2) : ℝ) := by
      have : 3 ≤ Q P (i + 2) := by unfold Q; omega
      exact_mod_cast this
    have hexp : Real.exp (beta / 2 * (3 * x)) ≤
        Real.exp (beta / 2 * Real.log (N P N1 (i + 2))) := by
      rw [hl2]
      apply Real.exp_le_exp.2
      have hb : (0 : ℝ) ≤ beta / 2 := by unfold beta; norm_num
      apply mul_le_mul_of_nonneg_left _ hb
      exact mul_le_mul_of_nonneg_right hQ3 hx0
    have hsmall := small_of_threshold (256 * W.CSig) (1 / 16) (εs * Real.sqrt W.cSig) x 16
      (mul_pos (by norm_num) hC) (by norm_num) (mul_pos hε hsc) (hyB.trans hxy)
    calc logGain P N1 k (i + 3) ^ 4 * sig (i + 1) ^ 2
        ≤ (4 * x ^ 4) ^ 4 * (W.CSig * Real.exp (beta * x)) := by gcongr
      _ = (256 * W.CSig * x ^ 16 * Real.exp (-(1 / 16 * x))) * Real.exp (beta / 2 * (3 * x)) := by
          rw [mul_assoc _ (Real.exp _), ← Real.exp_add, beta]
          rw [show -(1 / 16 * x) + 1 / 8 / 2 * (3 * x) = 1 / 8 * x by ring]
          ring
      _ ≤ (εs * Real.sqrt W.cSig) * Real.exp (beta / 2 * (3 * x)) := by gcongr
      _ ≤ (εs * Real.sqrt W.cSig) * Real.exp (beta / 2 * Real.log (N P N1 (i + 2))) := by gcongr
      _ = εs * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log (N P N1 (i + 2)))) := by ring
      _ ≤ εs * sig (i + 2) := by gcongr

/-- Beyond some `Nstar`, the clock law implies the schedule fact S6. -/
theorem sched_S6_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) → SchedS6 P εs N1 k sig m := by
  have _hε2' := hε2
  refine ⟨Real.exp (thresholdS6 W P εs), fun N1 hN1 k hk sig m hclk ↦ ?_⟩
  have hT1 : 1 ≤ thresholdS6 W P εs :=
    (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨h1, hy⟩ := ScheduleAuxS2.first_carrier_large (zero_le_one.trans hT1) hN1
  exact fun j hj2 hjm ↦ sched_S6_at hW hP hε hk h1 hy hclk j hj2 hjm

/-- The size `εs s* / (1 + CS + |Cphi| + 2 Cvth)` the tilt amplitudes must stay below for S3. -/
def smallS3 (W : StageWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  εs * P.sStar / (1 + W.CS + |W.Cphi| + 2 * W.Cvth)

/-- The threshold on `log N1` for S3. -/
private def thresholdS3 (W : StageWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (thresholdS6 W P εs)
    (max (max (thresholdPow ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) (1 / 16)
        (smallS3 W P εs * Real.sqrt W.cSig) 2)
      (thresholdPow (16 * Real.sqrt W.CSig) (1 / 8) (smallS3 W P εs * Real.sqrt W.cSig) 8))
      (-8 * W.Glo))

/-- Beyond the two thresholds, the tilt amplitude of every stage `2 ≤ j ≤ m` is at most `δ`. -/
private theorem tiltAmp_le_at {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ}
    {m : ℕ} (δ : ℝ) (hδ : 0 < δ) (hW : W.Valid) (hP : P.Admissible) (hk : KAdmissible P k)
    (h1 : 1 ≤ N1) (hy2 : 2 ≤ Real.log N1) (hyQ : (Q P 2 : ℝ) ≤ Real.log N1)
    (hyA : thresholdPow ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) (1 / 16)
      (δ * Real.sqrt W.cSig) 2 ≤ Real.log N1)
    (hyB : thresholdPow (16 * Real.sqrt W.CSig) (1 / 8) (δ * Real.sqrt W.cSig) 8 ≤ Real.log N1)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) (j : ℕ) (hj2 : 2 ≤ j) (hjm : j ≤ m) :
    tiltAmpAlong P N1 k sig j ≤ δ := by
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hq : 200 ≤ P.q0 := hP.q0_large
  have hc : 0 < W.cSig := Real.exp_pos _
  have hC : 0 < W.CSig := by
    unfold StageWindows.CSig
    exact mul_pos (by linarith [hW.zetaHi_gt]) (Real.exp_pos _)
  have hA0 : 0 < P.A0 := zero_lt_one.trans_le hP.one_le_A0
  have hsA : 0 < Real.sqrt P.A0 := Real.sqrt_pos.2 hA0
  have hsc : 0 < Real.sqrt W.cSig := Real.sqrt_pos.2 hc
  have hsC : 0 < Real.sqrt W.CSig := Real.sqrt_pos.2 hC
  have hQ2pos : 0 < (Q P 2 : ℝ) := by
    have : 0 < Q P 2 := by unfold Q; omega
    exact_mod_cast this
  have hNpos : ∀ i : ℕ, 0 < N P N1 i := fun i ↦ zero_lt_one.trans_le (one_le_N P N1 h0 h1 i)
  have hσ' : 0 < sig (j - 1) := SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)
  have hwin' := (hclk.2 (j - 1) (by omega) (by omega)).2.1
  have hlow := clock_lower_exp W.cSig (N P N1 (j - 1)) (sig (j - 1)) beta hc.le
      (hNpos _) hσ'.le hwin'
  change tiltAmplitude P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1)) ≤ δ
  apply tiltAmplitude_le_of_mul_le P j hj2 _ _ _ δ hσ'
  rcases Nat.lt_or_ge j 3 with hlt | hge
  · have hj : j = 2 := by omega
    subst hj
    have hs0 : sig (2 - 2) = Real.sqrt P.A0 := ScheduleAuxS2.clock_zero hclk
    have hN1 : N P N1 (2 - 1) = N1 := rfl
    rw [hN1] at hlow
    have hL : logGain P N1 k 2 ≤ (Q P 2 : ℝ) ^ 2 * Real.log N1 :=
      logGain_le_Qsq_log_pred P N1 k hk hq h0 h1 0
    have hL0 : 0 ≤ logGain P N1 k 2 :=
      le_trans (mul_nonneg (by norm_num) (log_N_nonneg P N1 h0 h1 2))
        (five_log_le_logGain P N1 k 2 (log_N_nonneg P N1 h0 h1 2))
    have hsmall := small_of_threshold ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) (1 / 16)
        (δ * Real.sqrt W.cSig)
      (Real.log N1) 2 (mul_pos (pow_pos hQ2pos 4) hsA) (by norm_num) (mul_pos hδ hsc) hyA
    rw [hs0]
    calc logGain P N1 k 2 ^ 2 * Real.sqrt P.A0 ≤
          ((Q P 2 : ℝ) ^ 2 * Real.log N1) ^ 2 * Real.sqrt P.A0 := by
          gcongr
      _ = ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0 * Real.log N1 ^ 2 *
          Real.exp (-(1 / 16 * Real.log N1))) *
            Real.exp (beta / 2 * Real.log N1) := by
          rw [mul_assoc _ (Real.exp _), ← Real.exp_add, beta]
          rw [show -(1 / 16 * Real.log N1) + 1 / 8 / 2 * Real.log N1 = 0 by ring, Real.exp_zero]
          ring
      _ ≤ (δ * Real.sqrt W.cSig) * Real.exp (beta / 2 * Real.log N1) := by gcongr
      _ = δ * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1)) := by ring
      _ ≤ δ * sig (2 - 1) := by gcongr
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    have e1 : i + 3 - 1 = i + 2 := by omega
    have e2 : i + 3 - 2 = i + 1 := by omega
    rw [e1] at hlow hσ' ⊢
    rw [e2]
    have hσ''pos : 0 < sig (i + 1) := SchedClockLaw.pos hclk (j := i + 1) (by omega) (by omega)
    have hwin'' := (hclk.2 (i + 1) (by omega) (by omega)).2.2
    have hup := ScheduleAuxS2.clock_upper_exp W.CSig (N P N1 (i + 1)) (sig (i + 1)) beta hC.le
        (hNpos _) hσ''pos.le hwin''
    set x := Real.log (N P N1 (i + 1))
    have hxy : Real.log N1 ≤ x := log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)
    have hx0 : 0 ≤ x := le_trans (by norm_num) (hy2.trans hxy)
    have hL := ScheduleAuxS2.logGain_le_four_pow P N1 k hk hq h0 h1 hyQ hy2 i
    have hL0 : 0 ≤ logGain P N1 k (i + 3) :=
      le_trans (mul_nonneg (by norm_num) (log_N_nonneg P N1 h0 h1 (i + 3)))
        (five_log_le_logGain P N1 k (i + 3) (log_N_nonneg P N1 h0 h1 (i + 3)))
    have hl2 : Real.log (N P N1 (i + 2)) = (Q P (i + 2) : ℝ) * x := log_N_add_two P N1 i
    have hQ3 : (3 : ℝ) ≤ (Q P (i + 2) : ℝ) := by
      have : 3 ≤ Q P (i + 2) := by unfold Q; omega
      exact_mod_cast this
    have hexp : Real.exp (beta / 2 * (3 * x)) ≤
        Real.exp (beta / 2 * Real.log (N P N1 (i + 2))) := by
      rw [hl2]
      apply Real.exp_le_exp.2
      have hb : (0 : ℝ) ≤ beta / 2 := by unfold beta; norm_num
      apply mul_le_mul_of_nonneg_left _ hb
      exact mul_le_mul_of_nonneg_right hQ3 hx0
    have hsmall := small_of_threshold (16 * Real.sqrt W.CSig) (1 / 8) (δ * Real.sqrt W.cSig) x 8
      (mul_pos (by norm_num) hsC) (by norm_num) (mul_pos hδ hsc) (hyB.trans hxy)
    calc logGain P N1 k (i + 3) ^ 2 * sig (i + 1)
        ≤ (4 * x ^ 4) ^ 2 * (Real.sqrt W.CSig * Real.exp (beta / 2 * x)) := by gcongr
      _ = (16 * Real.sqrt W.CSig * x ^ 8 * Real.exp (-(1 / 8 * x))) *
          Real.exp (beta / 2 * (3 * x)) := by
          rw [mul_assoc _ (Real.exp _), ← Real.exp_add, beta]
          rw [show -(1 / 8 * x) + 1 / 8 / 2 * (3 * x) = 1 / 8 / 2 * x by ring]
          ring
      _ ≤ (δ * Real.sqrt W.cSig) * Real.exp (beta / 2 * (3 * x)) := by gcongr
      _ ≤ (δ * Real.sqrt W.cSig) * Real.exp (beta / 2 * Real.log (N P N1 (i + 2))) := by gcongr
      _ = δ * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log (N P N1 (i + 2)))) := by ring
      _ ≤ δ * sig (i + 2) := by gcongr

/-- Beyond some `Nstar`, the clock law implies the schedule fact S3. -/
theorem sched_S3_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) →
      SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m := by
  refine ⟨Real.exp (thresholdS3 W P εs), fun N1 hN1 k hk sig m hclk ↦ ?_⟩
  have hT6 : 1 ≤ thresholdS6 W P εs :=
    (by norm_num : (1 : ℝ) ≤ 2).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hT1 : 1 ≤ thresholdS3 W P εs := hT6.trans (le_max_left _ _)
  obtain ⟨h1, hy⟩ := ScheduleAuxS2.first_carrier_large (zero_le_one.trans hT1) hN1
  have hy6 : thresholdS6 W P εs ≤ Real.log N1 := (le_max_left _ _).trans hy
  have hy2 : 2 ≤ Real.log N1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hy6
  have hyQ : (Q P 2 : ℝ) ≤ Real.log N1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hy6
  have hyA : thresholdPow ((Q P 2 : ℝ) ^ 4 * Real.sqrt P.A0) (1 / 16)
      (smallS3 W P εs * Real.sqrt W.cSig) 2 ≤ Real.log N1 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hy
  have hyB : thresholdPow (16 * Real.sqrt W.CSig) (1 / 8) (smallS3 W P εs * Real.sqrt W.cSig) 8 ≤
      Real.log N1 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hy
  have hyG : -8 * W.Glo ≤ Real.log N1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hq : 200 ≤ P.q0 := hP.q0_large
  have hc : 0 < W.cSig := Real.exp_pos _
  have hNpos : ∀ i : ℕ, 0 < N P N1 i := fun i ↦ zero_lt_one.trans_le (one_le_N P N1 h0 h1 i)
  set D : ℝ := 1 + W.CS + |W.Cphi| + 2 * W.Cvth with hD
  have hCS : 1 < W.CS := hW.CS_gt
  have hCv : 1 < W.Cvth := hW.Cvth_gt
  have hD1 : 1 ≤ D := by rw [hD]; have := abs_nonneg W.Cphi; linarith
  have hD0 : 0 < D := zero_lt_one.trans_le hD1
  have hs0 : 0 < P.sStar := hP.sStar_pos
  have hs1 : P.sStar < 1 := hP.sStar_lt_one
  have hδ : 0 < smallS3 W P εs := by unfold smallS3; positivity
  have hδ' : smallS3 W P εs = εs * P.sStar / D := rfl
  have hAδ : ∀ A : ℝ, 0 ≤ A → A ≤ D → A * smallS3 W P εs ≤ εs * P.sStar := by
    intro A _ hAD
    rw [hδ', mul_div_assoc', div_le_iff₀ hD0]
    nlinarith [mul_pos hε hs0]
  have hδε : smallS3 W P εs ≤ εs := by
    have := hAδ 1 zero_le_one hD1
    nlinarith
  have hLge : ∀ j : ℕ, 1 ≤ j → 1 ≤ logGain P N1 k j ∧ 0 < logGain P N1 k j := by
    intro j hj
    have ha := five_log_le_logGain P N1 k j (log_N_nonneg P N1 h0 h1 j)
    have hb := log_N1_le_log_N P N1 h0 h1 j hj
    have : 1 ≤ logGain P N1 k j := by nlinarith
    exact ⟨this, zero_lt_one.trans_le this⟩
  refine ⟨fun j hj2 hjm ↦ ?_, fun j hj3 hjm ↦ ?_, fun l hl1 hlm ↦ ?_⟩
  · obtain ⟨hL1, _⟩ := hLge j (by omega)
    have hσ' : 0 < sig (j - 1) := SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)
    have hσ'' : 0 < sig (j - 2) := by
      rcases Nat.lt_or_ge j 3 with hlt | hge
      · rw [show j - 2 = 0 by omega, ScheduleAuxS2.clock_zero hclk]
        exact Real.sqrt_pos.2 (zero_lt_one.trans_le hP.one_le_A0)
      · exact SchedClockLaw.pos hclk (j := j - 2) (by omega) (by omega)
    have hϖ : tiltAmpAlong P N1 k sig j ≤ smallS3 W P εs :=
      tiltAmp_le_at (smallS3 W P εs) hδ hW hP hk h1 hy2 hyQ hyA hyB hclk j hj2 hjm
    have hsdef : tiltAlong P N1 k sig j = logGain P N1 k j * sig (j - 2) / sig (j - 1) :=
      stageTilt_eq P j hj2 _ _ _
    have hϖdef : tiltAmpAlong P N1 k sig j = logGain P N1 k j * tiltAlong P N1 k sig j := by
      change tiltAmplitude P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1)) = _
      rw [tiltAmplitude_eq P j hj2, hsdef]
    have hspos : 0 < tiltAlong P N1 k sig j := by rw [hsdef]; positivity
    have hsϖ : tiltAlong P N1 k sig j ≤ tiltAmpAlong P N1 k sig j := by cas
    have hs : tiltAlong P N1 k sig j ≤ smallS3 W P εs := hsϖ.trans hϖ
    have hϖ0 : 0 ≤ tiltAmpAlong P N1 k sig j := hspos.le.trans hsϖ
    refine ⟨hspos, hs.trans hδε, hϖdef, hϖ.trans hδε, ?_, ?_, ?_⟩
    · calc W.CS * tiltAlong P N1 k sig j ≤ W.CS * smallS3 W P εs := by gcongr
        _ ≤ εs * P.sStar := hAδ W.CS (by linarith) (by rw [hD]; have := abs_nonneg W.Cphi; linarith)
        _ ≤ εs := by nlinarith
    · calc 2 * W.Cvth * tiltAlong P N1 k sig j ≤ 2 * W.Cvth * smallS3 W P εs := by gcongr
        _ ≤ εs * P.sStar :=
          hAδ (2 * W.Cvth) (by linarith) (by rw [hD]; have := abs_nonneg W.Cphi; linarith)
    · calc (W.Cphi + 2 * W.Cvth) * tiltAmpAlong P N1 k sig j
          ≤ (|W.Cphi| + 2 * W.Cvth) * tiltAmpAlong P N1 k sig j := by
            gcongr
            exact le_abs_self _
        _ ≤ (|W.Cphi| + 2 * W.Cvth) * smallS3 W P εs := by gcongr
        _ ≤ εs * P.sStar :=
          hAδ (|W.Cphi| + 2 * W.Cvth) (by positivity) (by rw [hD]; linarith)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    obtain ⟨hLn1, -⟩ := hLge (i + 3) (by omega)
    obtain ⟨hLp1, -⟩ := hLge (i + 2) (by omega)
    have h5 := sched_S6_at hW hP hε hk h1 hy6 hclk (i + 3) (by omega) hjm
    rw [show i + 3 - 2 = i + 1 by omega, show i + 3 - 1 = i + 2 by omega] at h5
    have hσ2 : 0 < sig (i + 2) := SchedClockLaw.pos hclk (j := i + 2) (by omega) (by omega)
    have hσ1 : 0 < sig (i + 1) := SchedClockLaw.pos hclk (j := i + 1) (by omega) (by omega)
    have hσ0 : 1 ≤ sig i := by
      rcases Nat.eq_zero_or_pos i with hi | hi
      · rw [hi, ScheduleAuxS2.clock_zero hclk]
        exact (Real.le_sqrt zero_le_one (zero_le_one.trans hP.one_le_A0)).2
          (by rw [one_pow]; exact hP.one_le_A0)
      · have hwin := (hclk.2 i (by omega) (by omega)).2.1
        have hσi := SchedClockLaw.pos hclk (j := i) (by omega) (by omega)
        have hlow := clock_lower_exp W.cSig (N P N1 i) (sig i) beta hc.le (hNpos i) hσi.le hwin
        have hsq : Real.sqrt W.cSig = Real.exp (W.Glo / 2) := by
          unfold StageWindows.cSig
          rw [show W.Glo = W.Glo / 2 + W.Glo / 2 by ring, Real.exp_add,
            Real.sqrt_mul_self (Real.exp_pos _).le]
          ring_nf
        rw [hsq, ← Real.exp_add] at hlow
        have hli : Real.log N1 ≤ Real.log (N P N1 i) := log_N1_le_log_N P N1 h0 h1 i (by omega)
        have hexp : 0 ≤ W.Glo / 2 + beta / 2 * Real.log (N P N1 i) := by
          unfold beta; nlinarith
        exact (Real.one_le_exp hexp).trans hlow
    change tiltAmplitude P (i + 3) (logGain P N1 k (i + 3)) (sig (i + 3 - 2)) (sig (i + 3 - 1)) ≤
      εs * stageTilt P (i + 3 - 1) (logGain P N1 k (i + 3 - 1)) (sig (i + 3 - 1 - 2))
        (sig (i + 3 - 1 - 1))
    rw [show i + 3 - 2 = i + 1 by omega, show i + 3 - 1 = i + 2 by omega,
      show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega]
    exact tiltAmplitude_le_mul_stageTilt P i _ _ _ _ _ εs hLn1 hLp1 hσ0 hσ1 hσ2 hε.le h5
  · have hlogl := log_N_nonneg P N1 h0 h1 l
    have hC1 := logGain_le_Q_log P N1 k hk hq l hl1 hlogl
    refine ⟨hC1, ?_, fun hl2 ↦ ?_⟩
    · rcases Nat.lt_or_ge l 2 with hlt | hge
      · have hl : l = 1 := by omega
        subst hl
        have hQ1 : (Q P 1 : ℝ) ≤ Real.log (N P N1 1) := by
          have hQ12 : (Q P 1 : ℝ) ≤ (Q P 2 : ℝ) := by
            have : Q P 1 ≤ Q P 2 := by unfold Q; omega
            exact_mod_cast this
          exact hQ12.trans hyQ
        calc logGain P N1 k 1 ≤ (Q P 1 : ℝ) * Real.log (N P N1 1) := hC1
          _ ≤ Real.log (N P N1 1) * Real.log (N P N1 1) := by gcongr
          _ = Real.log (N P N1 1) ^ 2 := by ring
      · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
        exact logGain_le_log_sq P N1 k hk hq h0 h1 hyQ hy2 l'
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
      rw [show l' + 2 - 1 = l' + 1 by omega]
      exact ⟨Q_le_log_N_pred P N1 h0 h1 hyQ hy2 l', logGain_le_Qsq_log_pred P N1 k hk hq h0 h1 l'⟩

end ScheduleItemsS3
end StageAux
end Skeleton
end AffineCore
