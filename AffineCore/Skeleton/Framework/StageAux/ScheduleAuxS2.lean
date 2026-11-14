/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux2
public import CAS.CEGA
import AffineCore.Skeleton.Framework.LemmaS.SchedFacets
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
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
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Schedule facts above a master threshold

We show that the scales `sig` of the clock law satisfy the separation conditions of the schedule
once `log N1` exceeds the explicit `masterThreshold`. The clock law puts `sig j` between `sqrt cSig`
and `sqrt CSig` times `N j^{β/2}` (`clock_window_exp`), and since the frequencies form a tower this
gives `sig ≥ 1` (`clock_ge_one`), `sig (j - 1) ≤ εs/2 · sig j` (`clock_sep_half`), `εs logGain ≥ 1`
(`logGain_ge`) and `logGain (i + 2)^4 sig i^3 ≤ εs/2 · sig (i + 1)` (`cross_carrier`). The threshold
is built from `thresholdPow`, a point beyond which a polynomial times a decaying exponential is
small (`small_of_threshold`). The schedule quantities along the scales have the closed forms
`tiltAlong_eq` to `steerRateAlong_one`.
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleAuxS2

open ScheduleAux

/-- The lower clock constant `cSig` is positive. -/
theorem cSig_pos (W : LemmaSWindows) : 0 < W.cSig := Real.exp_pos _

/-- For valid windows, the upper clock constant `CSig` is positive. -/
theorem CSig_pos {W : LemmaSWindows} (hW : W.Valid) : 0 < W.CSig := by
  unfold LemmaSWindows.CSig
  exact mul_pos (by linarith [hW.zetaHi_gt]) (Real.exp_pos _)

/-- For valid windows, `CK > 0`. -/
theorem CK_pos {W : LemmaSWindows} (hW : W.Valid) : 0 < W.CK := by
  unfold LemmaSWindows.CK
  have h1 : 0 < W.zetaHi := by linarith [hW.zetaHi_gt]
  have h2 : 0 < W.zetaLo := hW.zetaLo_pos
  positivity

/-- For valid windows, `CW > 0`. -/
theorem CW_pos {W : LemmaSWindows} (hW : W.Valid) : 0 < W.CW := by
  linarith [hW.CW_gt, hW.vbar_gt]

/-- For valid windows, `zetaHi > 0`. -/
theorem zetaHi_pos {W : LemmaSWindows} (hW : W.Valid) : 0 < W.zetaHi := by
  linarith [hW.zetaHi_gt]

/-- For an admissible design, the initial scale `sigma0` is at least `1`. -/
theorem one_le_sigma0 {P : DesignParams} (hP : P.Admissible) : 1 ≤ P.sigma0 := by
  unfold DesignParams.sigma0
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hP.one_le_A0

/-- Under the clock law, `sig 0 = sqrt A0`. -/
theorem clock_zero {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ} {n : ℕ}
    (h : SchedClockLaw W P N1 sig n) : sig 0 = Real.sqrt P.A0 := h.1

/-- Under the clock law, `sig (j - 2) ≥ 0` for `2 ≤ j ≤ m`. -/
theorem clock_pred_two_nonneg {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ}
    {m : ℕ} (h : SchedClockLaw W P N1 sig (m - 1)) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ m) :
    0 ≤ sig (j - 2) := by
  rcases Nat.lt_or_ge j 3 with hlt | hge
  · have : j - 2 = 0 := by omega
    rw [this, clock_zero h]
    exact Real.sqrt_nonneg _
  · exact (SchedClockLaw.pos h (j := j - 2) (by omega) (by omega)).le

/-- If `e^T ≤ N1` with `T ≥ 0`, then `N1 ≥ 1` and `T ≤ log N1`. -/
theorem first_carrier_large {T N1 : ℝ} (hT : 0 ≤ T) (hN : Real.exp T ≤ N1) :
    1 ≤ N1 ∧ T ≤ Real.log N1 := by
  have h1 : 1 ≤ N1 := (Real.one_le_exp hT).trans hN
  refine ⟨h1, ?_⟩
  rw [← Real.log_exp T]
  exact Real.log_le_log (Real.exp_pos T) hN

/-- From `σ^2 ≤ C Nj^b`, `σ ≤ sqrt C · e^{(b/2) log Nj}`. -/
theorem clock_upper_exp (C Nj σ b : ℝ) (hC : 0 ≤ C) (hN : 0 < Nj) (hσ : 0 ≤ σ)
    (h : σ ^ 2 ≤ C * Nj ^ b) : σ ≤ Real.sqrt C * Real.exp (b / 2 * Real.log Nj) := by
  have h1 : Real.exp (b / 2 * Real.log Nj) = Real.sqrt (Nj ^ b) := by
    rw [Real.rpow_def_of_pos hN, Real.sqrt_eq_rpow, ← Real.exp_mul]
    ring_nf
  rw [h1, ← Real.sqrt_mul hC, ← Real.sqrt_sq hσ]
  exact Real.sqrt_le_sqrt h

/-- `Nj^b = e^{b log Nj}` for `Nj > 0`. -/
private theorem rpow_eq_exp_log {Nj : ℝ} (hN : 0 < Nj) (b : ℝ) :
    Nj ^ b = Real.exp (b * Real.log Nj) := by
  rw [Real.rpow_def_of_pos hN, mul_comm]

/-- A threshold beyond which `K x^n e^{-a x} ≤ ε`. -/
def thresholdPow (K a ε : ℝ) (n : ℕ) : ℝ :=
  max 1 (max (2 * ((n : ℝ) * (2 / a)) ^ 2) (2 / a * Real.log (K / ε)))

/-- `thresholdPow ≥ 1`. -/
private theorem one_le_thresholdPow (K a ε : ℝ) (n : ℕ) :
    1 ≤ thresholdPow K a ε n := le_max_left _ _

/-- For `x` beyond `thresholdPow K a ε n`, `K x^n e^{-a x} ≤ ε`. -/
theorem small_of_threshold (K a ε x : ℝ) (n : ℕ) (hK : 0 < K) (ha : 0 < a) (hε : 0 < ε)
    (hx : thresholdPow K a ε n ≤ x) : K * x ^ n * Real.exp (-(a * x)) ≤ ε := by
  have hx1 : 2 * ((n : ℝ) * (2 / a)) ^ 2 ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : 2 / a * Real.log (K / ε) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 ≤ x := zero_le_one.trans ((one_le_thresholdPow K a ε n).trans hx)
  have hpow : x ^ n ≤ Real.exp (x / (2 / a)) :=
    AffineCore.ODE.pow_le_exp_div (by positivity) hx0 hx1
  have hpow' : x ^ n ≤ Real.exp (a * x / 2) := by grind
  have hlog : Real.log (K / ε) ≤ a * x / 2 := by
    have h : Real.log (K / ε) ≤ x / (2 / a) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hx2
    rw [show x / (2 / a) = a * x / 2 by field_simp] at h
    exact h
  have hKε : K / ε ≤ Real.exp (a * x / 2) := by
    have := Real.exp_le_exp.2 hlog
    rwa [Real.exp_log (by positivity)] at this
  have hK' : K ≤ ε * Real.exp (a * x / 2) := by
    rw [div_le_iff₀ hε] at hKε
    linarith
  have hone : Real.exp (a * x / 2) * Real.exp (a * x / 2) * Real.exp (-(a * x)) = 1 := by cas
  calc K * x ^ n * Real.exp (-(a * x))
      ≤ ε * Real.exp (a * x / 2) * Real.exp (a * x / 2) * Real.exp (-(a * x)) := by gcongr
    _ = ε * (Real.exp (a * x / 2) * Real.exp (a * x / 2) * Real.exp (-(a * x))) := by ring
    _ = ε := by rw [hone, mul_one]

/-- For `x` beyond the threshold, `K x^n e^{b x} ≤ ε e^{(a + b) x}`. -/
theorem pow_exp_le_of_threshold (K a b ε x : ℝ) (n : ℕ) (hK : 0 < K) (ha : 0 < a) (hε : 0 < ε)
    (hx : thresholdPow K a ε n ≤ x) :
    K * x ^ n * Real.exp (b * x) ≤ ε * Real.exp ((a + b) * x) := by
  have h := small_of_threshold K a ε x n hK ha hε hx
  have he : Real.exp ((a + b) * x) = Real.exp (a * x) * Real.exp (b * x) := by cas
  have hneg : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by cas
  calc K * x ^ n * Real.exp (b * x)
      = (K * x ^ n * Real.exp (-(a * x))) * (Real.exp (a * x) * Real.exp (b * x)) := by grind
    _ ≤ ε * (Real.exp (a * x) * Real.exp (b * x)) := by gcongr
    _ = ε * Real.exp ((a + b) * x) := by rw [he]

/-- For `j ≥ 2`, the tilt along the scales is `logGain j · sig (j - 2) / sig (j - 1)`. -/
private theorem tiltAlong_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) (j : ℕ)
    (hj : 2 ≤ j) :
    tiltAlong P N1 k sig j = logGain P N1 k j * sig (j - 2) / sig (j - 1) := by
  change stageTilt P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1)) = _
  rw [stageTilt_eq P j hj]

/-- The rate along the scales is `sig (j - 1) sin (tiltAlong j)`. -/
theorem rateAlong_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) (j : ℕ) :
    rateAlong P N1 k sig j = sig (j - 1) * Real.sin (tiltAlong P N1 k sig j) := by rfl

/-- For `j ≥ 2`, the steering rate along the scales is the log gain. -/
theorem steerRateAlong_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (j : ℕ) (hj : 2 ≤ j) :
    steerRateAlong P N1 k j = logGain P N1 k j := by
  change steerRate P j (logGain P N1 k j) = _
  rw [steerRate_eq P j hj]

/-- For `j ≥ 2`, the tilt amplitude along the scales is `logGain j · tiltAlong j`. -/
theorem tiltAmpAlong_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) (j : ℕ)
    (hj : 2 ≤ j) : tiltAmpAlong P N1 k sig j = logGain P N1 k j * tiltAlong P N1 k sig j := by
  change tiltAmplitude P j (logGain P N1 k j) (sig (j - 2)) (sig (j - 1)) = _
  unfold tiltAmplitude
  rw [ite_eq_right (by omega)]
  rfl

/-- The rate of the first stage along the scales is `sig 0 sin s*`. -/
theorem rateAlong_one (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (sig : ℕ → ℝ) :
    rateAlong P N1 k sig 1 = sig 0 * Real.sin P.sStar := by rfl

/-- The steering rate of the first stage is `Lambda1`. -/
theorem steerRateAlong_one (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) :
    steerRateAlong P N1 k 1 = P.Lambda1 := by rfl

/-- Under the clock law, `tiltAlong j · sig (j - 1) = logGain j · sig (j - 2)`. -/
theorem tilt_mul_clock {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hclk : SchedClockLaw W P N1 sig (m - 1)) (j : ℕ) (hj : 2 ≤ j)
    (hjm : j ≤ m) :
    tiltAlong P N1 k sig j * sig (j - 1) = logGain P N1 k j * sig (j - 2) := by
  have hσ : sig (j - 1) ≠ 0 := (SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)).ne'
  rw [tiltAlong_eq P N1 k sig j hj]
  field_simp

/-- Under the clock law, the rate along the scales lies between `(1 - tilt^2/6) logGain sig (j - 2)`
and `logGain sig (j - 2)`. -/
theorem rate_window {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hclk : SchedClockLaw W P N1 sig (m - 1)) (j : ℕ) (hj : 2 ≤ j)
    (hjm : j ≤ m) (hL : 0 ≤ logGain P N1 k j) :
    (1 - tiltAlong P N1 k sig j ^ 2 / 6) * (logGain P N1 k j * sig (j - 2)) ≤
        rateAlong P N1 k sig j ∧
      rateAlong P N1 k sig j ≤ logGain P N1 k j * sig (j - 2) := by
  have hσ' : 0 < sig (j - 1) := SchedClockLaw.pos hclk (j := j - 1) (by omega) (by omega)
  have hσ'' : 0 ≤ sig (j - 2) := clock_pred_two_nonneg hclk j hj hjm
  exact ⟨stageRate_ge P j hj _ _ _ hL hσ'' hσ', stageRate_le P j hj _ _ _ hL hσ'' hσ'⟩

/-- For `x` beyond `thresholdPow K a 1 0`, `K ≤ e^{a x}`. -/
private theorem const_le_exp_of_threshold (K a x : ℝ) (hK : 0 < K) (ha : 0 < a)
    (hx : thresholdPow K a 1 0 ≤ x) : K ≤ Real.exp (a * x) := by
  have h := small_of_threshold K a 1 x 0 hK ha one_pos hx
  rw [pow_zero, mul_one] at h
  have hneg : Real.exp (-(a * x)) * Real.exp (a * x) = 1 := by cas
  calc K = K * Real.exp (-(a * x)) * Real.exp (a * x) := by rw [mul_assoc, hneg, mul_one]
    _ ≤ 1 * Real.exp (a * x) := by gcongr
    _ = Real.exp (a * x) := one_mul _

/-- `logGain (i + 3) ≤ 4 (log N (i + 1))^4`. -/
theorem logGain_le_four_pow (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hk : KAdmissible P k)
    (hq : 200 ≤ P.q0) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (hy : (Q P 2 : ℝ) ≤ Real.log N1)
    (h2 : 2 ≤ Real.log N1) (i : ℕ) :
    logGain P N1 k (i + 3) ≤ 4 * Real.log (N P N1 (i + 1)) ^ 4 := by
  have hL := logGain_le_Q_log P N1 k hk hq (i + 3) (by omega) (log_N_nonneg P N1 h0 h1 (i + 3))
  have hl3 : Real.log (N P N1 (i + 3)) = (Q P (i + 3) : ℝ) * Real.log (N P N1 (i + 2)) :=
    log_N_add_two P N1 (i + 1)
  have hl2 : Real.log (N P N1 (i + 2)) = (Q P (i + 2) : ℝ) * Real.log (N P N1 (i + 1)) :=
    log_N_add_two P N1 i
  have hQ2 : (Q P (i + 2) : ℝ) ≤ Real.log (N P N1 (i + 1)) := Q_le_log_N_pred P N1 h0 h1 hy h2 i
  have hQ3 : (Q P (i + 3) : ℝ) ≤ 2 * Real.log (N P N1 (i + 1)) := by
    rw [show i + 3 = (i + 2) + 1 by omega, Q_succ, Nat.cast_add, Nat.cast_one]
    have hx1 : 1 ≤ Real.log (N P N1 (i + 1)) :=
      (by norm_num : (1 : ℝ) ≤ 2).trans (h2.trans (log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)))
    linarith
  have hQ3' : (0 : ℝ) ≤ (Q P (i + 3) : ℝ) := Nat.cast_nonneg _
  have hQ2' : (0 : ℝ) ≤ (Q P (i + 2) : ℝ) := Nat.cast_nonneg _
  have hx0 : 0 ≤ Real.log (N P N1 (i + 1)) := log_N_nonneg P N1 h0 h1 (i + 1)
  rw [hl3, hl2] at hL
  set x := Real.log (N P N1 (i + 1))
  calc logGain P N1 k (i + 3) ≤
        (Q P (i + 3) : ℝ) * ((Q P (i + 3) : ℝ) * ((Q P (i + 2) : ℝ) * x)) := hL
    _ ≤ (2 * x) * ((2 * x) * (x * x)) := by gcongr
    _ = 4 * x ^ 4 := by ring

/-- The master threshold on `log N1`: the maximum of the constants and thresholds that the
separation facts need. -/
def masterThreshold (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (max (max 2 (Q P 2 : ℝ)) (max (8 * |W.Glo|) (1 / εs)))
    (max (thresholdPow (4 * P.A0 / (εs ^ 2 * W.cSig)) (1 / 8) 1 0)
      (max (thresholdPow (4 * W.CSig / (εs ^ 2 * W.cSig)) (1 / 8) 1 0)
        (thresholdPow (256 * (W.CSig * Real.sqrt W.CSig)) (5 / 16) (εs / 2 * Real.sqrt W.cSig) 16)))

/-- The master threshold dominates each of its parts. -/
theorem masterThreshold_ge (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) :
    2 ≤ masterThreshold W P εs ∧ (Q P 2 : ℝ) ≤ masterThreshold W P εs ∧
      8 * |W.Glo| ≤ masterThreshold W P εs ∧ 1 / εs ≤ masterThreshold W P εs ∧
      thresholdPow (4 * P.A0 / (εs ^ 2 * W.cSig)) (1 / 8) 1 0 ≤ masterThreshold W P εs ∧
      thresholdPow (4 * W.CSig / (εs ^ 2 * W.cSig)) (1 / 8) 1 0 ≤ masterThreshold W P εs ∧
      thresholdPow (256 * (W.CSig * Real.sqrt W.CSig)) (5 / 16) (εs / 2 * Real.sqrt W.cSig) 16 ≤
        masterThreshold W P εs := by
  unfold masterThreshold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [le_max_iff, le_refl, true_or, or_true]

/-- Under the clock law, `sig j` lies between `sqrt cSig` and `sqrt CSig` times
`e^{(β/2) log N j}`. -/
theorem clock_window_exp {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ} {n : ℕ}
    (hW : W.Valid) (hP : P.Admissible) (h1 : 1 ≤ N1) (hclk : SchedClockLaw W P N1 sig n) (j : ℕ)
    (hj : 1 ≤ j) (hjn : j ≤ n) :
    0 < sig j ∧ 1 ≤ N P N1 j ∧ Real.log N1 ≤ Real.log (N P N1 j) ∧
      Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log (N P N1 j)) ≤ sig j ∧
      sig j ≤ Real.sqrt W.CSig * Real.exp (beta / 2 * Real.log (N P N1 j)) := by
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  obtain ⟨hpos, hlo, hhi⟩ := hclk.2 j hj hjn
  have hN : 1 ≤ N P N1 j := one_le_N P N1 h0 h1 j
  have hNpos : 0 < N P N1 j := one_pos.trans_le hN
  exact ⟨hpos, hN, log_N1_le_log_N P N1 h0 h1 j hj,
    clock_lower_exp W.cSig _ _ beta (cSig_pos W).le hNpos hpos.le hlo,
    clock_upper_exp W.CSig _ _ beta (CSig_pos hW).le hNpos hpos.le hhi⟩

/-- Above the master threshold, every scale up to `m - 1` is at least `1`. -/
theorem clock_ge_one {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig : ℕ → ℝ} {m : ℕ}
    (hW : W.Valid) (hP : P.Admissible) (h1 : 1 ≤ N1) (hy : masterThreshold W P εs ≤ Real.log N1)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) : ∀ q : ℕ, q + 1 ≤ m → 1 ≤ sig q := by
  intro q hq
  rcases q with _ | q'
  · rw [clock_zero hclk]
    exact one_le_sigma0 hP
  · obtain ⟨_, _, hlogN, hlow, -⟩ := clock_window_exp hW hP h1 hclk (q' + 1) (by omega) (by omega)
    have hG : 8 * |W.Glo| ≤ Real.log N1 := (masterThreshold_ge W P εs).2.2.1.trans hy
    have habs : -|W.Glo| ≤ W.Glo := neg_abs_le W.Glo
    have hexp : 1 ≤ Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log (N P N1 (q' + 1))) := by
      unfold LemmaSWindows.cSig beta
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    exact hexp.trans hlow

/-- Above the master threshold, `sig (j - 1) ≤ εs/2 · sig j`. -/
theorem clock_sep_half {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {sig : ℕ → ℝ} {m : ℕ}
    (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (h1 : 1 ≤ N1)
    (hy : masterThreshold W P εs ≤ Real.log N1) (hclk : SchedClockLaw W P N1 sig (m - 1)) :
    ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → sig (j - 1) ≤ εs / 2 * sig j := by
  intro j hj hjm
  have hN1pos : 0 < N1 := one_pos.trans_le h1
  obtain ⟨hT2, -, -, -, hTA, hTB, -⟩ := masterThreshold_ge W P εs
  obtain ⟨hposj, hloj, -⟩ := hclk.2 j hj (by omega)
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hjeq : j = 1 := by omega
    subst hjeq
    have hK : 0 < 4 * P.A0 / (εs ^ 2 * W.cSig) := by
      have := hP.one_le_A0
      have := cSig_pos W
      positivity
    have hexp : 4 * P.A0 / (εs ^ 2 * W.cSig) ≤ Real.exp (1 / 8 * Real.log N1) :=
      const_le_exp_of_threshold _ _ _ hK (by norm_num) (hTA.trans hy)
    have hNβ : N P N1 1 ^ beta = Real.exp (1 / 8 * Real.log N1) := by
      change N1 ^ beta = _
      unfold beta
      exact rpow_eq_exp_log hN1pos _
    have hlarge : P.A0 * 1 ≤ (εs / 2) ^ 2 * (W.cSig * N P N1 1 ^ beta) := by
      rw [hNβ, mul_one]
      have hc := cSig_pos W
      rw [div_le_iff₀ (by positivity)] at hexp
      nlinarith
    have hw' : sig (1 - 1) ^ 2 ≤ P.A0 * 1 := by
      rw [show 1 - 1 = 0 by rfl, clock_zero hclk, Real.sq_sqrt (zero_le_one.trans hP.one_le_A0),
        mul_one]
    exact ScheduleAux2.sigma_prev_le hposj.le (by rw [clock_zero hclk]; exact Real.sqrt_nonneg _)
      (by positivity) hloj hw' hlarge
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    have hprev : j' + 2 - 1 = j' + 1 := by omega
    rw [hprev]
    obtain ⟨hpos', hN', hlogN', -, -⟩ :=
      clock_window_exp hW hP h1 hclk (j' + 1) (by omega) (by omega)
    obtain ⟨-, -, hhi'⟩ := hclk.2 (j' + 1) (by omega) (by omega)
    set t := Real.log (N P N1 (j' + 1)) with ht
    have hN'pos : 0 < N P N1 (j' + 1) := one_pos.trans_le hN'
    have hK : 0 < 4 * W.CSig / (εs ^ 2 * W.cSig) := by
      have := CSig_pos hW
      have := cSig_pos W
      positivity
    have hexp : 4 * W.CSig / (εs ^ 2 * W.cSig) ≤ Real.exp (1 / 8 * t) :=
      const_le_exp_of_threshold _ _ _ hK (by norm_num) ((hTB.trans hy).trans hlogN')
    have hNβ' : N P N1 (j' + 1) ^ beta = Real.exp (1 / 8 * t) := by
      unfold beta; exact rpow_eq_exp_log hN'pos _
    have hQ2 : (2 : ℝ) ≤ (Q P (j' + 2) : ℝ) := by
      have : 2 ≤ Q P (j' + 2) := by unfold Q; omega
      exact_mod_cast this
    have hNβ : Real.exp (1 / 8 * t) * Real.exp (1 / 8 * t) ≤ N P N1 (j' + 2) ^ beta := by
      rw [N_add_two_rpow P N1 j' hN'pos.le, rpow_eq_exp_log hN'pos, ← Real.exp_add, ← ht]
      apply Real.exp_le_exp.2
      unfold beta
      nlinarith
    have hlarge : W.CSig * N P N1 (j' + 1) ^ beta ≤
        (εs / 2) ^ 2 * (W.cSig * N P N1 (j' + 2) ^ beta) := by
      rw [hNβ']
      have hc := cSig_pos W
      have he : 0 < Real.exp (1 / 8 * t) := Real.exp_pos _
      rw [div_le_iff₀ (by positivity)] at hexp
      calc W.CSig * Real.exp (1 / 8 * t)
          = (4 * W.CSig) * Real.exp (1 / 8 * t) / 4 := by ring
        _ ≤ (Real.exp (1 / 8 * t) * (εs ^ 2 * W.cSig)) * Real.exp (1 / 8 * t) / 4 := by gcongr
        _ = (εs / 2) ^ 2 * (W.cSig * (Real.exp (1 / 8 * t) * Real.exp (1 / 8 * t))) := by ring
        _ ≤ (εs / 2) ^ 2 * (W.cSig * N P N1 (j' + 2) ^ beta) := by gcongr
    exact ScheduleAux2.sigma_prev_le hposj.le hpos'.le (by positivity) hloj hhi' hlarge

/-- Above the master threshold, `εs logGain j ≥ 1`. -/
theorem logGain_ge {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} (hP : P.Admissible)
    (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) (h1 : 1 ≤ N1) (hy : masterThreshold W P εs ≤ Real.log N1)
    (k : ℕ → ℕ) (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ εs * logGain P N1 k j ∧ 1 ≤ logGain P N1 k j := by
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hinv : 1 / εs ≤ Real.log N1 := (masterThreshold_ge W P εs).2.2.2.1.trans hy
  have hlog : Real.log N1 ≤ Real.log (N P N1 j) := log_N1_le_log_N P N1 h0 h1 j hj
  have h5 := five_log_le_logGain P N1 k j (log_N_nonneg P N1 h0 h1 j)
  have hprod : 1 ≤ εs * Real.log N1 := by
    rw [div_le_iff₀ hε] at hinv
    linarith
  constructor
  · nlinarith
  · nlinarith

/-- Above the master threshold, `logGain (i + 2)^4 sig i^3 ≤ εs/2 · sig (i + 1)`. -/
theorem cross_carrier {W : LemmaSWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (hk : KAdmissible P k)
    (h1 : 1 ≤ N1) (hy : masterThreshold W P εs ≤ Real.log N1)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) :
    ∀ i : ℕ, 1 ≤ i → i + 2 ≤ m →
      logGain P N1 k (i + 2) ^ 4 * sig i ^ 3 ≤ εs / 2 * sig (i + 1) := by
  intro i hi him
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  obtain ⟨hT2, hTQ, -, -, -, -, hTC⟩ := masterThreshold_ge W P εs
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hpos, _, hlogN, -, hup⟩ := clock_window_exp hW hP h1 hclk (i' + 1) (by omega) (by omega)
  obtain ⟨_, _, -, hlow1, -⟩ := clock_window_exp hW hP h1 hclk (i' + 2) (by omega) (by omega)
  set t := Real.log (N P N1 (i' + 1)) with ht
  have ht1 : 1 ≤ t := by linarith [hT2.trans hy, hlogN]
  have hL : logGain P N1 k (i' + 1 + 2) ≤ 4 * t ^ 4 := by
    rw [show i' + 1 + 2 = i' + 3 by omega]
    exact logGain_le_four_pow P N1 k hk hP.q0_large h0 h1 (hTQ.trans hy) (hT2.trans hy) i'
  have hL0 : 0 ≤ logGain P N1 k (i' + 1 + 2) :=
    le_trans (by have := log_N_nonneg P N1 h0 h1 (i' + 1 + 2); nlinarith)
      (five_log_le_logGain P N1 k (i' + 1 + 2) (log_N_nonneg P N1 h0 h1 (i' + 1 + 2)))
  have hC : 0 < W.CSig := CSig_pos hW
  have hc : 0 < W.cSig := cSig_pos W
  have hL4 : logGain P N1 k (i' + 1 + 2) ^ 4 ≤ (4 * t ^ 4) ^ 4 := pow_le_pow_left₀ hL0 hL 4
  have hσ3 : sig (i' + 1) ^ 3 ≤ (Real.sqrt W.CSig * Real.exp (beta / 2 * t)) ^ 3 :=
    pow_le_pow_left₀ hpos.le hup 3
  have he3 : Real.exp (beta / 2 * t) ^ 3 = Real.exp (3 / 16 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold beta
    push_cast
    ring
  have hrw : (4 * t ^ 4) ^ 4 * (Real.sqrt W.CSig * Real.exp (beta / 2 * t)) ^ 3 =
      256 * (W.CSig * Real.sqrt W.CSig) * t ^ 16 * Real.exp (3 / 16 * t) := by grind
  have hK : 0 < 256 * (W.CSig * Real.sqrt W.CSig) := by positivity
  have hthr : thresholdPow (256 * (W.CSig * Real.sqrt W.CSig)) (5 / 16)
      (εs / 2 * Real.sqrt W.cSig) 16
      ≤ t := (hTC.trans hy).trans hlogN
  have hmain := pow_exp_le_of_threshold (256 * (W.CSig * Real.sqrt W.CSig)) (5 / 16) (3 / 16)
    (εs / 2 * Real.sqrt W.cSig) t 16 hK (by norm_num) (by positivity) hthr
  have hQ8 : (8 : ℝ) ≤ (Q P (i' + 2) : ℝ) := by
    have : 8 ≤ Q P (i' + 2) := by have := hP.q0_large; unfold Q; omega
    exact_mod_cast this
  have hexpQ : Real.exp ((5 / 16 + 3 / 16) * t) ≤
      Real.exp (beta / 2 * Real.log (N P N1 (i' + 2))) := by
    rw [log_N_add_two P N1 i', ← ht]
    apply Real.exp_le_exp.2
    unfold beta
    nlinarith
  have e1 : i' + 1 + 1 = i' + 2 := by omega
  rw [e1]
  calc logGain P N1 k (i' + 1 + 2) ^ 4 * sig (i' + 1) ^ 3
      ≤ (4 * t ^ 4) ^ 4 * (Real.sqrt W.CSig * Real.exp (beta / 2 * t)) ^ 3 :=
        mul_le_mul hL4 hσ3 (by positivity) (by positivity)
    _ = 256 * (W.CSig * Real.sqrt W.CSig) * t ^ 16 * Real.exp (3 / 16 * t) := hrw
    _ ≤ εs / 2 * Real.sqrt W.cSig * Real.exp ((5 / 16 + 3 / 16) * t) := hmain
    _ ≤ εs / 2 * Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log (N P N1 (i' + 2))) := by gcongr
    _ = εs / 2 * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log (N P N1 (i' + 2)))) := by ring
    _ ≤ εs / 2 * sig (i' + 2) := by gcongr

end ScheduleAuxS2
end StageAux
end Skeleton
end AffineCore
