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
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.RingTheory.PiTensorProduct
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The schedule facts S2, S5 and S14

Beyond explicit thresholds on `N1`, the clock law gives the schedule facts S2 (the square root form
of the clock windows), S5 (size and growth of the log gains, beyond `thresholdS5`) and S14 (the tilt
sums of the older layers are small against the rate, beyond `thresholdS14`). The geometric sum
lemmas and the window factors are the arithmetic they use.
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleItemsS2

open ScheduleAux ScheduleAuxS2

/-- `sqrt (c x^β) = sqrt c · x^{β/2}`. -/
private theorem sqrt_mul_rpow_beta (c x : ℝ) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    Real.sqrt (c * x ^ beta) = Real.sqrt c * x ^ (beta / 2) := by
  rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring_nf

/-- For valid windows and an admissible design, beyond some `Nstar` the clock law implies the
schedule fact S2. -/
theorem sched_S2_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) → SchedS2 W P N1 sig m := by
  have _h := And.intro hε hε2
  refine ⟨1, fun N1 hN1 k _hk sig m hclk ↦ ?_⟩
  intro j hj hjm
  obtain ⟨hpos, hlo, hhi⟩ := hclk.2 j hj (by omega)
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hN : 0 ≤ N P N1 j := zero_le_one.trans (one_le_N P N1 h0 hN1 j)
  have hc : 0 ≤ W.cSig := (Real.exp_pos _).le
  have hC : 0 ≤ W.CSig := by
    unfold StageWindows.CSig
    exact mul_nonneg (by linarith [hW.zetaHi_gt]) (Real.exp_pos _).le
  refine ⟨hpos, ?_, ?_⟩
  · rw [← sqrt_mul_rpow_beta W.cSig _ hc hN, ← Real.sqrt_sq hpos.le]
    exact Real.sqrt_le_sqrt hlo
  · rw [← sqrt_mul_rpow_beta W.CSig _ hC hN, ← Real.sqrt_sq hpos.le]
    exact Real.sqrt_le_sqrt hhi

/-- The threshold for S5: the maximum of `1 / (5 εs)`, `CK / 5` and `cLam H2 / (5 εs)`. -/
private def thresholdS5 (W : StageWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (1 / (5 * εs)) (max (W.CK / 5) (P.cLam * P.H2 / (5 * εs)))

/-- For an admissible design, beyond some `Nstar` every admissible `k` satisfies the schedule fact
S5. -/
theorem sched_S5_of (W : StageWindows) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) → SchedS5 W P εs N1 k m := by
  refine ⟨Real.exp (thresholdS5 W P εs), fun N1 hN1 k hk sig m _hclk ↦ ?_⟩
  have hT1 : 1 / (5 * εs) ≤ thresholdS5 W P εs := le_max_left _ _
  have hT2 : W.CK / 5 ≤ thresholdS5 W P εs := (le_max_left _ _).trans (le_max_right _ _)
  have hT3 : P.cLam * P.H2 / (5 * εs) ≤ thresholdS5 W P εs :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hTpos : 0 < thresholdS5 W P εs := lt_of_lt_of_le (by positivity) hT1
  obtain ⟨h1, hy⟩ := first_carrier_large hTpos.le hN1
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hy1 : 1 ≤ 5 * εs * Real.log N1 := by
    have := hT1.trans hy
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hy3 : P.cLam * P.H2 ≤ 5 * εs * Real.log N1 := by
    have := hT3.trans hy
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hb : (0 : ℝ) < beta := by unfold beta; norm_num
  refine ⟨fun l hl _hlm ↦ ?_, fun l hl2 _hlm ↦ ?_⟩
  · have hlogl : Real.log N1 ≤ Real.log (N P N1 l) := log_N1_le_log_N P N1 h0 h1 l hl
    have hlog0 : 0 ≤ Real.log (N P N1 l) := log_N_nonneg P N1 h0 h1 l
    have h5 : 5 * Real.log (N P N1 l) ≤ logGain P N1 k l := five_log_le_logGain P N1 k l hlog0
    have hL6 : P.cLam * P.H2 ≤ εs * logGain P N1 k l := by nlinarith
    have hLpos : 0 < logGain P N1 k l := by nlinarith
    refine ⟨hLpos, by nlinarith, h5, by nlinarith, ?_, hL6⟩
    calc P.cLam * P.H2 ≤ εs * logGain P N1 k l := hL6
      _ ≤ 1 * logGain P N1 k l := by gcongr; linarith
      _ = logGain P N1 k l := one_mul _
  · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 2 := ⟨l - 2, by omega⟩
    rw [show l' + 2 - 1 = l' + 1 by omega]
    have hQle : (Q P (l' + 1) : ℝ) ≤ (Q P (l' + 2) : ℝ) := by
      have : Q P (l' + 1) ≤ Q P (l' + 2) := by unfold Q; omega
      exact_mod_cast this
    have hQ2 : (2 : ℝ) ≤ (Q P (l' + 2) : ℝ) := by
      have : 2 ≤ Q P (l' + 2) := by unfold Q; omega
      exact_mod_cast this
    have hD : 0 < (Q P (l' + 1) : ℝ) / 120 + 5 + beta := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have h := logGain_succ_ge P N1 k hk h0 h1 1 zero_le_one (l' + 1) (by omega) (by nlinarith)
      simpa using h
    · set c : ℝ := (5 + beta) * (Q P (l' + 2) : ℝ) / ((Q P (l' + 1) : ℝ) / 120 + 5 + beta) with hc
      have hc0 : 0 ≤ c := by rw [hc]; positivity
      have hcD : c * ((Q P (l' + 1) : ℝ) / 120 + 5 + beta) =
          (5 + beta) * (Q P (l' + 1 + 1) : ℝ) := by
        grind
      have h := logGain_succ_ge P N1 k hk h0 h1 c hc0 (l' + 1) (by omega) hcD.le
      rw [show l' + 1 + 1 = l' + 2 by omega] at h
      have h' := mul_le_mul_of_nonneg_right h hD.le
      calc (5 + beta) * (Q P (l' + 2) : ℝ) * logGain P N1 k (l' + 1)
          = c * ((Q P (l' + 1) : ℝ) / 120 + 5 + beta) * logGain P N1 k (l' + 1) := by grind
        _ = c * logGain P N1 k (l' + 1) * ((Q P (l' + 1) : ℝ) / 120 + 5 + beta) := by ring
        _ ≤ logGain P N1 k (l' + 2) * ((Q P (l' + 1) : ℝ) / 120 + 5 + beta) := h'
        _ = ((Q P (l' + 1) : ℝ) / 120 + 5 + beta) * logGain P N1 k (l' + 2) := by ring
    · have hup := logGain_le_Qsq_log_pred P N1 k hk hP.q0_large h0 h1 l'
      have hlog0 : 0 ≤ Real.log (N P N1 (l' + 1)) := log_N_nonneg P N1 h0 h1 (l' + 1)
      have h5 := five_log_le_logGain P N1 k (l' + 1) hlog0
      have hle : Real.log (N P N1 (l' + 1)) ≤ logGain P N1 k (l' + 1) := by linarith
      calc logGain P N1 k (l' + 2) ≤ (Q P (l' + 2) : ℝ) ^ 2 * Real.log (N P N1 (l' + 1)) := hup
        _ ≤ (Q P (l' + 2) : ℝ) ^ 2 * logGain P N1 k (l' + 1) := by gcongr

/-- If the nonnegative `a i` grow by at least `1/ε` per step, `(1 - ε) Σ_{1 ≤ i ≤ n} a i ≤ a n`. -/
private theorem geom_sum_Icc_le (a : ℕ → ℝ) (ε : ℝ) (hε0 : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n)
    (hpos : ∀ i : ℕ, 1 ≤ i → i ≤ n → 0 ≤ a i)
    (hstep : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n → a i ≤ ε * a (i + 1)) :
    (1 - ε) * (∑ i ∈ Finset.Icc 1 n, a i) ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hnpos
    · subst h0
      have ha : 0 ≤ a 1 := hpos 1 le_rfl le_rfl
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
      nlinarith
    · rw [Finset.sum_Icc_succ_top (by omega), mul_add]
      have ih' := ih hnpos (fun i hi hin ↦ hpos i hi (by omega)) (fun i hi hin ↦
          hstep i hi (by omega))
      have hlast : a n ≤ ε * a (n + 1) := hstep n hnpos le_rfl
      nlinarith

/-- `1 ≤ (1 + ε)(1 - s^2/6)` for `0 ≤ s ≤ ε ≤ 1/2`. -/
private theorem one_le_window_factor (ε s : ℝ) (hε2 : ε ≤ 1 / 2) (hs0 : 0 ≤ s) (hs : s ≤ ε) :
    1 ≤ (1 + ε) * (1 - s ^ 2 / 6) := by
      have hε : 0 ≤ ε := by linarith
      nlinarith

/-- `t ≤ ε (1 - s^2/6)` when `2t ≤ ε` and `0 ≤ s ≤ ε ≤ 1/2`. -/
private theorem le_eps_window_factor (ε s t : ℝ) (hε2 : ε ≤ 1 / 2) (hs0 : 0 ≤ s)
    (hs : s ≤ ε) (ht : 2 * t ≤ ε) : t ≤ ε * (1 - s ^ 2 / 6) := by
      have hε : 0 ≤ ε := by linarith
      nlinarith

/-- If the nonnegative `a i` shrink by the factor `ε ≤ 1/2` per step, their sum is at most
`2 a 1`. -/
private theorem geom_sum_Icc_le_two_mul (a : ℕ → ℝ) (ε : ℝ) (hε2 : ε ≤ 1 / 2) (n : ℕ)
    (hn : 1 ≤ n) (hpos : ∀ i : ℕ, 1 ≤ i → i ≤ n → 0 ≤ a i)
    (hstep : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n → a (i + 1) ≤ ε * a i) :
    (∑ i ∈ Finset.Icc 1 n, a i) ≤ 2 * a 1 := by
  have key : ∀ n' : ℕ, n' + 1 ≤ n →
      (∑ i ∈ Finset.Icc 1 (n' + 1), a i) ≤ a 1 + ε * (∑ i ∈ Finset.Icc 1 n', a i) := by
    intro n' hn'
    induction n' with
    | zero => simp
    | succ n' ih =>
      have ih' := ih (by omega)
      have hsplit : (∑ i ∈ Finset.Icc 1 (n' + 1), a i) =
          (∑ i ∈ Finset.Icc 1 n', a i) + a (n' + 1) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n' + 1) a
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n' + 1 + 1)]
      have hlast : a (n' + 1 + 1) ≤ ε * a (n' + 1) := hstep (n' + 1) (by omega) (by omega)
      rw [hsplit] at ih' ⊢
      linarith
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h := key n' le_rfl
  have hmono : (∑ i ∈ Finset.Icc 1 n', a i) ≤ ∑ i ∈ Finset.Icc 1 (n' + 1), a i := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n' + 1)]
    linarith [hpos (n' + 1) (by omega) le_rfl]
  have hS : 0 ≤ ∑ i ∈ Finset.Icc 1 n', a i :=
    Finset.sum_nonneg fun i hi ↦
      hpos i (Finset.mem_Icc.1 hi).1 ((Finset.mem_Icc.1 hi).2.trans (by omega))
  nlinarith

/-- The threshold for S14. -/
private def thresholdS14 (W : StageWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (max (masterThreshold W P εs) (P.A0 / (5 * εs)))
    (thresholdPow ((Q P 2 : ℝ) ^ 4 * P.A0) (1 / 16) (εs / 4 * Real.sqrt W.cSig) 2)

/-- Above the threshold, with the tilt-squared terms shrinking by `εs` per stage,
`logGain m Σ_{i < j} sig i tilt (i + 1)^2 ≤ εs rate m`. -/
private theorem sched_S14_sum_of {W : StageWindows} (hW : W.Valid) {P : DesignParams}
    (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) {N1 : ℝ} {k : ℕ → ℕ} (hk : KAdmissible P k)
    (h1 : 1 ≤ N1) (hy : thresholdS14 W P εs ≤ Real.log N1) {sig : ℕ → ℝ} {m : ℕ}
    (hclk : SchedClockLaw W P N1 sig (m - 1))
    (hS3 : SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m)
    (hv_tail : ∀ i : ℕ, 1 ≤ i → i + 2 ≤ m →
      sig (i + 1) * tiltAlong P N1 k sig (i + 2) ^ 2 ≤
        εs * (sig i * tiltAlong P N1 k sig (i + 1) ^ 2)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ m →
      logGain P N1 k m * (∑ i ∈ Finset.Ico 1 j, sig i * tiltAlong P N1 k sig (i + 1) ^ 2) ≤
        εs * rateAlong P N1 k sig m := by
  intro j hj hjm
  have hTm : masterThreshold W P εs ≤ thresholdS14 W P εs :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hTV : thresholdPow ((Q P 2 : ℝ) ^ 4 * P.A0) (1 / 16) (εs / 4 * Real.sqrt W.cSig) 2 ≤
      thresholdS14 W P εs := le_max_right _ _
  have hyM : masterThreshold W P εs ≤ Real.log N1 := hTm.trans hy
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hσ1 : ∀ q : ℕ, q + 1 ≤ m → 1 ≤ sig q := clock_ge_one hW hP h1 hyM hclk
  have hL1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ εs * logGain P N1 k j ∧ 1 ≤ logGain P N1 k j :=
    fun j hj ↦ logGain_ge (W := W) hP hε hε2 h1 hyM k j hj
  have hE : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      tiltAlong P N1 k sig j * sig (j - 1) = logGain P N1 k j * sig (j - 2) :=
    fun j hj hjm ↦ tilt_mul_clock hclk j hj hjm
  have hsm : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      0 < tiltAlong P N1 k sig j ∧ tiltAlong P N1 k sig j ≤ εs ∧
      2 * tiltAlong P N1 k sig j ≤ εs := by
    intro j hj hjm
    obtain ⟨hpos, hle, -, -, -, hvth, -⟩ := hS3.1 j hj hjm
    refine ⟨hpos, hle, ?_⟩
    have hCv := hW.Cvth_gt
    have hsS := hP.sStar_lt_one
    nlinarith [mul_pos hpos (sub_pos.2 hCv), mul_pos hε (sub_pos.2 hsS)]
  have hrate : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      (1 - tiltAlong P N1 k sig j ^ 2 / 6) * (logGain P N1 k j * sig (j - 2)) ≤
        rateAlong P N1 k sig j ∧
        rateAlong P N1 k sig j ≤ logGain P N1 k j * sig (j - 2) :=
    fun j hj hjm ↦ rate_window hclk j hj hjm (zero_le_one.trans (hL1 j (by omega)).2)
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm : m = 1 := by omega
    subst hm
    have hj1 : j = 1 := by omega
    subst hj1
    rw [Finset.Ico_self, Finset.sum_empty, mul_zero, rateAlong_one, clock_zero hclk]
    have : 0 < Real.sin P.sStar :=
      Real.sin_pos_of_pos_of_lt_pi hP.sStar_pos
        (hP.sStar_lt_one.trans (by linarith [Real.pi_gt_three]))
    have := hP.one_le_A0
    positivity
  · obtain ⟨-, hLm⟩ := hL1 m (by omega)
    obtain ⟨hGlo, -⟩ := hrate m hm2 le_rfl
    obtain ⟨hs0, hsε, -⟩ := hsm m hm2 le_rfl
    have hσm2 : 1 ≤ sig (m - 2) := hσ1 (m - 2) (by omega)
    have hΓ : logGain P N1 k m / 2 ≤ rateAlong P N1 k sig m := by
      have hfac : 1 / 2 ≤ 1 - tiltAlong P N1 k sig m ^ 2 / 6 := by nlinarith
      have hLσ : logGain P N1 k m ≤ logGain P N1 k m * sig (m - 2) := by nlinarith
      nlinarith
    have hsmall2 : logGain P N1 k 2 ^ 2 * P.A0 ≤ εs / 4 * sig 1 := by
      obtain ⟨_, _, _, hlow1, -⟩ := clock_window_exp hW hP h1 hclk 1 le_rfl (by omega)
      have hN11 : N P N1 1 = N1 := rfl
      rw [hN11] at hlow1
      have hL2 : logGain P N1 k 2 ≤ (Q P 2 : ℝ) ^ 2 * Real.log N1 := by
        have h := logGain_le_Q_log P N1 k hk hP.q0_large 2 (by omega) (log_N_nonneg P N1 h0 h1 2)
        rw [show Real.log (N P N1 2) = (Q P 2 : ℝ) * Real.log N1 from log_N_add_two P N1 0] at h
        nlinarith
      have hL20 : 0 ≤ logGain P N1 k 2 := zero_le_one.trans (hL1 2 (by omega)).2
      have hK : 0 < (Q P 2 : ℝ) ^ 4 * P.A0 := by
        have : (0 : ℝ) < (Q P 2 : ℝ) := by exact_mod_cast (one_le_Q P 2 (by omega))
        have := hP.one_le_A0
        positivity
      have hmain := pow_exp_le_of_threshold ((Q P 2 : ℝ) ^ 4 * P.A0) (1 / 16) 0
        (εs / 4 * Real.sqrt W.cSig) (Real.log N1) 2 hK (by norm_num)
        (by have := cSig_pos W; positivity) (hTV.trans hy)
      rw [zero_mul, Real.exp_zero, mul_one] at hmain
      calc logGain P N1 k 2 ^ 2 * P.A0 ≤ ((Q P 2 : ℝ) ^ 2 * Real.log N1) ^ 2 * P.A0 := by
            apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL20 hL2 2)
                (zero_le_one.trans hP.one_le_A0)
        _ = (Q P 2 : ℝ) ^ 4 * P.A0 * Real.log N1 ^ 2 := by ring
        _ ≤ εs / 4 * Real.sqrt W.cSig * Real.exp ((1 / 16 + 0) * Real.log N1) := hmain
        _ = εs / 4 * (Real.sqrt W.cSig * Real.exp (beta / 2 * Real.log N1)) := by
            unfold beta; ring_nf
        _ ≤ εs / 4 * sig 1 := mul_le_mul_of_nonneg_left hlow1 (by positivity)
    have hσ1pos : 0 < sig 1 := SchedClockLaw.pos hclk (j := 1) le_rfl (by omega)
    have hE2 := hE 2 le_rfl hm2
    rw [show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl, clock_zero hclk] at hE2
    have hterm1 : sig 1 * tiltAlong P N1 k sig 2 ^ 2 ≤ εs / 4 := by
      have hA0 : Real.sqrt P.A0 ^ 2 = P.A0 := Real.sq_sqrt (zero_le_one.trans hP.one_le_A0)
      have e : sig 1 * tiltAlong P N1 k sig 2 ^ 2 =
          (tiltAlong P N1 k sig 2 * sig 1) ^ 2 / sig 1 := by
        rw [eq_div_iff hσ1pos.ne']
        ring
      rw [e, hE2, div_le_iff₀ hσ1pos]
      calc (logGain P N1 k 2 * Real.sqrt P.A0) ^ 2 = logGain P N1 k 2 ^ 2 * P.A0 := by grind
        _ ≤ εs / 4 * sig 1 := hsmall2
    have hsum : (∑ i ∈ Finset.Ico 1 j, sig i * tiltAlong P N1 k sig (i + 1) ^ 2) ≤ εs / 2 := by
      rcases Nat.lt_or_ge j 2 with hj1 | hj2
      · have : j = 1 := by omega
        subst this
        rw [Finset.Ico_self, Finset.sum_empty]
        linarith
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Finset.Ico_add_one_right_eq_Icc]
        have hg := geom_sum_Icc_le_two_mul (fun i ↦ sig i * tiltAlong P N1 k sig (i + 1) ^ 2) εs
          hε2 j' (by omega) ?_ ?_
        · linarith
        · intro i _ hij
          exact mul_nonneg (zero_le_one.trans (hσ1 i (by omega))) (sq_nonneg _)
        · intro i hi hij
          exact hv_tail i hi (by omega)
    calc logGain P N1 k m * (∑ i ∈ Finset.Ico 1 j, sig i * tiltAlong P N1 k sig (i + 1) ^ 2)
        ≤ logGain P N1 k m * (εs / 2) := mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hLm)
      _ = εs * (logGain P N1 k m / 2) := by ring
      _ ≤ εs * rateAlong P N1 k sig m := mul_le_mul_of_nonneg_left hΓ hε.le

/-- Under the clock law, `sig (i + 1) s (i + 2) ^ 2 ≤ εs sig i s (i + 1) ^ 2` along the scales. -/
private theorem sched_S14_v_tail {W : StageWindows} {P : DesignParams} {εs N1 : ℝ} {k : ℕ → ℕ}
    {sig : ℕ → ℝ} {m : ℕ} (hW : W.Valid) (hP : P.Admissible) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2)
    (hk : KAdmissible P k) (h1 : 1 ≤ N1) (hyM : masterThreshold W P εs ≤ Real.log N1)
    (hclk : SchedClockLaw W P N1 sig (m - 1)) :
    ∀ i : ℕ, 1 ≤ i → i + 2 ≤ m →
      sig (i + 1) * tiltAlong P N1 k sig (i + 2) ^ 2 ≤
        εs * (sig i * tiltAlong P N1 k sig (i + 1) ^ 2) := by
  have hσ1 : ∀ q : ℕ, q + 1 ≤ m → 1 ≤ sig q := clock_ge_one hW hP h1 hyM hclk
  have hL1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ εs * logGain P N1 k j ∧ 1 ≤ logGain P N1 k j :=
    fun j hj ↦ logGain_ge (W := W) hP hε hε2 h1 hyM k j hj
  have hE : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      tiltAlong P N1 k sig j * sig (j - 1) = logGain P N1 k j * sig (j - 2) :=
    fun j hj hjm ↦ tilt_mul_clock hclk j hj hjm
  intro i hi him
  have hcc := cross_carrier hW hP hε hk h1 hyM hclk i hi him
  have hEa := hE (i + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel, show i + 1 - 2 = i - 1 by omega] at hEa
  have hEb := hE (i + 2) (by omega) him
  rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega] at hEb
  have hσm : 1 ≤ sig (i - 1) := hσ1 (i - 1) (by omega)
  have hσi : 0 < sig i := one_pos.trans_le (hσ1 i (by omega))
  have hσp : 0 < sig (i + 1) := one_pos.trans_le (hσ1 (i + 1) (by omega))
  obtain ⟨-, hLa⟩ := hL1 (i + 1) (by omega)
  obtain ⟨-, hLb⟩ := hL1 (i + 2) (by omega)
  have key : logGain P N1 k (i + 2) ^ 2 * sig i ^ 3 ≤
      εs * (logGain P N1 k (i + 1) ^ 2 * sig (i - 1) ^ 2) * sig (i + 1) := by
    have hsq : logGain P N1 k (i + 2) ^ 2 ≤ logGain P N1 k (i + 2) ^ 4 := by
      calc logGain P N1 k (i + 2) ^ 2 = logGain P N1 k (i + 2) ^ 2 * 1 := (mul_one _).symm
        _ ≤ logGain P N1 k (i + 2) ^ 2 * logGain P N1 k (i + 2) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
        _ = logGain P N1 k (i + 2) ^ 4 := by ring
    have hone : 1 ≤ logGain P N1 k (i + 1) ^ 2 * sig (i - 1) ^ 2 := by
      have h1' : 1 ≤ logGain P N1 k (i + 1) ^ 2 := by nlinarith
      have h2' : 1 ≤ sig (i - 1) ^ 2 := by nlinarith
      nlinarith
    calc logGain P N1 k (i + 2) ^ 2 * sig i ^ 3 ≤ logGain P N1 k (i + 2) ^ 4 * sig i ^ 3 := by cas
      _ ≤ εs / 2 * sig (i + 1) := hcc
      _ ≤ εs * 1 * sig (i + 1) := by linarith [mul_pos hε hσp]
      _ ≤ εs * (logGain P N1 k (i + 1) ^ 2 * sig (i - 1) ^ 2) * sig (i + 1) := by cas
  refine le_of_mul_le_mul_right ?_ (mul_pos hσp hσi)
  calc sig (i + 1) * tiltAlong P N1 k sig (i + 2) ^ 2 * (sig (i + 1) * sig i)
      = (tiltAlong P N1 k sig (i + 2) * sig (i + 1)) ^ 2 * sig i := by ring
    _ = logGain P N1 k (i + 2) ^ 2 * sig i ^ 3 := by rw [hEb]; ring
    _ ≤ εs * (logGain P N1 k (i + 1) ^ 2 * sig (i - 1) ^ 2) * sig (i + 1) := key
    _ = εs * (logGain P N1 k (i + 1) * sig (i - 1)) ^ 2 * sig (i + 1) := by ring
    _ = εs * (tiltAlong P N1 k sig (i + 1) * sig i) ^ 2 * sig (i + 1) := by rw [hEa]
    _ = εs * (sig i * tiltAlong P N1 k sig (i + 1) ^ 2) * (sig (i + 1) * sig i) := by ring

/-- Beyond some `Nstar`, the clock law with S3 implies the schedule fact S14. -/
theorem sched_S14_of (W : StageWindows) (hW : W.Valid) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) →
      SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
      sched_S14 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig)
        (steerRateAlong P N1 k) m := by
  refine ⟨Real.exp (thresholdS14 W P εs), fun N1 hN1 k hk sig m hclk hS3 ↦ ?_⟩
  have hTm : masterThreshold W P εs ≤ thresholdS14 W P εs :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hTA : P.A0 / (5 * εs) ≤ thresholdS14 W P εs := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨hM2, _, -, -, -, -, -⟩ := masterThreshold_ge W P εs
  have hT0 : 0 ≤ thresholdS14 W P εs := by linarith
  obtain ⟨h1, hy⟩ := first_carrier_large hT0 hN1
  have hyM : masterThreshold W P εs ≤ Real.log N1 := hTm.trans hy
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hε1 : εs ≤ 1 := hε2.trans (by norm_num)
  have hσ1 : ∀ q : ℕ, q + 1 ≤ m → 1 ≤ sig q := clock_ge_one hW hP h1 hyM hclk
  have hsep : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m → sig (j - 1) ≤ εs / 2 * sig j :=
    clock_sep_half hW hP hε h1 hyM hclk
  have hL1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ εs * logGain P N1 k j ∧ 1 ≤ logGain P N1 k j :=
    fun j hj ↦ logGain_ge (W := W) hP hε hε2 h1 hyM k j hj
  have hLmono : ∀ j : ℕ, 1 ≤ j → logGain P N1 k j ≤ logGain P N1 k (j + 1) := by
    intro j hj
    have hQ : (Q P (j + 1) : ℝ) = (Q P j : ℝ) + 1 := by rw [Q_succ]; push_cast; ring
    have hQ1 : (1 : ℝ) ≤ (Q P j : ℝ) := by exact_mod_cast one_le_Q P j hj
    have hb : beta = 1 / 8 := rfl
    have h := logGain_succ_ge P N1 k hk h0 h1 1 zero_le_one j hj (by rw [hQ, hb]; nlinarith)
    simpa using h
  have hE : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      tiltAlong P N1 k sig j * sig (j - 1) = logGain P N1 k j * sig (j - 2) :=
    fun j hj hjm ↦ tilt_mul_clock hclk j hj hjm
  have hsm : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      0 < tiltAlong P N1 k sig j ∧ tiltAlong P N1 k sig j ≤ εs ∧
      2 * tiltAlong P N1 k sig j ≤ εs := by
    intro j hj hjm
    obtain ⟨hpos, hle, -, -, -, hvth, -⟩ := hS3.1 j hj hjm
    refine ⟨hpos, hle, ?_⟩
    have hCv := hW.Cvth_gt
    have hsS := hP.sStar_lt_one
    nlinarith [mul_pos hpos (sub_pos.2 hCv), mul_pos hε (sub_pos.2 hsS)]
  have hrate : ∀ j : ℕ, 2 ≤ j → j ≤ m →
      (1 - tiltAlong P N1 k sig j ^ 2 / 6) * (logGain P N1 k j * sig (j - 2)) ≤
        rateAlong P N1 k sig j ∧
        rateAlong P N1 k sig j ≤ logGain P N1 k j * sig (j - 2) :=
    fun j hj hjm ↦ rate_window hclk j hj hjm (zero_le_one.trans (hL1 j (by omega)).2)
  have hX : ∀ j : ℕ, 2 ≤ j →
      TimeRegularity.rateX (rateAlong P N1 k sig) (steerRateAlong P N1 k) j =
        logGain P N1 k j * rateAlong P N1 k sig j := by
    intro j hj
    unfold TimeRegularity.rateX
    rw [steerRateAlong_eq P N1 k j hj]
  have hii : ∀ i : ℕ, 2 ≤ i → i + 1 ≤ m →
      sig (i - 1) * tiltAlong P N1 k sig i ≤ εs * (sig i * tiltAlong P N1 k sig (i + 1)) := by
    intro i hi him
    have hEi := hE (i + 1) (by omega) him
    rw [Nat.add_sub_cancel, show i + 1 - 2 = i - 1 by omega] at hEi
    have hσ := hσ1 (i - 1) (by omega)
    obtain ⟨-, hsi, -⟩ := hsm i hi (by omega)
    obtain ⟨hLε, -⟩ := hL1 (i + 1) (by omega)
    calc sig (i - 1) * tiltAlong P N1 k sig i ≤ sig (i - 1) * 1 := by nlinarith
      _ = 1 * sig (i - 1) := by ring
      _ ≤ (εs * logGain P N1 k (i + 1)) * sig (i - 1) := by nlinarith
      _ = εs * (tiltAlong P N1 k sig (i + 1) * sig i) := by rw [hEi]; ring
      _ = εs * (sig i * tiltAlong P N1 k sig (i + 1)) := by ring
  have hv_tail := sched_S14_v_tail hW hP hε hε2 hk h1 hyM hclk
  refine ⟨?_, hii, ?_, ?_, ?_, ?_⟩
  · intro l hl hlm
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 3 := ⟨l - 3, by omega⟩
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
    have hE2 := hE (n + 2) (by omega) (by omega)
    rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at hE2
    have hE3 := hE (n + 3) (by omega) hlm
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at hE3
    obtain ⟨hG2lo, hG2hi⟩ := hrate (n + 2) (by omega) (by omega)
    rw [show n + 2 - 2 = n by omega] at hG2lo hG2hi
    obtain ⟨hG3lo, hG3hi⟩ := hrate (n + 3) (by omega) hlm
    rw [show n + 3 - 2 = n + 1 by omega] at hG3lo hG3hi
    obtain ⟨hs2pos, hs2le, hs2half⟩ := hsm (n + 2) (by omega) (by omega)
    obtain ⟨hs3pos, hs3le, -⟩ := hsm (n + 3) (by omega) hlm
    have hσ0 : 1 ≤ sig n := hσ1 n (by omega)
    have hσ1' : 1 ≤ sig (n + 1) := hσ1 (n + 1) (by omega)
    obtain ⟨-, hL2ge⟩ := hL1 (n + 2) (by omega)
    obtain ⟨-, hL3ge⟩ := hL1 (n + 3) (by omega)
    have hL2σ : 0 ≤ logGain P N1 k (n + 2) * sig n := by positivity
    have hL3σ : 0 ≤ logGain P N1 k (n + 3) * sig (n + 1) := by positivity
    have hc3 : logGain P N1 k (n + 3) * (tiltAlong P N1 k sig (n + 2) * sig (n + 1)) ≤
        εs * rateAlong P N1 k sig (n + 3) := by
      have ht := le_eps_window_factor εs (tiltAlong P N1 k sig (n + 3))
          (tiltAlong P N1 k sig (n + 2))
        hε2 hs3pos.le hs3le hs2half
      calc logGain P N1 k (n + 3) * (tiltAlong P N1 k sig (n + 2) * sig (n + 1))
          = tiltAlong P N1 k sig (n + 2) * (logGain P N1 k (n + 3) * sig (n + 1)) := by ring
        _ ≤ (εs * (1 - tiltAlong P N1 k sig (n + 3) ^ 2 / 6)) *
            (logGain P N1 k (n + 3) * sig (n + 1)) :=
            mul_le_mul_of_nonneg_right ht hL3σ
        _ = εs * ((1 - tiltAlong P N1 k sig (n + 3) ^ 2 / 6) *
            (logGain P N1 k (n + 3) * sig (n + 1))) := by
            ring
        _ ≤ εs * rateAlong P N1 k sig (n + 3) := mul_le_mul_of_nonneg_left hG3lo hε.le
    refine ⟨?_, ?_, hc3, ?_, ?_, ?_⟩
    · rw [hE2]
      exact hG2hi
    · rw [hE2]
      have hw := one_le_window_factor εs (tiltAlong P N1 k sig (n + 2)) hε2 hs2pos.le hs2le
      calc logGain P N1 k (n + 2) * sig n = 1 * (logGain P N1 k (n + 2) * sig n) := (one_mul _).symm
        _ ≤ ((1 + εs) * (1 - tiltAlong P N1 k sig (n + 2) ^ 2 / 6)) *
            (logGain P N1 k (n + 2) * sig n) :=
            mul_le_mul_of_nonneg_right hw hL2σ
        _ = (1 + εs) * ((1 - tiltAlong P N1 k sig (n + 2) ^ 2 / 6) *
            (logGain P N1 k (n + 2) * sig n)) := by
            ring
        _ ≤ (1 + εs) * rateAlong P N1 k sig (n + 2) := mul_le_mul_of_nonneg_left hG2lo (by linarith)
    · rw [hX (n + 3) (by omega)]
      calc logGain P N1 k (n + 3) ^ 2 * (tiltAlong P N1 k sig (n + 2) * sig (n + 1))
          = logGain P N1 k (n + 3) *
              (logGain P N1 k (n + 3) * (tiltAlong P N1 k sig (n + 2) * sig (n + 1))) := by ring
        _ ≤ logGain P N1 k (n + 3) * (εs * rateAlong P N1 k sig (n + 3)) :=
            mul_le_mul_of_nonneg_left hc3 (by linarith)
        _ = εs * (logGain P N1 k (n + 3) * rateAlong P N1 k sig (n + 3)) := by ring
    · rw [mul_comm (tiltAlong P N1 k sig (n + 2)) (sig (n + 1))]
      refine geom_sum_Icc_le (fun i ↦ sig i * tiltAlong P N1 k sig (i + 1)) εs hε.le (n + 1)
        (by omega) ?_ ?_
      · intro i hi hin
        have := hσ1 i (by omega)
        have := (hsm (i + 1) (by omega) (by omega)).1
        positivity
      · intro i hi hin
        exact hii (i + 1) (by omega) (by omega)
    · have hϖ := hS3.2.1 (n + 3) (by omega) hlm
      rw [tiltAmpAlong_eq P N1 k sig (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega] at hϖ
      calc rateAlong P N1 k sig (n + 3) * tiltAlong P N1 k sig (n + 3)
          ≤ (logGain P N1 k (n + 3) * sig (n + 1)) * tiltAlong P N1 k sig (n + 3) :=
            mul_le_mul_of_nonneg_right hG3hi hs3pos.le
        _ = sig (n + 1) * (logGain P N1 k (n + 3) * tiltAlong P N1 k sig (n + 3)) := by ring
        _ ≤ sig (n + 1) * (εs * tiltAlong P N1 k sig (n + 2)) :=
            mul_le_mul_of_nonneg_left hϖ (by linarith)
        _ = εs * (1 * (tiltAlong P N1 k sig (n + 2) * sig (n + 1))) := by ring
        _ ≤ εs * (logGain P N1 k (n + 3) * (tiltAlong P N1 k sig (n + 2) * sig (n + 1))) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            apply mul_le_mul_of_nonneg_right hL3ge
            have := hs2pos.le
            positivity
  · intro j hj hjm
    refine geom_sum_Icc_le (fun i ↦ tiltAlong P N1 k sig (i + 1) * sig i ^ 2) εs hε.le j hj ?_ ?_
    · intro i hi hij
      have := (hsm (i + 1) (by omega) (by omega)).1.le
      positivity
    · intro i hi hij
      have hEa := hE (i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, show i + 1 - 2 = i - 1 by omega] at hEa
      have hEb := hE (i + 2) (by omega) (by omega)
      rw [show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega] at hEb
      have hsa := hsep i hi (by omega)
      have hsb := hsep (i + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hsb
      have hσm : 0 ≤ sig (i - 1) := zero_le_one.trans (hσ1 (i - 1) (by omega))
      have hσi : 0 ≤ sig i := zero_le_one.trans (hσ1 i (by omega))
      have hσp : 0 ≤ sig (i + 1) := zero_le_one.trans (hσ1 (i + 1) (by omega))
      have hLm := hLmono (i + 1) (by omega)
      rw [show i + 1 + 1 = i + 2 by omega] at hLm
      have hLp : 0 ≤ logGain P N1 k (i + 1) := zero_le_one.trans (hL1 (i + 1) (by omega)).2
      have hchain : sig (i - 1) ≤ εs * sig (i + 1) := by
        calc sig (i - 1) ≤ εs / 2 * sig i := hsa
          _ ≤ εs / 2 * (εs / 2 * sig (i + 1)) := mul_le_mul_of_nonneg_left hsb (by positivity)
          _ = (εs * (εs / 4)) * sig (i + 1) := by ring
          _ ≤ (εs * 1) * sig (i + 1) := by
              apply mul_le_mul_of_nonneg_right _ hσp
              apply mul_le_mul_of_nonneg_left _ hε.le
              linarith
          _ = εs * sig (i + 1) := by ring
      calc tiltAlong P N1 k sig (i + 1) * sig i ^ 2
          = (tiltAlong P N1 k sig (i + 1) * sig i) * sig i := by ring
        _ = logGain P N1 k (i + 1) * sig (i - 1) * sig i := by rw [hEa]
        _ ≤ logGain P N1 k (i + 2) * (εs * sig (i + 1)) * sig i := by
            apply mul_le_mul_of_nonneg_right _ hσi
            exact mul_le_mul hLm hchain hσm (hLp.trans hLm)
        _ = εs * ((tiltAlong P N1 k sig (i + 2) * sig (i + 1)) * sig (i + 1)) := by rw [hEb]; ring
        _ = εs * (tiltAlong P N1 k sig (i + 1 + 1) * sig (i + 1) ^ 2) := by linarith
  · intro l hl hlm
    have hEl := hE l hl hlm
    have hσa : 1 ≤ sig (l - 1) := hσ1 (l - 1) (by omega)
    have hσb : 1 ≤ sig (l - 2) := hσ1 (l - 2) (by omega)
    have hlog : Real.log N1 ≤ Real.log (N P N1 l) := log_N1_le_log_N P N1 h0 h1 l (by omega)
    have h5 := five_log_le_logGain P N1 k l (log_N_nonneg P N1 h0 h1 l)
    have hA : P.A0 ≤ 5 * εs * Real.log N1 := by
      have := hTA.trans hy
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hLl : 0 ≤ logGain P N1 k l := by linarith [log_N_nonneg P N1 h0 h1 l]
    calc P.A0 ≤ 5 * εs * Real.log N1 := hA
      _ ≤ εs * logGain P N1 k l := by nlinarith
      _ = εs * (1 * logGain P N1 k l * 1) := by ring
      _ ≤ εs * (sig (l - 1) * logGain P N1 k l * sig (l - 2)) := by gcongr
      _ = εs * (sig (l - 1) * (tiltAlong P N1 k sig l * sig (l - 1))) := by rw [hEl]; ring
      _ = εs * (sig (l - 1) ^ 2 * tiltAlong P N1 k sig l) := by ring
  · exact hv_tail
  · exact sched_S14_sum_of hW hP εs hε hε2 hk h1 hy hclk hS3 hv_tail
end ScheduleItemsS2
end StageAux
end Skeleton
end AffineCore
