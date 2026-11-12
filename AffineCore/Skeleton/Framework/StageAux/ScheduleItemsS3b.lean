/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.ScheduleFacts
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux2
import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Framework.StageAux.ScheduleAux
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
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

/-!
# The schedule facts S12 and S15

S15, the facts about the tower (`N j > 1`, `j^2 ≤ log N j`, `Π j ≤ N j^{5/Q j}` and the recursion of
`log N`), holds beyond `e^{s15LogThreshold}` (`sched_S15_of`). S12, the decay of the steered rates
weighted by the clock quotients, holds beyond `s12LogThreshold` given the clock law, S3, S9 and S11
(`sched_S12_of`).
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleItemsS3b

open ScheduleAux ScheduleAux2 TheoremA

/-- The threshold on `log N1` for S15. -/
def s15LogThreshold (P : DesignParams) (εs : ℝ) : ℝ :=
  max (max (max 2 εs⁻¹) (max ((Q P 2 : ℕ) : ℝ) (2 * ((2 * gaugeExpLog : ℕ) : ℝ) ^ 2)))
    (max (32 * ((Q P 1 : ℕ) : ℝ) ^ 2) (8 * ((Q P 1 : ℕ) : ℝ) / 5 * Real.log P.N0))

/-- Beyond the S15 threshold, `y ≥ 2`. -/
private theorem two_le_of_threshold {P : DesignParams} {εs y : ℝ} (h : s15LogThreshold P εs ≤ y) :
    2 ≤ y :=
  le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) h

/-- Beyond the S15 threshold, `y ≥ 1/εs`. -/
private theorem inv_le_of_threshold {P : DesignParams} {εs y : ℝ}
    (h : s15LogThreshold P εs ≤ y) : εs⁻¹ ≤ y :=
  le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) h

/-- Beyond the S15 threshold, `y ≥ Q 2`. -/
private theorem Q_two_le_of_threshold {P : DesignParams} {εs y : ℝ} (h : s15LogThreshold P εs ≤ y) :
    ((Q P 2 : ℕ) : ℝ) ≤ y :=
  le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) h

/-- Beyond the S15 threshold, `y ≥ 2 (2 gaugeExpLog)^2`. -/
private theorem gaugeExp_le_of_threshold {P : DesignParams} {εs y : ℝ}
    (h : s15LogThreshold P εs ≤ y) :
    2 * ((2 * gaugeExpLog : ℕ) : ℝ) ^ 2 ≤ y :=
  le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) h

/-- Beyond the S15 threshold, `y ≥ 32 Q 1^2`. -/
private theorem Q_one_sq_le_of_threshold {P : DesignParams} {εs y : ℝ}
    (h : s15LogThreshold P εs ≤ y) :
    32 * ((Q P 1 : ℕ) : ℝ) ^ 2 ≤ y :=
  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h

/-- Beyond the S15 threshold, `y ≥ 8/5 Q 1 log N0`. -/
private theorem Q_one_log_N0_le_of_threshold {P : DesignParams} {εs y : ℝ}
    (h : s15LogThreshold P εs ≤ y) :
    8 * ((Q P 1 : ℕ) : ℝ) / 5 * Real.log P.N0 ≤ y :=
  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h

/-- Under the stated bounds on `log N1`, `Π 1 ≤ N 1^{5 / Q 1}`. -/
private theorem gaugePi_one_le (P : DesignParams) (hN0 : 1 ≤ P.N0) (N1 : ℝ) (hN1 : 1 ≤ N1)
    (hy1 : 32 * ((Q P 1 : ℕ) : ℝ) ^ 2 ≤ Real.log N1)
    (hy2 : 8 * ((Q P 1 : ℕ) : ℝ) / 5 * Real.log P.N0 ≤ Real.log N1) :
    gaugePi P N1 1 ≤ N P N1 1 ^ ((5 : ℝ) / (Q P 1 : ℝ)) := by
  set c : ℝ := ((Q P 1 : ℕ) : ℝ) with hc
  set y : ℝ := Real.log N1 with hy
  have hcpos : 0 < c := by
    rw [hc]; exact_mod_cast (one_le_Q P 1 le_rfl)
  have hN1pos : 0 < N1 := lt_of_lt_of_le one_pos hN1
  have hy0 : 0 ≤ y := Real.log_nonneg hN1
  have hscale : 0 < 2 * c / 5 := by positivity
  have hlog : y ^ gaugeExpLog ≤ Real.exp (y / (2 * c / 5)) := by
    refine ODE.pow_le_exp_div hscale hy0 ?_
    have : 2 * ((gaugeExpLog : ℕ) * (2 * c / 5)) ^ 2 = 32 * c ^ 2 := by
      simp [gaugeExpLog]; ring
    rw [this]; exact hy1
  have hN0' : P.N0 ^ gaugeExpN ≤ Real.exp (5 * y / (2 * c)) := by
    have h4 : (gaugeExpN : ℝ) * Real.log P.N0 ≤ 5 * y / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]
      have : (gaugeExpN : ℝ) * Real.log P.N0 * (2 * c) = 5 * (8 * c / 5 * Real.log P.N0) := by
        simp [gaugeExpN]; ring
      rw [this]
      linarith
    calc P.N0 ^ gaugeExpN = Real.exp ((gaugeExpN : ℝ) * Real.log P.N0) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (lt_of_lt_of_le one_pos hN0), mul_comm]
      _ ≤ Real.exp (5 * y / (2 * c)) := Real.exp_le_exp.2 h4
  have hsum : 5 * y / (2 * c) + y / (2 * c / 5) = Real.log N1 * (5 / c) := by ring
  change P.N0 ^ gaugeExpN * Real.log N1 ^ gaugeExpLog ≤ N1 ^ ((5 : ℝ) / c)
  calc P.N0 ^ gaugeExpN * Real.log N1 ^ gaugeExpLog
      ≤ Real.exp (5 * y / (2 * c)) * Real.exp (y / (2 * c / 5)) :=
        mul_le_mul hN0' hlog (pow_nonneg hy0 _) (Real.exp_pos _).le
    _ = Real.exp (Real.log N1 * (5 / c)) := by rw [← Real.exp_add, hsum]
    _ = N1 ^ ((5 : ℝ) / c) := by rw [Real.rpow_def_of_pos hN1pos]

/-- If `Q (m + 2) ≤ log N (m + 1)` and that log is large,
`Π (m + 2) ≤ N (m + 2)^{5 / Q (m + 2)}`. -/
private theorem gaugePi_add_two_le (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ)
    (hQ : (Q P (m + 2) : ℝ) ≤ Real.log (N P N1 (m + 1)))
    (hL : 2 * ((2 * gaugeExpLog : ℕ) : ℝ) ^ 2 ≤ Real.log (N P N1 (m + 1))) :
    gaugePi P N1 (m + 2) ≤ N P N1 (m + 2) ^ ((5 : ℝ) / (Q P (m + 2) : ℝ)) := by
  have h := gaugePi_le_N_pred_pow P N1 h0 h1 m hQ hL
  have hN0 : 0 ≤ N P N1 (m + 2) := zero_le_one.trans (one_le_N P N1 h0 h1 (m + 2))
  rw [N_pred_eq_rpow P N1 h0 h1 m, ← Real.rpow_natCast, ← Real.rpow_mul hN0] at h
  have he : ((Q P (m + 2) : ℝ)⁻¹ * ((gaugeExpN + 1 : ℕ) : ℝ)) = (5 : ℝ) / (Q P (m + 2) : ℝ) := by
    simp [gaugeExpN]; ring
  rwa [he] at h

/-- For an admissible design, `N1 ≥ e^{s15LogThreshold}` gives the schedule fact S15 at every
stage. -/
private theorem sched_S15_of (P : DesignParams) (hP : P.Admissible) (εs : ℝ) (hε : 0 < εs) (N1 : ℝ)
    (hN : Real.exp (s15LogThreshold P εs) ≤ N1) (m : ℕ) : sched_S15 P εs N1 m := by
  have h0 : 1 ≤ P.N0 := one_le_N0 P hP.one_le_A0
  have hN1pos : 0 < N1 := lt_of_lt_of_le (Real.exp_pos _) hN
  have hy : s15LogThreshold P εs ≤ Real.log N1 := by
    rw [← Real.log_exp (s15LogThreshold P εs)]
    exact Real.log_le_log (Real.exp_pos _) hN
  have hy2 : 2 ≤ Real.log N1 := two_le_of_threshold hy
  have h1 : 1 ≤ N1 := by
    have : 0 < Real.log N1 := by linarith
    exact (Real.log_pos_iff hN1pos.le).1 this |>.le
  have hq : 1 ≤ P.q0 := le_trans (by norm_num) hP.q0_large
  intro j hj1 hjm
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hlogN1 : Real.log N1 ≤ Real.log (N P N1 (i + 1)) :=
    log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)
  have hNpos : 0 < N P N1 (i + 1) := lt_of_lt_of_le one_pos (one_le_N P N1 h0 h1 (i + 1))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < Real.log (N P N1 (i + 1)) := by linarith
    exact (Real.log_pos_iff hNpos.le).1 this
  · have hinv : εs⁻¹ ≤ Real.log (N P N1 (i + 1)) := (inv_le_of_threshold hy).trans hlogN1
    have := mul_le_mul_of_nonneg_left hinv hε.le
    rwa [mul_inv_cancel₀ hε.ne'] at this
  · exact_mod_cast sq_le_log_N P N1 hy2 hq i
  · have hgeom := log_N_ge_geom P N1 (by linarith) i
    have hQ1 : ((Q P 1 : ℕ) : ℝ) ≤ (P.q0 + 2 : ℝ) := by
      have : Q P 1 = P.q0 + 1 := rfl
      rw [this]; push_cast; linarith
    have hQ1nn : 0 ≤ ((Q P 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.add_sub_cancel]
    calc ((Q P 1 : ℕ) : ℝ) ^ i * Real.log N1 ≤ (P.q0 + 2 : ℝ) ^ i * Real.log N1 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hQ1nn hQ1 i) (by linarith)
      _ ≤ Real.log (N P N1 (i + 1)) := hgeom
  · rcases i with _ | i
    · exact gaugePi_one_le P h0 N1 h1 (Q_one_sq_le_of_threshold hy)
          (Q_one_log_N0_le_of_threshold hy)
    · have hlog' : Real.log N1 ≤
          Real.log (N P N1 (i + 1)) := log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)
      exact gaugePi_add_two_le P N1 h0 h1 i
        (Q_le_log_N_pred P N1 h0 h1 (Q_two_le_of_threshold hy) hy2 i)
        ((gaugeExp_le_of_threshold hy).trans hlog')
  · intro hj2
    rcases i with _ | i
    · exact absurd hj2 (by omega)
    · have hlog' : Real.log N1 ≤
          Real.log (N P N1 (i + 1)) := log_N1_le_log_N P N1 h0 h1 (i + 1) (by omega)
      refine ⟨?_, ?_⟩
      · rw [Nat.add_sub_cancel]
        exact log_N_add_two P N1 i
      · rw [Nat.add_sub_cancel]
        exact log_N_pow_le_N_pred P N1 h0 h1 i
          (Q_le_log_N_pred P N1 h0 h1 (Q_two_le_of_threshold hy) hy2 i)
          ((gaugeExp_le_of_threshold hy).trans hlog')

/-- Beyond some `Nstar`, the schedule fact S15 holds. -/
theorem sched_S15_exists (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) → sched_S15 P εs N1 m :=
  ⟨Real.exp (s15LogThreshold P εs), fun N1 hN _ _ _ m _ ↦ sched_S15_of P hP εs hε N1 hN m⟩

/-- Under the clock law, `sig j > 0` for `1 ≤ j < m`. -/
private theorem sig_pos_of_clockLaw {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ}
    {m : ℕ}
    (hclk : SchedClockLaw W P N1 sig (m - 1)) {j : ℕ} (hj : 1 ≤ j) (hjm : j + 1 ≤ m) : 0 < sig j :=
  (hclk.2 j hj (by omega)).1

/-- Under the clock law, `sig j ≥ 0` for `j < m`. -/
private theorem sig_nonneg_of_clockLaw {W : LemmaSWindows} {P : DesignParams} {N1 : ℝ} {sig : ℕ → ℝ}
    {m : ℕ} (hclk : SchedClockLaw W P N1 sig (m - 1)) {j : ℕ} (hjm : j + 1 ≤ m) : 0 ≤ sig j := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [hj, hclk.1]; exact Real.sqrt_nonneg _
  · exact (sig_pos_of_clockLaw hclk hj hjm).le

/-- The threshold on `log N1` for S12. -/
def s12LogThreshold (W : LemmaSWindows) (P : DesignParams) (εs : ℝ) : ℝ :=
  max (2 * (2 * (4 / beta)) ^ 2)
    (4 / beta * Real.log (((Q P 2 : ℕ) : ℝ) ^ 4 * P.A0 /
      (εs * P.Lambda1 * (P.sStar - P.sStar ^ 3 / 6) * Real.sqrt P.A0 * Real.sqrt W.cSig)))

/-- The base term of S12: `L2^2 A0 / sig1 ≤ εs X1` under the bounds on `L2`, `sig1` and `X1`. -/
private theorem edge_zero_bound {W : LemmaSWindows} {P : DesignParams} {εs N1 L2 sig1 X1 : ℝ}
    (hP : P.Admissible) (hε : 0 < εs) (hN1 : 1 ≤ N1)
    (hN : s12LogThreshold W P εs ≤ Real.log N1)
    (hL2 : L2 ≤ ((Q P 2 : ℕ) : ℝ) ^ 2 * Real.log N1) (hL20 : 0 ≤ L2)
    (hsig1 : W.cSig * N1 ^ beta ≤ sig1 ^ 2) (hsig1pos : 0 < sig1)
    (hX1 : P.Lambda1 * ((P.sStar - P.sStar ^ 3 / 6) * P.sigma0) ≤ X1) :
    L2 ^ 2 * P.A0 / sig1 ≤ εs * X1 := by
  set y : ℝ := Real.log N1 with hy
  set Q2 : ℝ := ((Q P 2 : ℕ) : ℝ) with hQ2
  set K : ℝ := εs * P.Lambda1 * (P.sStar - P.sStar ^ 3 / 6) * Real.sqrt P.A0 *
      Real.sqrt W.cSig with hK
  have hy0 : 0 ≤ y := Real.log_nonneg hN1
  have hN1pos : 0 < N1 := lt_of_lt_of_le one_pos hN1
  have hA0 : 1 ≤ P.A0 := hP.one_le_A0
  have hs : 0 < P.sStar - P.sStar ^ 3 / 6 := by
    have h1 := hP.sStar_pos
    have h2 := hP.sStar_lt_one
    have hs3 : P.sStar ^ 3 ≤ P.sStar ^ 1 := pow_le_pow_of_le_one h1.le h2.le (by norm_num)
    rw [pow_one] at hs3
    linarith
  have hcSig : 0 < W.cSig := Real.exp_pos _
  have hKpos : 0 < K := by
    rw [hK]
    have := hP.Lambda1_pos
    positivity
  have hβ : 0 < beta := by unfold beta; norm_num
  have hy1 : 2 * (2 * (4 / beta)) ^ 2 ≤ y := le_trans (le_max_left _ _) hN
  have hy2 : 4 / beta * Real.log (Q2 ^ 4 * P.A0 / K) ≤ y := le_trans (le_max_right _ _) hN
  have hsq : y ^ 2 ≤ Real.exp (y / (4 / beta)) :=
    ODE.pow_le_exp_div (by positivity) hy0 (by simpa using hy1)
  have hconst : Q2 ^ 4 * P.A0 ≤ K * Real.exp (beta * y / 4) := by
    have hq : 0 < Q2 ^ 4 * P.A0 := by
      have : 0 < Q2 := by rw [hQ2]; exact_mod_cast one_le_Q P 2 (by omega)
      positivity
    have h1 : Real.log (Q2 ^ 4 * P.A0 / K) ≤ beta * y / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hβ] at hy2
      linarith
    have h2 := Real.exp_le_exp.2 h1
    rw [Real.exp_log (div_pos hq hKpos), div_le_iff₀ hKpos] at h2
    linarith [h2]
  have hsig1ge : Real.sqrt W.cSig * Real.exp (beta * y / 2) ≤ sig1 := by
    have hN1β : N1 ^ beta = Real.exp (beta * y) := by
      rw [Real.rpow_def_of_pos hN1pos, hy, mul_comm]
    have h1 : (Real.sqrt W.cSig * Real.exp (beta * y / 2)) ^ 2 ≤ sig1 ^ 2 := by
      calc (Real.sqrt W.cSig * Real.exp (beta * y / 2)) ^ 2
          = W.cSig * (Real.exp (beta * y / 2) * Real.exp (beta * y / 2)) := by grind
        _ = W.cSig * N1 ^ beta := by rw [← Real.exp_add, hN1β]; ring_nf
        _ ≤ sig1 ^ 2 := hsig1
    exact (sq_le_sq₀ (by positivity) hsig1pos.le).1 h1
  rw [div_le_iff₀ hsig1pos]
  have hL2sq : L2 ^ 2 ≤ (Q2 ^ 2 * y) ^ 2 := pow_le_pow_left₀ hL20 hL2 2
  calc L2 ^ 2 * P.A0 ≤ (Q2 ^ 2 * y) ^ 2 * P.A0 := mul_le_mul_of_nonneg_right hL2sq (by linarith)
    _ = (Q2 ^ 4 * P.A0) * y ^ 2 := by ring
    _ ≤ (K * Real.exp (beta * y / 4)) * Real.exp (y / (4 / beta)) :=
        mul_le_mul hconst hsq (by positivity) (by positivity)
    _ = K * Real.exp (beta * y / 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 1; congr 1; field_simp; ring
    _ = εs * (P.Lambda1 * ((P.sStar - P.sStar ^ 3 / 6) * Real.sqrt P.A0)) *
          (Real.sqrt W.cSig * Real.exp (beta * y / 2)) := by rw [hK]; ring
    _ ≤ εs * X1 * sig1 := by
        have hX1' : P.Lambda1 * ((P.sStar - P.sStar ^ 3 / 6) * Real.sqrt P.A0) ≤ X1 := by
          simpa [DesignParams.sigma0] using hX1
        have hX1nn : 0 ≤ P.Lambda1 * ((P.sStar - P.sStar ^ 3 / 6) * Real.sqrt P.A0) := by
          have := hP.Lambda1_pos; positivity
        have hb : 0 ≤ Real.sqrt W.cSig * Real.exp (beta * y / 2) := by positivity
        calc εs * (P.Lambda1 * ((P.sStar - P.sStar ^ 3 / 6) * Real.sqrt P.A0)) *
              (Real.sqrt W.cSig * Real.exp (beta * y / 2))
            ≤ εs * X1 * (Real.sqrt W.cSig * Real.exp (beta * y / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1' hε.le) hb
          _ ≤ εs * X1 * sig1 :=
              mul_le_mul_of_nonneg_left hsig1ge (mul_nonneg hε.le (hX1nn.trans hX1'))

/-- Beyond the S12 threshold, the clock law with S3, S9 and S11 implies the schedule fact S12. -/
private theorem sched_S12_of (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs)
    (hε2 : εs ≤ 1 / 2) (N1 : ℝ) (hN1 : 1 ≤ N1) (hN : s12LogThreshold W P εs ≤ Real.log N1)
    (k : ℕ → ℕ) (sig s Gam Lam varpi : ℕ → ℝ) (m : ℕ) (hclk : SchedClockLaw W P N1 sig (m - 1))
    (h3 : SchedS3 W P εs N1 k s varpi m) (h9 : SchedS9 P εs N1 k sig s Gam Lam varpi m)
    (h11 : sched_S11 P εs Gam Lam varpi m) : sched_S12 εs sig Gam Lam m := by
  have hδ0 : 0 ≤ εs := hε.le
  have hδ1 : 0 ≤ 1 - εs := by linarith
  have h1ε1 : 1 ≤ 1 + εs := by linarith
  have hs : 0 ≤ P.sStar - P.sStar ^ 3 / 6 := by
    have h1 := hP.sStar_pos
    have h2 := hP.sStar_lt_one
    have hs3 : P.sStar ^ 3 ≤ P.sStar ^ 1 := pow_le_pow_of_le_one h1.le h2.le (by norm_num)
    rw [pow_one] at hs3
    linarith
  have hXnn : ∀ j, 1 ≤ j → j ≤ m → 0 ≤ rateX Gam Lam j := by
    intro j hj hjm
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hj1 : j = 1 := by omega
      subst hj1
      obtain ⟨-, hG1, -, hX1, -⟩ := h9.2 hjm
      rw [hX1]
      have hσ0 : 0 ≤ P.sigma0 := Real.sqrt_nonneg _
      have : 0 ≤ Gam 1 := le_trans (mul_nonneg hs hσ0) hG1
      exact mul_nonneg hP.Lambda1_pos.le this
    · obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := h9.1 j hj2 hjm
      have hσ : 0 ≤ sig (j - 2) := sig_nonneg_of_clockLaw hclk (by omega)
      exact le_trans (mul_nonneg hδ1 (by positivity)) h7
  have hi : ∀ p l : ℕ, p + 2 ≤ l → l ≤ m →
      clockQuot sig p l * rateX Gam Lam l ≤
        (1 + εs) * εs ^ (l - p - 1) * rateX Gam Lam (p + 1) := by
    intro p l hpl hlm
    have hσl : 0 < sig (l - 1) := sig_pos_of_clockLaw hclk (by omega) (by omega)
    have hσp : 0 ≤ sig p := sig_nonneg_of_clockLaw hclk (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h10, -⟩ := h9.1 l (by omega) hlm
    have hA : clockQuot sig p l * rateX Gam Lam l ≤ sig p * steerWeight P.cLam P.sStar varpi l := by
      unfold clockQuot
      calc sig p / sig (l - 1) * rateX Gam Lam l
          ≤ sig p / sig (l - 1) * (steerWeight P.cLam P.sStar varpi l * sig (l - 1)) :=
            mul_le_mul_of_nonneg_left h10 (div_nonneg hσp hσl.le)
        _ = sig p * steerWeight P.cLam P.sStar varpi l := by field_simp
    have hB : ∀ n₀, 1 ≤ n₀ → n₀ ≤ l →
        steerWeight P.cLam P.sStar varpi l ≤
          steerWeight P.cLam P.sStar varpi n₀ * εs ^ (l - n₀) := by
      intro n₀ hn₀ hn₀l
      exact geom_decay_upto (a := fun j ↦ steerWeight P.cLam P.sStar varpi j) (N := m) le_rfl hδ0
        (fun n hn hnm ↦ h11.1 n (by omega) hnm) l hn₀l hlm
    rcases Nat.eq_zero_or_pos p with hp0 | hp1
    · subst hp0
      have hm2 : 2 ≤ m := by omega
      obtain ⟨hs2, -, -, -, -, -, -, -, -, hlam2, -⟩ := h9.1 2 le_rfl hm2
      obtain ⟨-, hG1, -, hX1, -⟩ := h9.2 (by omega)
      obtain ⟨-, -, hL2⟩ := h3.2.2 2 (by omega) hm2
      obtain ⟨-, hL2'⟩ := hL2 le_rfl
      have hσ0 : sig 0 = P.sigma0 := hclk.1
      have hσ1 : 0 < sig 1 := sig_pos_of_clockLaw hclk le_rfl hm2
      obtain ⟨_, hw1, _⟩ := hclk.2 1 le_rfl (by omega)
      have hσ0pos : 0 < sig 0 := by
        rw [hσ0]; unfold DesignParams.sigma0; exact Real.sqrt_pos.2 (by linarith [hP.one_le_A0])
      have hs2pos : 0 < s 2 := (h3.1 2 le_rfl hm2).1
      have hL2nn : 0 ≤ logGain P N1 k 2 := by
        have : 0 < s 2 * sig (2 - 1) := mul_pos hs2pos hσ1
        rw [hs2] at this
        exact le_of_lt ((pos_iff_pos_of_mul_pos this).2 hσ0pos) |> fun h ↦ h
      have hkey : sig 0 * steerWeight P.cLam P.sStar varpi 2 =
          logGain P N1 k 2 ^ 2 * P.A0 / sig 1 := by
        rw [hlam2, eq_div_iff hσ1.ne']
        have hs2' : s 2 * sig 1 = logGain P N1 k 2 * sig 0 := by simpa using hs2
        have hA0 : sig 0 * sig 0 = P.A0 := by
          rw [hσ0]; unfold DesignParams.sigma0; exact Real.mul_self_sqrt
              (by linarith [hP.one_le_A0])
        calc sig 0 * (logGain P N1 k 2 * s 2) * sig 1 =
              logGain P N1 k 2 * sig 0 * (s 2 * sig 1) := by ring
          _ = logGain P N1 k 2 * sig 0 * (logGain P N1 k 2 * sig 0) := by rw [hs2']
          _ = logGain P N1 k 2 ^ 2 * (sig 0 * sig 0) := by ring
          _ = logGain P N1 k 2 ^ 2 * P.A0 := by rw [hA0]
      have hX1' : P.Lambda1 * ((P.sStar - P.sStar ^ 3 / 6) * P.sigma0) ≤ rateX Gam Lam 1 := by
        rw [hX1]; exact mul_le_mul_of_nonneg_left hG1 hP.Lambda1_pos.le
      have hL2'' : logGain P N1 k 2 ≤ ((Q P 2 : ℕ) : ℝ) ^ 2 * Real.log N1 := hL2'
      have hw1' : W.cSig * N1 ^ beta ≤ sig 1 ^ 2 := hw1
      have hedge : logGain P N1 k 2 ^ 2 * P.A0 / sig 1 ≤ εs * rateX Gam Lam 1 :=
        edge_zero_bound hP hε hN1 hN hL2'' hL2nn hw1' hσ1 hX1'
      have hl2 : 2 ≤ l := by omega
      calc clockQuot sig 0 l * rateX Gam Lam l ≤ sig 0 * steerWeight P.cLam P.sStar varpi l := hA
        _ ≤ sig 0 * (steerWeight P.cLam P.sStar varpi 2 * εs ^ (l - 2)) :=
            mul_le_mul_of_nonneg_left (hB 2 (by omega) hl2) hσ0pos.le
        _ = sig 0 * steerWeight P.cLam P.sStar varpi 2 * εs ^ (l - 2) := by ring
        _ ≤ εs * rateX Gam Lam 1 * εs ^ (l - 2) := by
            rw [hkey]
            exact mul_le_mul_of_nonneg_right hedge (pow_nonneg hδ0 _)
        _ = 1 * (εs ^ (l - 0 - 1) * rateX Gam Lam (0 + 1)) := by
            have : l - 0 - 1 = (l - 2) + 1 := by omega
            rw [this, pow_succ, Nat.zero_add]; ring
        _ ≤ (1 + εs) * (εs ^ (l - 0 - 1) * rateX Gam Lam (0 + 1)) :=
            mul_le_mul_of_nonneg_right h1ε1
              (mul_nonneg (pow_nonneg hδ0 _) (hXnn 1 le_rfl (by omega)))
        _ = (1 + εs) * εs ^ (l - 0 - 1) * rateX Gam Lam (0 + 1) := by ring
    · have hp1m : p + 1 ≤ m := by omega
      obtain ⟨-, -, -, -, -, -, -, _, -, -, -, h11', -⟩ := h9.1 (p + 1) (by omega) hp1m
      have hpp : p + 1 - 1 = p := by omega
      rw [hpp] at h11'
      have hXp : 0 ≤ rateX Gam Lam (p + 1) := hXnn (p + 1) (by omega) hp1m
      calc clockQuot sig p l * rateX Gam Lam l ≤ sig p * steerWeight P.cLam P.sStar varpi l := hA
        _ ≤ sig p * (steerWeight P.cLam P.sStar varpi (p + 1) * εs ^ (l - (p + 1))) :=
            mul_le_mul_of_nonneg_left (hB (p + 1) (by omega) (by omega)) hσp
        _ = steerWeight P.cLam P.sStar varpi (p + 1) * sig p * εs ^ (l - (p + 1)) := by ring
        _ ≤ (1 + εs) * rateX Gam Lam (p + 1) * εs ^ (l - (p + 1)) :=
            mul_le_mul_of_nonneg_right h11' (pow_nonneg hδ0 _)
        _ = (1 + εs) * εs ^ (l - p - 1) * rateX Gam Lam (p + 1) := by grind
  refine ⟨hi, ?_⟩
  intro p n hpm hnm
  have hXp : 0 ≤ rateX Gam Lam (p + 1) := hXnn (p + 1) (by omega) hpm
  have h1ε : 0 < 1 - εs := by linarith
  have hsum : ∑ l ∈ Finset.Icc (p + 2) n, clockQuot sig p l * rateX Gam Lam l ≤
      ∑ l ∈ Finset.Icc (p + 2) n, (1 + εs) * εs ^ (l - p - 1) * rateX Gam Lam (p + 1) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.1 hl
    exact hi p l hl1 (hl2.trans hnm)
  have hc0 : 0 ≤ (1 + εs) * εs * rateX Gam Lam (p + 1) := by positivity
  have hgeom : ∑ l ∈ Finset.Icc (p + 2) n, (1 + εs) * εs ^ (l - p - 1) * rateX Gam Lam (p + 1) ≤
      (1 + εs) * εs * rateX Gam Lam (p + 1) / (1 - εs) := by
    refine geom_sum_le (a := fun l ↦ (1 + εs) * εs ^ (l - p - 1) * rateX Gam Lam (p + 1))
        (n₀ := p + 2)
      (c := (1 + εs) * εs * rateX Gam Lam (p + 1)) (r := εs) ?_ hc0 hε.le (by linarith) ?_ n
    · have : p + 2 - p - 1 = 1 := by omega
      simp only [this, pow_one, le_refl]
    · intro q hq
      have : q + 1 - p - 1 = (q - p - 1) + 1 := by omega
      simp only [this, pow_succ]
      nlinarith [pow_nonneg hε.le (q - p - 1), hXp, hε.le]
  have := hsum.trans hgeom
  rw [le_div_iff₀ h1ε] at this
  linarith

/-- Beyond some `Nstar`, the clock law with S3, S9 and S11 implies S12. -/
theorem sched_S12_exists (W : LemmaSWindows) (P : DesignParams) (hP : P.Admissible)
    (εs : ℝ) (hε : 0 < εs) (hε2 : εs ≤ 1 / 2) :
    ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k → ∀ sig : ℕ → ℝ, ∀ m : ℕ,
      SchedClockLaw W P N1 sig (m - 1) →
      SchedS3 W P εs N1 k (tiltAlong P N1 k sig) (tiltAmpAlong P N1 k sig) m →
      SchedS9 P εs N1 k sig (tiltAlong P N1 k sig) (rateAlong P N1 k sig) (steerRateAlong P N1 k)
        (tiltAmpAlong P N1 k sig) m →
      sched_S11 P εs (rateAlong P N1 k sig) (steerRateAlong P N1 k) (tiltAmpAlong P N1 k sig) m →
      sched_S12 εs sig (rateAlong P N1 k sig) (steerRateAlong P N1 k) m := by
  refine ⟨max 1 (Real.exp (s12LogThreshold W P εs)), fun N1 hN k _ sig m hclk h3 h9 h11 ↦ ?_⟩
  have hN1 : 1 ≤ N1 := (le_max_left _ _).trans hN
  have hexp : Real.exp (s12LogThreshold W P εs) ≤ N1 := (le_max_right _ _).trans hN
  have hlog : s12LogThreshold W P εs ≤ Real.log N1 := by
    rw [← Real.log_exp (s12LogThreshold W P εs)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  exact sched_S12_of W P hP εs hε hε2 N1 hN1 hlog k sig _ _ _ _ m hclk h3 h9 h11

end ScheduleItemsS3b
end StageAux
end Skeleton
end AffineCore
