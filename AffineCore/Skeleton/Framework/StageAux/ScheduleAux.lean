/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Schedule
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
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
# Arithmetic of the frequency tower and the schedule

Facts about the schedule of `AffineCore.Design.Statement.Schedule`. The exponents `Q m = q0 + m`
grow by one per stage, `log N (m + 2) = Q (m + 2) log N (m + 1)`, the frequencies are at least `1`
and increase, and the log gains `logGain m` lie between `5 log N m` and `Q m log N m`, hence below
`(log N m)^2`. For `m ≥ 2` the stage tilt, rate, tilt amplitude, steering rate and kick range have
closed forms in the log gain `L` and the two previous scales (`stageTilt_eq` to `steerRange_eq`),
with the rate between `(1 - tilt^2/6) L σ''` and `L σ''`. The first stage has rate `σ' sin s*`.
-/

public section

noncomputable section

open Real

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ScheduleAux

/-- `q0 + 2 ≤ Q (m + 2)`. -/
theorem q0_add_two_le_Q (P : DesignParams) (m : ℕ) : P.q0 + 2 ≤ Q P (m + 2) := by
  unfold Q; omega

/-- `Q m ≥ 1` for `m ≥ 1`. -/
theorem one_le_Q (P : DesignParams) (m : ℕ) (hm : 1 ≤ m) : 1 ≤ Q P m := by
  unfold Q; omega

/-- `Q (m + 1) = Q m + 1`. -/
theorem Q_succ (P : DesignParams) (m : ℕ) : Q P (m + 1) = Q P m + 1 := by rfl

/-- `log N (m + 2) = Q (m + 2) · log N (m + 1)`. -/
theorem log_N_add_two (P : DesignParams) (N1 : ℝ) (m : ℕ) :
    Real.log (N P N1 (m + 2)) = (Q P (m + 2) : ℝ) * Real.log (N P N1 (m + 1)) := by
  rw [N, Real.log_pow]

/-- For `A0 ≥ 1`, the base frequency `N0` is at least `1`. -/
theorem one_le_N0 (P : DesignParams) (hA : 1 ≤ P.A0) : 1 ≤ P.N0 := by
  unfold DesignParams.N0 datumN0
  have h : 0 < Real.sqrt P.A0 / 2 := by positivity
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 h))

/-- With `N0 ≥ 1` and `N1 ≥ 1`, every frequency of the tower is at least `1`. -/
theorem one_le_N (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) :
    ∀ m : ℕ, 1 ≤ N P N1 m
  | 0 => h0
  | 1 => h1
  | (m + 2) => by
      rw [N]
      exact one_le_pow₀ (one_le_N P N1 h0 h1 (m + 1))

/-- With `N0 ≥ 1` and `N1 ≥ 1`, every `log N m` is nonnegative. -/
theorem log_N_nonneg (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ) :
    0 ≤ Real.log (N P N1 m) :=
  Real.log_nonneg (one_le_N P N1 h0 h1 m)

/-- `log N (m + 1) ≤ log N (m + 2)`. -/
theorem log_N_succ_le (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ) :
    Real.log (N P N1 (m + 1)) ≤ Real.log (N P N1 (m + 2)) := by
  rw [log_N_add_two]
  have hQ : (1 : ℝ) ≤ (Q P (m + 2) : ℝ) := by exact_mod_cast one_le_Q P (m + 2) (by omega)
  have hl := log_N_nonneg P N1 h0 h1 (m + 1)
  nlinarith

/-- `N (m + 1) ≤ N (m + 2)`. -/
theorem N_succ_le (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ) :
    N P N1 (m + 1) ≤ N P N1 (m + 2) := by
  have ha := one_le_N P N1 h0 h1 (m + 1)
  have hb := one_le_N P N1 h0 h1 (m + 2)
  exact (Real.log_le_log_iff (by linarith) (by linarith)).1 (log_N_succ_le P N1 h0 h1 m)

/-- `log N1 ≤ log N m` for every `m ≥ 1`. -/
theorem log_N1_le_log_N (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) :
    ∀ m : ℕ, 1 ≤ m → Real.log N1 ≤ Real.log (N P N1 m)
  | 0 => fun h ↦ absurd h (by omega)
  | 1 => fun _ ↦ le_rfl
  | (m + 2) => fun _ ↦
      (log_N1_le_log_N P N1 h0 h1 (m + 1) (by omega)).trans (log_N_succ_le P N1 h0 h1 m)

/-- If `Q 2 ≤ log N1` and `log N1 ≥ 2`, then `Q (m + 2) ≤ log N (m + 1)` for every `m`. -/
theorem Q_le_log_N_pred (P : DesignParams) (N1 : ℝ) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1)
    (hy : (Q P 2 : ℝ) ≤ Real.log N1) (h2 : 2 ≤ Real.log N1) :
    ∀ m : ℕ, (Q P (m + 2) : ℝ) ≤ Real.log (N P N1 (m + 1))
  | 0 => hy
  | (m + 1) => by
      rw [log_N_add_two, Q_succ P (m + 2), Nat.cast_add, Nat.cast_one]
      have hQ : (1 : ℝ) ≤ (Q P (m + 2) : ℝ) := by exact_mod_cast one_le_Q P (m + 2) (by omega)
      have hl : 2 ≤ Real.log (N P N1 (m + 1)) :=
        h2.trans (log_N1_le_log_N P N1 h0 h1 (m + 1) (by omega))
      nlinarith

/-- `5 log N m ≤ logGain m`. -/
theorem five_log_le_logGain (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ)
    (hN : 0 ≤ Real.log (N P N1 m)) : 5 * Real.log (N P N1 m) ≤ logGain P N1 k m := by
  unfold logGain beta
  nlinarith

/-- For admissible `k` and `q0 ≥ 200`, `logGain m ≤ Q m log N m` for `m ≥ 1`. -/
theorem logGain_le_Q_log (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hk : KAdmissible P k)
    (hq : 200 ≤ P.q0) (m : ℕ) (hm : 1 ≤ m) (hN : 0 ≤ Real.log (N P N1 m)) :
    logGain P N1 k m ≤ (Q P m : ℝ) * Real.log (N P N1 m) := by
  unfold logGain beta
  have h1 : k m ≤ Q P m / 120 := hk m hm
  have h2 : (k m : ℝ) * 120 ≤ (Q P m : ℝ) := by
    have : k m * 120 ≤ Q P m := (Nat.le_div_iff_mul_le (by norm_num)).1 h1
    exact_mod_cast this
  have h3 : (200 : ℝ) ≤ (Q P m : ℝ) := by
    have : 200 ≤ Q P m := by unfold Q; omega
    exact_mod_cast this
  nlinarith

/-- `logGain (m + 2) ≤ Q (m + 2)^2 log N (m + 1)`. -/
theorem logGain_le_Qsq_log_pred (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hk : KAdmissible P k)
    (hq : 200 ≤ P.q0) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (m : ℕ) :
    logGain P N1 k (m + 2) ≤ (Q P (m + 2) : ℝ) ^ 2 * Real.log (N P N1 (m + 1)) := by
  have h := logGain_le_Q_log P N1 k hk hq (m + 2) (by omega) (log_N_nonneg P N1 h0 h1 (m + 2))
  rw [log_N_add_two] at h
  nlinarith

/-- With `Q 2 ≤ log N1` and `log N1 ≥ 2`, `logGain (m + 2) ≤ (log N (m + 2))^2`. -/
theorem logGain_le_log_sq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hk : KAdmissible P k)
    (hq : 200 ≤ P.q0) (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (hy : (Q P 2 : ℝ) ≤ Real.log N1)
    (h2 : 2 ≤ Real.log N1) (m : ℕ) :
    logGain P N1 k (m + 2) ≤ Real.log (N P N1 (m + 2)) ^ 2 := by
  have h := logGain_le_Q_log P N1 k hk hq (m + 2) (by omega) (log_N_nonneg P N1 h0 h1 (m + 2))
  have hQ : (Q P (m + 2) : ℝ) ≤ Real.log (N P N1 (m + 2)) :=
    (Q_le_log_N_pred P N1 h0 h1 hy h2 m).trans (log_N_succ_le P N1 h0 h1 m)
  nlinarith

/-- `c logGain m ≤ logGain (m + 1)` when `c (Q m / 120 + 5 + β) ≤ (5 + β) Q (m + 1)`. -/
theorem logGain_succ_ge (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (hk : KAdmissible P k)
    (h0 : 1 ≤ P.N0) (h1 : 1 ≤ N1) (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hm : 1 ≤ m)
    (hcQ : c * ((Q P m : ℝ) / 120 + 5 + beta) ≤ (5 + beta) * (Q P (m + 1) : ℝ)) :
    c * logGain P N1 k m ≤ logGain P N1 k (m + 1) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hlog : Real.log (N P N1 (m' + 1 + 1)) =
      (Q P (m' + 1 + 1) : ℝ) * Real.log (N P N1 (m' + 1)) :=
    log_N_add_two P N1 m'
  have hl : 0 ≤ Real.log (N P N1 (m' + 1)) := log_N_nonneg P N1 h0 h1 (m' + 1)
  have hkm : (k (m' + 1) : ℝ) ≤ (Q P (m' + 1) : ℝ) / 120 := by
    have := hk (m' + 1) hm
    have h120 : ((Q P (m' + 1) / 120 : ℕ) : ℝ) ≤ (Q P (m' + 1) : ℝ) / 120 := Nat.cast_div_le
    exact (Nat.cast_le.2 this).trans h120
  unfold logGain
  rw [hlog]
  have hup : c * (((k (m' + 1) : ℝ) + 5 + beta) * Real.log (N P N1 (m' + 1))) ≤
      c * (((Q P (m' + 1) : ℝ) / 120 + 5 + beta) * Real.log (N P N1 (m' + 1))) := by
    gcongr
  have hdown : (5 + beta) * ((Q P (m' + 1 + 1) : ℝ) * Real.log (N P N1 (m' + 1))) ≤
      ((k (m' + 1 + 1) : ℝ) + 5 + beta) *
        ((Q P (m' + 1 + 1) : ℝ) * Real.log (N P N1 (m' + 1))) := by
    have hQl : 0 ≤ (Q P (m' + 1 + 1) : ℝ) * Real.log (N P N1 (m' + 1)) := by positivity
    nlinarith
  calc c * (((k (m' + 1) : ℝ) + 5 + beta) * Real.log (N P N1 (m' + 1)))
      ≤ c * (((Q P (m' + 1) : ℝ) / 120 + 5 + beta) * Real.log (N P N1 (m' + 1))) := hup
    _ = c * ((Q P (m' + 1) : ℝ) / 120 + 5 + beta) * Real.log (N P N1 (m' + 1)) := by ring
    _ ≤ (5 + beta) * (Q P (m' + 1 + 1) : ℝ) * Real.log (N P N1 (m' + 1)) := by gcongr
    _ = (5 + beta) * ((Q P (m' + 1 + 1) : ℝ) * Real.log (N P N1 (m' + 1))) := by ring
    _ ≤ _ := hdown

/-- For `m ≥ 2`, the stage tilt is `L σ'' / σ'`. -/
theorem stageTilt_eq (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) :
    stageTilt P m L σ'' σ' = L * σ'' / σ' := by
  unfold stageTilt
  rw [ite_eq_right (by omega)]

/-- For `m ≥ 2`, the stage rate is `σ' sin (L σ'' / σ')`. -/
private theorem stageRate_eq (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) :
    stageRate P m L σ'' σ' = σ' * Real.sin (L * σ'' / σ') := by
  unfold stageRate
  rw [stageTilt_eq P m hm]

/-- For `m ≥ 2`, the tilt amplitude is `L (L σ'' / σ')`. -/
theorem tiltAmplitude_eq (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) :
    tiltAmplitude P m L σ'' σ' = L * (L * σ'' / σ') := by
  unfold tiltAmplitude
  rw [ite_eq_right (by omega), stageTilt_eq P m hm]

/-- For `m ≥ 2`, the steering rate is the log gain `L`. -/
theorem steerRate_eq (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L : ℝ) : steerRate P m L = L := by
  unfold steerRate
  rw [ite_eq_right (by omega)]

/-- For `m ≥ 2`, the kick range is `cLam L sin (L σ'' / σ')`. -/
theorem steerRange_eq (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) :
    steerRange P m L σ'' σ' = P.cLam * L * Real.sin (L * σ'' / σ') := by
  unfold steerRange
  rw [ite_eq_right (by omega), stageTilt_eq P m hm]

/-- `stageTilt · σ' = L σ''`. -/
theorem stageTilt_mul_clock (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) (hσ' : σ' ≠ 0) :
    stageTilt P m L σ'' σ' * σ' = L * σ'' := by
  rw [stageTilt_eq P m hm]
  field_simp

/-- `tiltAmplitude · σ' = L^2 σ''`. -/
private theorem tiltAmplitude_mul_clock (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ)
    (hσ' : σ' ≠ 0) : tiltAmplitude P m L σ'' σ' * σ' = L ^ 2 * σ'' := by
  rw [tiltAmplitude_eq P m hm]
  field_simp

/-- If `L^2 σ'' ≤ ε σ'`, the tilt amplitude is at most `ε`. -/
theorem tiltAmplitude_le_of_mul_le (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' ε : ℝ)
    (hσ' : 0 < σ') (h : L ^ 2 * σ'' ≤ ε * σ') : tiltAmplitude P m L σ'' σ' ≤ ε := by
  rw [← mul_le_mul_iff_of_pos_right hσ', tiltAmplitude_mul_clock P m hm L σ'' σ' hσ'.ne']
  exact h

/-- If `Ln^4 σ₂^2 ≤ ε σ₁`, the tilt amplitude of stage `m + 3` is at most `ε` times the tilt of
stage `m + 2`. -/
theorem tiltAmplitude_le_mul_stageTilt (P : DesignParams) (m : ℕ) (Ln Lp σ₃ σ₂ σ₁ ε : ℝ)
    (hLn : 1 ≤ Ln) (hLp : 1 ≤ Lp) (hσ₃ : 1 ≤ σ₃) (hσ₂ : 0 < σ₂) (hσ₁ : 0 < σ₁) (hε : 0 ≤ ε)
    (h5 : Ln ^ 4 * σ₂ ^ 2 ≤ ε * σ₁) :
    tiltAmplitude P (m + 3) Ln σ₂ σ₁ ≤ ε * stageTilt P (m + 2) Lp σ₃ σ₂ := by
  rw [tiltAmplitude_eq P (m + 3) (by omega), stageTilt_eq P (m + 2) (by omega)]
  rw [show Ln * (Ln * σ₂ / σ₁) = Ln ^ 2 * σ₂ / σ₁ by ring, div_le_iff₀ hσ₁,
    show ε * (Lp * σ₃ / σ₂) * σ₁ = ε * Lp * σ₃ * σ₁ / σ₂ by ring, le_div_iff₀ hσ₂]
  have h1 : Ln ^ 2 * σ₂ * σ₂ ≤ Ln ^ 4 * σ₂ ^ 2 := by
    have : Ln ^ 2 ≤ Ln ^ 4 := pow_le_pow_right₀ hLn (by norm_num)
    nlinarith
  have h2 : ε * σ₁ ≤ ε * Lp * σ₃ * σ₁ := by
    have : 1 ≤ Lp * σ₃ := one_le_mul_of_one_le_of_one_le hLp hσ₃
    calc ε * σ₁ = ε * σ₁ * 1 := by ring
      _ ≤ ε * σ₁ * (Lp * σ₃) := by gcongr
      _ = ε * Lp * σ₃ * σ₁ := by ring
  linarith

/-- For `m ≥ 2`, the stage rate is at most `L σ''`. -/
theorem stageRate_le (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) (hL : 0 ≤ L)
    (hσ'' : 0 ≤ σ'') (hσ' : 0 < σ') : stageRate P m L σ'' σ' ≤ L * σ'' := by
  rw [stageRate_eq P m hm]
  have hs : 0 ≤ L * σ'' / σ' := by positivity
  calc σ' * Real.sin (L * σ'' / σ') ≤ σ' * (L * σ'' / σ') := by
        gcongr
        exact Real.sin_le hs
    _ = L * σ'' := by field_simp

/-- For `m ≥ 2`, the stage rate is at least `(1 - tilt^2 / 6) L σ''`. -/
theorem stageRate_ge (P : DesignParams) (m : ℕ) (hm : 2 ≤ m) (L σ'' σ' : ℝ) (hL : 0 ≤ L)
    (hσ'' : 0 ≤ σ'') (hσ' : 0 < σ') :
    (1 - stageTilt P m L σ'' σ' ^ 2 / 6) * (L * σ'') ≤ stageRate P m L σ'' σ' := by
  rw [stageTilt_eq P m hm, stageRate_eq P m hm]
  set s := L * σ'' / σ' with hs
  have hLs : L * σ'' = σ' * s := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  rcases eq_or_lt_of_le hs0 with h0 | h0
  · rw [hLs, ← h0, Real.sin_zero]
    simp
  · have hsin : s - s ^ 3 / 6 ≤ Real.sin s := (Real.sin_gt_sub_cube h0).le
    rw [hLs]
    calc (1 - s ^ 2 / 6) * (σ' * s) = σ' * (s - s ^ 3 / 6) := by ring
      _ ≤ σ' * Real.sin s := by gcongr

/-- The rate of the first stage is `σ' sin s*`. -/
theorem stageRate_one (P : DesignParams) (L σ'' σ' : ℝ) : stageRate P 1 L σ'' σ' =
    σ' * Real.sin P.sStar := by
  rfl

/-- The rate of the first stage lies between `(1 - s*^2/6) s* σ'` and `s* σ'`. -/
theorem stageRate_one_bounds (P : DesignParams) (L σ'' σ' : ℝ) (hσ' : 0 ≤ σ') (hs0 : 0 < P.sStar) :
    (1 - P.sStar ^ 2 / 6) * P.sStar * σ' ≤ stageRate P 1 L σ'' σ' ∧
      stageRate P 1 L σ'' σ' ≤ P.sStar * σ' := by
  rw [stageRate_one]
  constructor
  · calc (1 - P.sStar ^ 2 / 6) * P.sStar * σ' = σ' * (P.sStar - P.sStar ^ 3 / 6) := by ring
      _ ≤ σ' * Real.sin P.sStar := by
          gcongr
          exact (Real.sin_gt_sub_cube hs0).le
  · rw [mul_comm]
    gcongr
    exact Real.sin_le hs0.le

/-- `N (m + 2)^r = N (m + 1)^{Q (m + 2) r}`. -/
theorem N_add_two_rpow (P : DesignParams) (N1 : ℝ) (m : ℕ) (hN : 0 ≤ N P N1 (m + 1)) (r : ℝ) :
    N P N1 (m + 2) ^ r = N P N1 (m + 1) ^ ((Q P (m + 2) : ℝ) * r) := by
  rw [N, ← Real.rpow_natCast, ← Real.rpow_mul hN]

/-- From `c Nj^b ≤ σ^2`, `σ ≥ sqrt c · e^{(b/2) log Nj}`. -/
theorem clock_lower_exp (c Nj σ b : ℝ) (hc : 0 ≤ c) (hN : 0 < Nj) (hσ : 0 ≤ σ)
    (h : c * Nj ^ b ≤ σ ^ 2) : Real.sqrt c * Real.exp (b / 2 * Real.log Nj) ≤ σ := by
  have h1 : Real.exp (b / 2 * Real.log Nj) = Real.sqrt (Nj ^ b) := by
    rw [Real.rpow_def_of_pos hN, Real.sqrt_eq_rpow, ← Real.exp_mul]
    ring_nf
  rw [h1, ← Real.sqrt_mul hc, ← Real.sqrt_sq hσ]
  exact Real.sqrt_le_sqrt h

end ScheduleAux
end StageAux
end Skeleton
end AffineCore
