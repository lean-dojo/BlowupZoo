/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Enclosures.LogMoments
public import DeGregorio.Certificates.Residual.Enclosures.LogTableReplay

/-!
# Fixed-point replay of the shared moment kernels

Each moment is stored on the same `2⁻⁹⁶` grid. The degree-dependent radius
accounts for cancellation in the endpoint formula as well as logarithm and
storage rounding. Both bounds are checked against the complete rational
interval calculation; the proposed radius is never assumed to suffice.
-/

@[expose] public section

open CAS.Numerics

open CAS.Continuum RationalInterval

namespace DeGregorio.Certificates.Residual

/-- Radius proposed for a stored moment; containment must still pass the numerical check. -/
def storedMomentRadius (r : Fin 4) : ℚ := 2 ^ (8 + 5 * r.val) / 2 ^ 96

/-- The center of a fixed-point moment interval, shifted back from natural-number storage. -/
def storedMomentCenter (r : Fin 4) (value : ℕ) : ℚ :=
  (value : ℚ) / 2 ^ 96 - 1 + storedMomentRadius r

/-- Decode one stored moment into its proposed enclosing interval. -/
def storedMomentInterval (r : Fin 4) (value : ℕ) : RationalInterval where
  lo := storedMomentCenter r value - storedMomentRadius r
  hi := storedMomentCenter r value + storedMomentRadius r
  hle := by
    have h : 0 ≤ storedMomentRadius r := by unfold storedMomentRadius; positivity
    linarith

/-- Membership controls the error of the fixed-point approximation used in convolution. -/
theorem storedMomentInterval_error (r : Fin 4) (value : ℕ) {x : ℝ}
    (h : (storedMomentInterval r value).MemReal x) :
    |x - (storedMomentCenter r value : ℝ)| ≤ (storedMomentRadius r : ℝ) := by
  change ((storedMomentCenter r value - storedMomentRadius r : ℚ) : ℝ) ≤ x ∧
    x ≤ ((storedMomentCenter r value + storedMomentRadius r : ℚ) : ℝ) at h
  push_cast at h
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Common denominator of the two logarithm coefficients and the polynomial term. -/
def momentDenominator (r : Fin 4) : ℕ :=
  ![1600, 2 * 1600 ^ 2, 9 * 1600 ^ 3, 12 * 1600 ^ 4] r

/-- Integer numerators in the two-log formula on the uniform mesh. -/
def momentNumerators (r : Fin 4) (i : ℤ) : ℤ × ℤ × ℤ :=
  ![(1 + 2 * i, -1 + 2 * i, -2),
    (1 - 4 * i ^ 2, 1 - 4 * i ^ 2, 4 * i),
    (3 * (1 + 8 * i ^ 3), 3 * (-1 + 8 * i ^ 3), -24 * i ^ 2 - 2),
    (3 * (1 - 16 * i ^ 4), 3 * (1 - 16 * i ^ 4), 48 * i ^ 3 + 4 * i)] r

/-- Clearing the common denominator preserves the exact analytic moment coefficients. -/
private theorem momentNumerators_sound (r : Fin 4) (i : ℕ) :
    (momentLogCoefficient r (1 / 1600) (i / 800) : ℝ) =
        (momentNumerators r i).1 / (momentDenominator r : ℝ) ∧
      (momentLogCoefficient r (-(1 / 1600)) (i / 800) : ℝ) =
        (momentNumerators r i).2.1 / (momentDenominator r : ℝ) ∧
      (momentPolynomialPart r (1 / 1600) (i / 800) : ℝ) =
        (momentNumerators r i).2.2 / (momentDenominator r : ℝ) := by
  fin_cases r <;>
    norm_num [momentLogCoefficient, momentPolynomialPart, momentNumerators,
      momentDenominator] <;> constructor
  all_goals cas

/-- The stored logarithm center has error at most four units on its integer grid. -/
private theorem storedLogInterval_scaled_error (value : ℕ) {x : ℝ}
    (h : (storedLogInterval value).MemReal x) :
    |(2 : ℝ) ^ 96 * x - ((value : ℤ) + 4 - 8 * 2 ^ 96 : ℤ)| ≤ 4 := by
  change ((value : ℚ) / 2 ^ 96 - 8 : ℚ) ≤ x ∧
    (((value : ℚ) + 8) / 2 ^ 96 - 8 : ℚ) ≥ x at h
  norm_num at h ⊢
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Center numerator and outward error after clearing both fixed-point denominators. -/
def momentIntegerBounds (r : Fin 4) (i left right : ℕ) : ℤ × ℤ :=
  let (a, b, c) := momentNumerators r i
  (a * ((right : ℤ) + 4 - 8 * 2 ^ 96) -
    b * ((left : ℤ) + 4 - 8 * 2 ^ 96) + c * 2 ^ 96,
    4 * (|a| + |b|))

/-- Integer arithmetic propagates both endpoint logarithm errors through the exact integral. -/
private theorem momentIntegerBounds_sound (r : Fin 4) (i : Fin 16000)
    (left right : ℕ)
    (hl : (storedLogInterval left).MemReal
      (Real.log (midpointLogArgument (momentLeftLogIndex i))))
    (hr : (storedLogInterval right).MemReal (Real.log (midpointLogArgument i))) :
    |(momentDenominator r : ℝ) * 2 ^ 96 * logMoment r.val i.val -
      (momentIntegerBounds r i.val left right).1| ≤
        ((momentIntegerBounds r i.val left right).2 : ℝ) := by
  have hleft := storedLogInterval_scaled_error left hl
  have hright := storedLogInterval_scaled_error right hr
  have hcoeff := momentNumerators_sound r i.val
  have hden : (momentDenominator r : ℝ) ≠ 0 := by
    fin_cases r <;> norm_num [momentDenominator]
  have hlogs :
      Real.log (((-(1 / 1600) : ℚ) + i.val / 800 : ℚ) : ℝ) =
        Real.log (midpointLogArgument (momentLeftLogIndex i)) := by
    by_cases hi : i.val = 0
    · simp [midpointLogArgument, momentLeftLogIndex, hi, Real.log_neg_eq_log]
    · have hi1 : 1 ≤ i.val := by omega
      congr 1
      unfold midpointLogArgument momentLeftLogIndex
      push_cast
      rw [Nat.cast_sub hi1]
      push_cast
      cas
  have he :
      logMoment r.val i.val =
        ((momentNumerators r i.val).1 : ℝ) / momentDenominator r *
          Real.log (midpointLogArgument i) -
        ((momentNumerators r i.val).2.1 : ℝ) / momentDenominator r *
          Real.log (midpointLogArgument (momentLeftLogIndex i)) +
        ((momentNumerators r i.val).2.2 : ℝ) / momentDenominator r := by
    have h := centeredLogMoment_eq_two_logs (1 / 1600) (i.val / 800) r
    rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2] at h
    have harg : (1 / 1600 : ℝ) + i.val / 800 = midpointLogArgument i := by
      unfold midpointLogArgument
      push_cast
      cas
    push_cast at h hlogs
    simpa only [logMoment, Int.cast_natCast, harg, hlogs] using h
  rw [he]
  let a : ℝ := (momentNumerators r i.val).1
  let b : ℝ := (momentNumerators r i.val).2.1
  have hexpand :
      (momentDenominator r : ℝ) * 2 ^ 96 *
          (a / momentDenominator r * Real.log (midpointLogArgument i) -
            b / momentDenominator r *
              Real.log (midpointLogArgument (momentLeftLogIndex i)) +
            ((momentNumerators r i.val).2.2 : ℝ) / momentDenominator r) -
          (momentIntegerBounds r i.val left right).1 =
        a * (2 ^ 96 * Real.log (midpointLogArgument i) -
          ((right : ℤ) + 4 - 8 * 2 ^ 96 : ℤ)) -
        b * (2 ^ 96 * Real.log (midpointLogArgument (momentLeftLogIndex i)) -
          ((left : ℤ) + 4 - 8 * 2 ^ 96 : ℤ)) := by
    dsimp [a, b, momentIntegerBounds]
    push_cast
    cas using hden
  rw [hexpand]
  apply (abs_sub _ _).trans
  simp only [abs_mul]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left hright (abs_nonneg a))
    (mul_le_mul_of_nonneg_left hleft (abs_nonneg b))
  convert h using 1
  dsimp [momentIntegerBounds, a, b]
  push_cast
  ring

/-- Check all moment rounding in integers, avoiding repeated fraction normalization. -/
def logMomentCheck (logs : CoefficientTree 14) (r : Fin 4) (i value : ℕ) : Bool :=
  if i < 16000 then
    let (center, error) := momentIntegerBounds r i (logs.lookup (i - 1)) (logs.lookup i)
    decide ((momentDenominator r : ℤ) * ((value : ℤ) - 2 ^ 96) ≤ center - error ∧
      center + error ≤ (momentDenominator r : ℤ) *
        ((value : ℤ) - 2 ^ 96 + 2 * 2 ^ (8 + 5 * r.val)))
  else true

/-- Passing the rational test certifies the centered logarithmic integral. -/
private theorem logMomentCheck_sound (logs : CoefficientTree 14)
    (htable : ∀ i : Fin 16000,
      (storedMidpointLogTable logs i).MemReal (Real.log (midpointLogArgument i)))
    (r : Fin 4) (i : Fin 16000) (value : ℕ)
    (h : logMomentCheck logs r i.val value = true) :
    (storedMomentInterval r value).MemReal (logMoment r.val i.val) := by
  have hs := momentIntegerBounds_sound r i _ _
    (htable (momentLeftLogIndex i)) (htable i)
  simp only [momentLeftLogIndex] at hs
  simp only [logMomentCheck, i.isLt, ↓reduceIte, decide_eq_true_eq] at h
  have hlo := (Int.cast_le (R := ℝ)).mpr h.1
  have hhi := (Int.cast_le (R := ℝ)).mpr h.2
  push_cast at hlo hhi
  have hd : 0 < (momentDenominator r : ℝ) := by
    fin_cases r <;> norm_num [momentDenominator]
  have hs' := abs_le.mp hs
  change ((storedMomentCenter r value - storedMomentRadius r : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((storedMomentCenter r value + storedMomentRadius r : ℚ) : ℝ)
  unfold storedMomentCenter storedMomentRadius
  push_cast
  constructor
  · have hb := hlo.trans (by linarith [hs'.1] :
      ((momentIntegerBounds r i.val (logs.lookup (i.val - 1)) (logs.lookup i.val)).1 : ℝ) -
          (momentIntegerBounds r i.val (logs.lookup (i.val - 1)) (logs.lookup i.val)).2 ≤
        momentDenominator r * 2 ^ 96 * logMoment r.val i.val)
    rw [mul_assoc] at hb
    have := (mul_le_mul_iff_right₀ hd).mp hb
    norm_num at this ⊢
    linarith
  · have hb := (show (momentDenominator r : ℝ) * 2 ^ 96 * logMoment r.val i.val ≤
        (momentIntegerBounds r i.val (logs.lookup (i.val - 1)) (logs.lookup i.val)).1 +
          (momentIntegerBounds r i.val (logs.lookup (i.val - 1)) (logs.lookup i.val)).2
        by linarith [hs'.2]).trans hhi
    rw [mul_assoc] at hb
    have := (mul_le_mul_iff_right₀ hd).mp hb
    norm_num at this ⊢
    linarith

/-- One balanced check certifies every moment in a block. -/
private theorem logMomentBlock_sound (logs : CoefficientTree 14)
    (htable : ∀ i : Fin 16000,
      (storedMidpointLogTable logs i).MemReal (Real.log (midpointLogArgument i)))
    (r : Fin 4) {depth : ℕ} (data : CoefficientTree depth) (offset : ℕ)
    (h : data.check (logMomentCheck logs r) offset = true)
    (i : Fin (2 ^ depth)) (hi : offset + i.val < 16000) :
    (storedMomentInterval r (data.lookup i.val)).MemReal
      (logMoment r.val (offset + i.val)) :=
  logMomentCheck_sound logs htable r ⟨offset + i.val, hi⟩ _
    (data.check_sound (logMomentCheck logs r) offset h i.isLt)

/-- Read a full moment table padded to a power of two. -/
def storedLogMomentTable (r : Fin 4) (data : CoefficientTree 14)
    (i : Fin 16000) : RationalInterval :=
  storedMomentInterval r (data.lookup i.val)

/-- A successful full-table replay removes every numerical hypothesis on this moment kernel. -/
theorem storedLogMomentTable_sound (logs : CoefficientTree 14)
    (htable : ∀ i : Fin 16000,
      (storedMidpointLogTable logs i).MemReal (Real.log (midpointLogArgument i)))
    (r : Fin 4) (data : CoefficientTree 14)
    (h : data.check (logMomentCheck logs r) 0 = true) (i : Fin 16000) :
    (storedLogMomentTable r data i).MemReal (logMoment r.val i.val) := by
  simpa only [storedLogMomentTable, Nat.zero_add, Int.natCast_zero, zero_add] using
    logMomentBlock_sound logs htable r data 0 h ⟨i.val, by omega⟩ (by simp)

end DeGregorio.Certificates.Residual
