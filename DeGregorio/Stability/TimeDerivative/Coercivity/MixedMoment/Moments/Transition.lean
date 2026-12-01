/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Majorant.Checks
public import CAS.Continuum.Interval.Elementary.Log

/-! # Tight denominator bounds through the cutoff transition

A rational bound on the inverse logistic function certifies a cutoff value
without evaluating an exponential. Monotonicity then bounds the cutoff on a
whole paper panel. Separate Bernstein bounds for the two profile factors
retain the cutoff dependence needed for the moment integrals.
-/

@[expose] public section

namespace DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments

open Profiles Majorant Set CAS.Continuum RationalInterval
  _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes

/-- A logarithm bracket for a rational cutoff value in units of one millionth. -/
def cutoffLogRange (n : ℤ) : RationalInterval :=
  if h : 0 < n ∧ n < 1000000 then
    logPointInterval ((n : ℚ) / (1000000 - n))
      (div_pos (by exact_mod_cast h.1) (by exact_mod_cast sub_pos.mpr h.2))
  else const 0

/-- The inverse-logistic range encloses the exact logarithm. -/
private theorem cutoffLogRange_sound {n : ℤ} (hn : 0 < n ∧ n < 1000000) :
    (cutoffLogRange n).MemReal (Real.log ((n : ℝ) / (1000000 - n))) := by
  unfold cutoffLogRange
  rw [dite_eq_left hn]
  convert logPointInterval_sound ((n : ℚ) / (1000000 - n))
    (div_pos (by exact_mod_cast hn.1) (by exact_mod_cast sub_pos.mpr hn.2)) using 1
  norm_cast

/-- An upper logarithm bound proves a lower bound on the cutoff. -/
private theorem le_originCutoff_of_log_le {x n : ℝ} (hx : x ∈ Ioo 4 6)
    (hn : 0 < n) (hn' : n < 1000000)
    (hlog : Real.log (n / (1000000 - n)) ≤ 1 / (x - 4) + 1 / (x - 6)) :
    n / 1000000 ≤ originCutoff x := by
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hn (sub_pos.mpr hn'))] at h
  have hmul := (div_le_iff₀ (sub_pos.mpr hn')).mp h
  rw [originCutoff_eq_logistic hx]
  apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
  nlinarith only [hmul]

/-- A lower logarithm bound proves an upper bound on the cutoff. -/
private theorem originCutoff_le_of_le_log {x n : ℝ} (hx : x ∈ Ioo 4 6)
    (hn : 0 < n) (hn' : n < 1000000)
    (hlog : 1 / (x - 4) + 1 / (x - 6) ≤ Real.log (n / (1000000 - n))) :
    originCutoff x ≤ n / 1000000 := by
  have h := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hn (sub_pos.mpr hn'))] at h
  have hmul := (le_div_iff₀ (sub_pos.mpr hn')).mp h
  rw [originCutoff_eq_logistic hx]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  nlinarith only [hmul]

/-- Separate upper bounds for both factors and a bracket for the cutoff. -/
structure TransitionRow where
  /-- Upper bound for the origin factor, in units of one millionth. -/
  originUpper : ℤ
  /-- Upper bound for the reflected factor, in units of one millionth. -/
  endpointUpper : ℤ
  /-- Lower bound for the cutoff, in units of one millionth. -/
  cutoffLower : ℤ
  /-- Upper bound for the cutoff, in units of one millionth. -/
  cutoffUpper : ℤ

/-- The tighter origin row retains the already certified common lower bound. -/
def TransitionRow.originRow (r : TransitionRow) (i : ℕ) : Row :=
  { row (3200 + i) with denominatorUpper := r.originUpper }

/-- The tighter reflected row retains the already certified common lower bound. -/
def TransitionRow.endpointRow (r : TransitionRow) (i : ℕ) : Row :=
  { row (3200 + i) with denominatorUpper := r.endpointUpper }

/-- Numerator of the upper denominator bound, with common denominator `10^12`. -/
def TransitionRow.denominatorUpper (r : TransitionRow) : ℤ :=
  max (r.cutoffLower * r.originUpper + (1000000 - r.cutoffLower) * r.endpointUpper)
    (r.cutoffUpper * r.originUpper + (1000000 - r.cutoffUpper) * r.endpointUpper)

/-- Finite logarithm comparisons bounding the cutoff at both panel endpoints. -/
def CutoffCheck (i : ℕ) (r : TransitionRow) : Prop :=
  (r.cutoffLower = 0 ∨
    (i < 1599 ∧ 0 < r.cutoffLower ∧ r.cutoffLower < 1000000 ∧
      (cutoffLogRange r.cutoffLower).hi ≤
        1 / (((3201 + i : ℕ) : ℚ) / 800 - 4) +
          1 / (((3201 + i : ℕ) : ℚ) / 800 - 6))) ∧
  (r.cutoffUpper = 1000000 ∨
    (0 < i ∧ 0 < r.cutoffUpper ∧ r.cutoffUpper < 1000000 ∧
      1 / (((3200 + i : ℕ) : ℚ) / 800 - 4) +
        1 / (((3200 + i : ℕ) : ℚ) / 800 - 6) ≤
          (cutoffLogRange r.cutoffUpper).lo))

instance (i : ℕ) (r : TransitionRow) : Decidable (CutoffCheck i r) := by
  unfold CutoffCheck
  infer_instance

/-- The finite profile and cutoff certificate for a whole transition panel. -/
def TransitionCheck (i : ℕ) (r : TransitionRow) : Prop :=
  FactorCheck 5 0 (3200 + i) (r.originRow i) ∧
    FactorCheck 3 8000 (3200 + i) (r.endpointRow i) ∧ CutoffCheck i r

instance (i : ℕ) (r : TransitionRow) : Decidable (TransitionCheck i r) := by
  unfold TransitionCheck
  infer_instance

/-- The endpoint logarithm checks bound the cutoff everywhere in the panel. -/
theorem CutoffCheck.bounds (i : Fin 1600) (r : TransitionRow) (h : CutoffCheck i.val r)
    {x : ℝ} (hx : x ∈ Icc (((3200 + i.val : ℕ) : ℝ) / 800)
      (((3201 + i.val : ℕ) : ℝ) / 800)) :
    (r.cutoffLower : ℝ) / 1000000 ≤ originCutoff x ∧
      originCutoff x ≤ (r.cutoffUpper : ℝ) / 1000000 := by
  constructor
  · rcases h.1 with hz | ⟨hi, hn, hn', hc⟩
    · simpa only [hz, Int.cast_zero, zero_div] using originCutoff_nonneg x
    · have hb : (((3201 + i.val : ℕ) : ℝ) / 800) ∈ Ioo (4 : ℝ) 6 := by
        have hi' : (i.val : ℝ) < 1599 := by exact_mod_cast hi
        push_cast
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]
      have hc' :
          ((cutoffLogRange r.cutoffLower).hi : ℝ) ≤
            1 / (((3201 + i.val : ℕ) : ℝ) / 800 - 4) +
              1 / (((3201 + i.val : ℕ) : ℝ) / 800 - 6) := by
        have ht := (Rat.cast_le (K := ℝ)).mpr hc
        push_cast at ht
        simpa only [Nat.cast_add, Nat.cast_ofNat] using ht
      exact (le_originCutoff_of_log_le hb (by exact_mod_cast hn)
        (by exact_mod_cast hn') ((cutoffLogRange_sound ⟨hn, hn'⟩).2.trans hc')).trans
          (antitone_originCutoff hx.2)
  · rcases h.2 with hz | ⟨hi, hn, hn', hc⟩
    · simpa only [hz, Int.cast_ofNat, div_self (by norm_num : (1000000 : ℝ) ≠ 0)]
        using originCutoff_le_one x
    · have ha : (((3200 + i.val : ℕ) : ℝ) / 800) ∈ Ioo (4 : ℝ) 6 := by
        have hi' : (0 : ℝ) < i.val := by exact_mod_cast hi
        have hi'' : (i.val : ℝ) < 1600 := by exact_mod_cast i.isLt
        push_cast
        constructor <;> linarith only [hi', hi'']
      have hc' :
          1 / (((3200 + i.val : ℕ) : ℝ) / 800 - 4) +
            1 / (((3200 + i.val : ℕ) : ℝ) / 800 - 6) ≤
              ((cutoffLogRange r.cutoffUpper).lo : ℝ) := by
        have ht := (Rat.cast_le (K := ℝ)).mpr hc
        push_cast at ht
        simpa only [Nat.cast_add, Nat.cast_ofNat] using ht
      exact (antitone_originCutoff hx.1).trans (originCutoff_le_of_le_log ha
        (by exact_mod_cast hn) (by exact_mod_cast hn')
          (hc'.trans (cutoffLogRange_sound ⟨hn, hn'⟩).1))

/-- A transition certificate gives the tight bound on the normalized denominator. -/
theorem TransitionCheck.denominator_le (i : Fin 1600) (r : TransitionRow)
    (h : TransitionCheck i.val r) {x : ℝ} (hx : x ∈ Ioo 0 10)
    (hpanel : x ∈ Icc (((3200 + i.val : ℕ) : ℝ) / 800)
      (((3201 + i.val : ℕ) : ℝ) / 800)) :
    normalizedDenominator x ≤ (r.denominatorUpper : ℝ) / 1000000000000 := by
  let j : Fin 8000 := ⟨3200 + i.val, by omega⟩
  have hp : x ∈ Icc (referenceMesh.panelLeft j) (referenceMesh.panelRight j) := by
    change x ∈ Icc (((3200 + i.val : ℕ) : ℝ) / 800)
      (((3200 + i.val + 1 : ℕ) : ℝ) / 800)
    rwa [show 3200 + i.val + 1 = 3201 + i.val by omega]
  have h₀ := (h.1.bounds 5 0 (by norm_num) j (r.originRow i.val) hx hp).2
  have hL := (h.2.1.bounds 3 8000 (by norm_num) j (r.endpointRow i.val) hx hp).2
  norm_num only [Int.cast_ofNat, Int.cast_zero, zero_div, sub_zero,
    TransitionRow.originRow, TransitionRow.endpointRow] at h₀ hL
  have hχ := originCutoff_nonneg x
  have hχ' : 0 ≤ 1 - originCutoff x := sub_nonneg.mpr (originCutoff_le_one x)
  have he : normalizedDenominator x =
      originCutoff x * (-(f₀ x - (1 / 5) * x * deriv f₀ x) / (x * (10 - x))) +
      (1 - originCutoff x) *
        (-(f₀ x - (1 / 3) * (x - 10) * deriv f₀ x) / (x * (10 - x))) := by
    unfold normalizedDenominator profileCombination originProfileFactor rightProfileFactor
      rightCutoff
    ring
  have hu : normalizedDenominator x ≤
      originCutoff x * ((r.originUpper : ℝ) / 1000000) +
        (1 - originCutoff x) * ((r.endpointUpper : ℝ) / 1000000) := by
    rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left h₀ hχ)
      (mul_le_mul_of_nonneg_left hL hχ')
  have hc := h.2.2.bounds i r hpanel
  unfold TransitionRow.denominatorUpper
  push_cast
  by_cases horder : (r.endpointUpper : ℝ) ≤ r.originUpper
  · have hmul := mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr horder)
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num))
    nlinarith only [hu, hmul]
  · have hmul := mul_nonneg (sub_nonneg.mpr hc.1)
      (sub_nonneg.mpr (le_of_not_ge horder))
    apply le_trans _ (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num))
    nlinarith only [hu, hmul]

end DeGregorio.Stability.TimeDerivative.Coercivity.MixedMoment.Moments
