/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff.Table
public import DeGregorio.Stability.Nonlocal.Canonical.ReserveCells.Transition.Cutoff
public import CAS.Continuum.IntervalRefinement

/-!
# Cutoff derivative enclosures on the paper mesh

The checked cutoff values also determine its derivative. Writing the logistic
factor as `1/4 - (χ - 1/2)^2` keeps the cancellation near the transition midpoint.
Near either join we intersect with the rational majorant, whose denominator has
no singularity. All bounds hold throughout closed panels, including the joins.
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff

open Set Profiles Profiles.NonlinearWeightBounds
open CAS.Continuum RationalInterval ReserveCells

local notation "C" => RationalInterval.const

/-- The closed spatial interval belonging to a paper mesh index. -/
def coordinate (i : ℕ) : RationalInterval :=
  ⟨⟨i / 800, (i + 1) / 800⟩, by linarith⟩

private theorem coordinate_sound {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800)) :
    (coordinate i).MemReal x := by
  simpa only [coordinate, MemReal, mem_Icc, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_add, Rat.cast_one, Rat.cast_ofNat] using hx

/-- A global derivative enclosure used if a local denominator check fails. -/
def globalDerivativeRange : RationalInterval :=
  ⟨⟨-4 / 5, 0⟩, by norm_num⟩

private theorem globalDerivativeRange_sound (x : ℝ) :
    globalDerivativeRange.MemReal (deriv originCutoff x) := by
  have h := abs_le.mp (ReserveCells.Transition.abs_deriv_cutoff_le x)
  simpa only [globalDerivativeRange, MemReal, Rat.cast_div, Rat.cast_neg,
    Rat.cast_ofNat, Rat.cast_zero, neg_div] using
    And.intro h.1 (deriv_originCutoff_nonpos x)

/-- The rational derivative majorant keeps the enclosure small at the joins. -/
def majorantDerivativeRange (i : ℕ) : RationalInterval :=
  let s : Inputs := ⟨coordinate i, C 0, C 0, C 0, C 0, C 0, C 0⟩
  if 3200 ≤ i ∧ i < 4800 then
    if 0 < (Transition.cutoffDenominator s).lo then
      Transition.cutoffDerivative s
    else globalDerivativeRange
  else globalDerivativeRange

private theorem majorantDerivativeRange_sound {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800)) :
    (majorantDerivativeRange i).MemReal (deriv originCutoff x) := by
  unfold majorantDerivativeRange
  split
  next hi =>
    dsimp only
    split
    next hden =>
      have hl : (3200 : ℝ) ≤ i := by exact_mod_cast hi.1
      have hu : (i : ℝ) + 1 ≤ 4800 := by
        exact_mod_cast (show i + 1 ≤ 4800 by omega)
      exact Transition.cutoffDerivative_sound (coordinate_sound hx)
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ hden
    next _ => exact globalDerivativeRange_sound x
  next _ => exact globalDerivativeRange_sound x

/-- Squared distance from one of the two transition joins. -/
def squaredDistanceRange (i : ℕ) (a : ℚ) : RationalInterval :=
  ((coordinate i).sub (C a)).powNat 2

private theorem squaredDistanceRange_sound {i : ℕ} {x : ℝ} (a : ℚ)
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800)) :
    (squaredDistanceRange i a).MemReal ((x - a) ^ 2) :=
  powNat_sound (sub_sound (coordinate_sound hx) (memReal_const a)) 2

/-- The logistic derivative evaluated with the checked cutoff value. -/
def logisticDerivativeRange (i : ℕ) : RationalInterval :=
  let factor := (C (1 / 4)).sub (((panelRange i).sub (C (1 / 2))).powNat 2)
  factor.neg.mul
    ((divPositiveOrZero (C 1) (squaredDistanceRange i 4)).add
      (divPositiveOrZero (C 1) (squaredDistanceRange i 6)))

private theorem logisticDerivativeRange_sound {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800))
    (hr : x ∈ Ioo (4 : ℝ) 6)
    (h4 : 0 < (squaredDistanceRange i 4).lo)
    (h6 : 0 < (squaredDistanceRange i 6).lo) :
    (logisticDerivativeRange i).MemReal (deriv originCutoff x) := by
  have hf := sub_sound (memReal_const (1 / 4))
    (powNat_sound (sub_sound (panelRange_sound hx) (memReal_const (1 / 2))) 2)
  have hfactor : ((1 / 4 : ℚ) : ℝ) -
      (originCutoff x - ((1 / 2 : ℚ) : ℝ)) ^ 2 =
      originCutoff x * (1 - originCutoff x) := by norm_num; ring
  rw [hfactor] at hf
  have hleft := divPositiveOrZero_sound h4 (memReal_const 1) (squaredDistanceRange_sound 4 hx)
  have hright := divPositiveOrZero_sound h6 (memReal_const 1) (squaredDistanceRange_sound 6 hx)
  rw [deriv_originCutoff_eq_mul hr]
  simpa only [logisticDerivativeRange, Rat.cast_one, Rat.cast_ofNat] using
    mul_sound (neg_sound hf) (add_sound hleft hright)

/-- The derivative enclosure used by signed Gram integration. -/
def derivativePanelRange (i : ℕ) : RationalInterval :=
  if i < 3200 ∨ 4800 ≤ i then C 0
  else
    let coarse := majorantDerivativeRange i
    let fine := logisticDerivativeRange i
    if 3200 < i ∧ i + 1 < 4800 ∧
        0 < (squaredDistanceRange i 4).lo ∧ 0 < (squaredDistanceRange i 6).lo then
      if h : max coarse.lo fine.lo ≤ min coarse.hi fine.hi then
        coarse.intersect fine h
      else coarse
    else coarse

/-- Every point of a closed paper panel satisfies the derivative enclosure. -/
theorem derivativePanelRange_sound {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc ((i : ℝ) / 800) (((i : ℝ) + 1) / 800)) :
    (derivativePanelRange i).MemReal (deriv originCutoff x) := by
  unfold derivativePanelRange
  split
  next hi =>
    rcases hi with hl | hr
    · have hi : (i : ℝ) + 1 ≤ 3200 := by
        exact_mod_cast (show i + 1 ≤ 3200 by omega)
      rw [deriv_originCutoff_eq_zero_of_le (by linarith [hx.2])]
      simpa only [Rat.cast_zero] using memReal_const 0
    · have hi : (4800 : ℝ) ≤ i := by exact_mod_cast hr
      rw [deriv_originCutoff_eq_zero_of_ge (by linarith [hx.1])]
      simpa only [Rat.cast_zero] using memReal_const 0
  next _ =>
    dsimp only
    have hcoarse := majorantDerivativeRange_sound hx
    split
    next hi =>
      have hl : (3200 : ℝ) < i := by exact_mod_cast hi.1
      have hu : (i : ℝ) + 1 < 4800 := by exact_mod_cast hi.2.1
      have hfine := logisticDerivativeRange_sound hx
        ⟨by linarith [hx.1], by linarith [hx.2]⟩ hi.2.2.1 hi.2.2.2
      split
      next h => exact intersect_sound h hcoarse hfine
      next _ => exact hcoarse
    next _ => exact hcoarse

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.Cutoff
