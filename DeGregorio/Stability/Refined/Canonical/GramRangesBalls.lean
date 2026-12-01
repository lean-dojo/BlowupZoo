/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.GramData
public import DeGregorio.Stability.Refined.Canonical.GramCellsBalls
public import DeGregorio.Stability.Refined.Canonical.ReserveRangesBalls
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValuesBalls
public import CAS.Numerics.GridBallLog

/-!
# Balls for the signed refined Gram cells

`gramCellBallsCheck P k` evaluates `gramCellBox k` on balls at precision `P`: the grouped
jet and cutoff hulls of `GramCellsBalls`, the reserve mirrors of `ReserveRangesBalls`, the
profile factor and weight (`gramFactorBalls`, `gramWeightBalls`), the six numerators and the
logarithm of `(10 + x) / (10 - x)` at its exact endpoints (`gramLogBalls`). It tests that the
denominators are certainly positive and that the seven rounded intervals lie certainly inside the
recorded box, read from its slot blocks (`gramRecordedBalls`). A cell passing the test passes
`GramRecordedCellCheck` (`gramRecordedCellCheck_of_ballCheck`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum
open Profiles.NonlinearWeightBounds (cond_encloses)

/-- The balls of `gramFactorRange X F FX C` at precision `P`. -/
def gramFactorBalls (P : ℕ) (X F FX C : IntervalBalls) : IntervalBalls :=
  (F.sub (constMul (1 / 5) ((C.mul P X).mul P FX))).add
    (constMul (1 / 3) ((((const P 1).sub C).mul P ((const P 10).sub X)).mul P FX))

/-- The balls of `gramWeightRange X ID E` at precision `P`. -/
def gramWeightBalls (P : ℕ) (X ID E : IntervalBalls) : IntervalBalls :=
  let N := ((const P 100).sub (constMul (1 / 2) (X.powNat P 2))).add
    (constMul (3 / 1000) (X.powNat P 4))
  ((((constMul (147 / 20) N).mul P X).mul P ((const P 10).sub X)).mul P ID).sub E

/-- The balls of the numerator `(0, true)` of `gramNumeratorRange`. -/
def gramNumerator01Balls (P : ℕ) (X A C : IntervalBalls) : IntervalBalls :=
  (((A.sub (const P (7 / 100))).mul P X).mul P ((const P 10).sub X)).add
    ((constMul (49 / 4400) (Nonlocal.Canonical.Convolution.piBalls P)).mul P C)

/-- The balls of the numerator `(1, false)` of `gramNumeratorRange`. -/
def gramNumerator10Balls (P : ℕ) (X C IPI : IntervalBalls) : IntervalBalls :=
  C.sub (((constMul 2 X).mul P ((const P 10).sub X)).mul P IPI)

/-- The balls of the numerator `(1, true)` of `gramNumeratorRange`. -/
def gramNumerator11Balls (P : ℕ) (X B : IntervalBalls) (left : Bool) : IntervalBalls :=
  cond left ((B.mul P X).mul P ((const P 10).sub X)) (const P 0)

/-- The balls of the numerator `(2, false)` of `gramNumeratorRange`. -/
def gramNumerator20Balls (P : ℕ) (X C IP IPI : IntervalBalls) : IntervalBalls :=
  C.add (((constMul 2 (X.powNat P 3)).mul P IPI).mul P IP)

/-- The balls of the numerator `(2, true)` of `gramNumeratorRange`. -/
def gramNumerator21Balls (P : ℕ) (X B : IntervalBalls) (left : Bool) : IntervalBalls :=
  cond left (const P 0) (B.neg.mul P (((const P 10).sub X).powNat P 2))

/-- The balls of the logarithm range of `(10 + x) / (10 - x)` on the grouped cell `k`, at the
exact endpoints `(8000 + s) / (8000 - s)` of the argument. -/
def gramLogBalls (P k : ℕ) : IntervalBalls :=
  logRangeFrac P RationalInterval.logSeriesTerms (8000 + gramCellStart k) (8000 - gramCellStart k)
    (8000 + gramCellStart (k + 1)) (8000 - gramCellStart (k + 1))

/-- The balls of the recorded interval `j` of cell `k`, from the stored endpoint slots: the
endpoints in units of `2⁻⁴⁰` are exact on the grid of the balls for `40 ≤ P`. -/
def gramRecordedBalls (P k j : ℕ) : IntervalBalls :=
  let a := Nonlocal.Canonical.Convolution.pairFracBall P
    (blockSlot 48 128 (gramCellEndpointBlocks j false) k, slotBias 48) 1099511627776
  let b := Nonlocal.Canonical.Convolution.pairFracBall P
    (blockSlot 48 128 (gramCellEndpointBlocks j true) k, slotBias 48) 1099511627776
  ⟨GridBall.min a b, GridBall.max a b⟩

/-- The interval of `S` lies certainly inside the interval of `T`. -/
def insideCertain (S T : IntervalBalls) : Bool :=
  GridBall.leCertain T.lo S.lo && GridBall.leCertain S.hi T.hi

/-- The denominator tests of `gramCellBox k` and the containment of its seven intervals in the
recorded box, decided on balls of precision `P`. -/
def gramCellBallsCheck (P k : ℕ) : Bool :=
  let X := gramCellCoordinateBalls P k
  let F := gramCellHullBalls (valueBalls P) k
  let FX := gramCellHullBalls (firstBalls P) k
  let FXX := gramCellHullBalls (secondBalls P) k
  let FXXX := gramCellHullBalls (thirdBalls P) k
  let C := gramCellHullBalls (cutoffPanelBalls P) k
  let D₁ := (const P 10).add X
  let R := (const P 10).sub X
  let D₂ := (const P 250).add (X.powNat P 2)
  let IU := invPositive P F.neg
  let A := dyadicHull P 40 (coefficientBalls P X FXX IU)
  let B := dyadicHull P 40 (coefficientDerivBalls P X F FX FXX FXXX IU)
  let IP := invPositive P D₁
  let left := decide (gramCellStart k < 5200)
  let E := dyadicHull P 40 (bulkBalls P X A B IP (invPositive P D₂) left)
  let H := dyadicHull P 40 (gramFactorBalls P X F FX C)
  let Q := D₁.mul P H.neg
  let W := dyadicHull P 40 (gramWeightBalls P X (invPositive P Q) E)
  let IPI := invPositive P (Nonlocal.Canonical.Convolution.piBalls P)
  let SC := ((constMul (1 / 10) ((gramLogBalls P k).mul P IPI)).mul P (X.powNat P 2)).mul P R
  GridBall.posCertain F.neg.lo && GridBall.posCertain D₁.lo && GridBall.posCertain R.lo &&
    GridBall.posCertain D₂.lo && GridBall.posCertain Q.lo && GridBall.posCertain W.lo &&
    insideCertain (dyadicHull P 32 SC) (gramRecordedBalls P k 0) &&
    insideCertain (dyadicHull P 32 (gramNumerator01Balls P X A SC)) (gramRecordedBalls P k 1) &&
    insideCertain (dyadicHull P 32 (gramNumerator10Balls P X SC IPI)) (gramRecordedBalls P k 2) &&
    insideCertain (dyadicHull P 32 (gramNumerator11Balls P X B left)) (gramRecordedBalls P k 3) &&
    insideCertain (dyadicHull P 32 (gramNumerator20Balls P X SC IP IPI))
      (gramRecordedBalls P k 4) &&
    insideCertain (dyadicHull P 32 (gramNumerator21Balls P X B left)) (gramRecordedBalls P k 5) &&
    insideCertain (dyadicHull P 40 (invPositive P W)) (gramRecordedBalls P k 6)

/-! ### Enclosures -/

variable {P : ℕ}

private theorem gramFactorBalls_encloses {SX SF SFX SC : IntervalBalls}
    {X F FX C : RationalInterval}
    (hX : SX.Encloses P X) (hF : SF.Encloses P F) (hFX : SFX.Encloses P FX)
    (hC : SC.Encloses P C) :
    (gramFactorBalls P SX SF SFX SC).Encloses P (gramFactorRange X F FX C) :=
  add_encloses
    (sub_encloses hF (mulConst_encloses (mul_encloses (mul_encloses hC hX) hFX) (1 / 5)))
    (mulConst_encloses (mul_encloses (mul_encloses (sub_encloses (const_encloses 1) hC)
      (sub_encloses (const_encloses 10) hX)) hFX) (1 / 3))

private theorem gramWeightBalls_encloses {SX SID SE : IntervalBalls} {X ID E : RationalInterval}
    (hX : SX.Encloses P X) (hID : SID.Encloses P ID) (hE : SE.Encloses P E) :
    (gramWeightBalls P SX SID SE).Encloses P (gramWeightRange X ID E) := by
  have hN := add_encloses (sub_encloses (const_encloses 100)
    (mulConst_encloses (powNat_encloses hX 2) (1 / 2)))
    (constMul_encloses (powNat_encloses hX 4) (3 / 1000))
  exact sub_encloses (mul_encloses (mul_encloses (mul_encloses (constMul_encloses hN (147 / 20))
    hX) (sub_encloses (const_encloses 10) hX)) hID) hE

/-- The argument `(10 + x) / (10 - x)` of the logarithm has the exact lower endpoint
`(8000 + s) / (8000 - s)` at the start `s` of the cell. -/
private theorem gramLogArgument_lo {k : ℕ} (hk : k < 1026)
    (hR : 0 < ((RationalInterval.const 10).sub (gramCellCoordinate k)).lo) :
    (((RationalInterval.const 10).add (gramCellCoordinate k)).mul
      (((RationalInterval.const 10).sub (gramCellCoordinate k)).invPositive hR)).lo =
      ((8000 + gramCellStart k : ℕ) : ℚ) / ((8000 - gramCellStart k : ℕ) : ℚ) := by
  have hg := gramCell_geometry ⟨k, hk⟩
  simp only at hg
  have hle : gramCellStart k ≤ gramCellStart (k + 1) := hg.2.1.le
  have h₀ : (gramCellStart k : ℚ) ≤ gramCellStart (k + 1) := by exact_mod_cast hle
  have h₁ : (gramCellStart (k + 1) : ℚ) ≤ 7998 := by exact_mod_cast hg.2.2.1
  have ha : (0 : ℚ) ≤ gramCellStart k := Nat.cast_nonneg _
  rw [RationalInterval.mul_lo, RationalInterval.invPositive_lo, RationalInterval.invPositive_hi]
  simp only [RationalInterval.add_lo, RationalInterval.add_hi, RationalInterval.sub_lo,
    RationalInterval.sub_hi, RationalInterval.const_lo, RationalInterval.const_hi,
    gramCellCoordinate_lo hle, gramCellCoordinate_hi hle]
  have e₁ : 1 / (10 - (gramCellStart k : ℚ) / 800) ≤
      1 / (10 - (gramCellStart (k + 1) : ℚ) / 800) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have q₀ : 0 ≤ 1 / (10 - (gramCellStart k : ℚ) / 800) := by
    have : (0 : ℚ) < 10 - (gramCellStart k : ℚ) / 800 := by linarith
    positivity
  rw [min_eq_left (mul_le_mul_of_nonneg_left e₁ (by linarith)),
    min_eq_left (mul_le_mul_of_nonneg_left e₁ (by linarith)),
    min_eq_left (mul_le_mul_of_nonneg_right (by linarith) q₀)]
  have hs : gramCellStart k ≤ 8000 := by omega
  have hne : (8000 : ℚ) - gramCellStart k ≠ 0 := by linarith
  have hne' : (10 : ℚ) - gramCellStart k / 800 ≠ 0 := by linarith
  rw [Nat.cast_sub hs, Nat.cast_add]
  push_cast
  rw [mul_one_div, div_eq_div_iff hne' hne]
  ring

/-- The argument `(10 + x) / (10 - x)` of the logarithm has the exact upper endpoint
`(8000 + s) / (8000 - s)` at the end `s` of the cell. -/
private theorem gramLogArgument_hi {k : ℕ} (hk : k < 1026)
    (hR : 0 < ((RationalInterval.const 10).sub (gramCellCoordinate k)).lo) :
    (((RationalInterval.const 10).add (gramCellCoordinate k)).mul
      (((RationalInterval.const 10).sub (gramCellCoordinate k)).invPositive hR)).hi =
      ((8000 + gramCellStart (k + 1) : ℕ) : ℚ) / ((8000 - gramCellStart (k + 1) : ℕ) : ℚ) := by
  have hg := gramCell_geometry ⟨k, hk⟩
  simp only at hg
  have hle : gramCellStart k ≤ gramCellStart (k + 1) := hg.2.1.le
  have h₀ : (gramCellStart k : ℚ) ≤ gramCellStart (k + 1) := by exact_mod_cast hle
  have h₁ : (gramCellStart (k + 1) : ℚ) ≤ 7998 := by exact_mod_cast hg.2.2.1
  have ha : (0 : ℚ) ≤ gramCellStart k := Nat.cast_nonneg _
  rw [RationalInterval.mul_hi, RationalInterval.invPositive_lo, RationalInterval.invPositive_hi]
  simp only [RationalInterval.add_lo, RationalInterval.add_hi, RationalInterval.sub_lo,
    RationalInterval.sub_hi, RationalInterval.const_lo, RationalInterval.const_hi,
    gramCellCoordinate_lo hle, gramCellCoordinate_hi hle]
  have e₁ : 1 / (10 - (gramCellStart k : ℚ) / 800) ≤
      1 / (10 - (gramCellStart (k + 1) : ℚ) / 800) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have q₀ : 0 ≤ 1 / (10 - (gramCellStart (k + 1) : ℚ) / 800) := by
    have : (0 : ℚ) < 10 - (gramCellStart (k + 1) : ℚ) / 800 := by linarith
    positivity
  rw [max_eq_right (mul_le_mul_of_nonneg_left e₁ (by linarith)),
    max_eq_right (mul_le_mul_of_nonneg_left e₁ (by linarith)),
    max_eq_right (mul_le_mul_of_nonneg_right (by linarith) q₀)]
  have hs : gramCellStart (k + 1) ≤ 8000 := by omega
  have hne : (8000 : ℚ) - gramCellStart (k + 1) ≠ 0 := by linarith
  have hne' : (10 : ℚ) - gramCellStart (k + 1) / 800 ≠ 0 := by linarith
  rw [Nat.cast_sub hs, Nat.cast_add]
  push_cast
  rw [mul_one_div, div_eq_div_iff hne' hne]
  ring

private theorem gramLogBalls_encloses (P : ℕ) {k : ℕ} (hk : k < 1026)
    (hR : 0 < ((RationalInterval.const 10).sub (gramCellCoordinate k)).lo)
    (hT : 0 < (((RationalInterval.const 10).add (gramCellCoordinate k)).mul
      (((RationalInterval.const 10).sub (gramCellCoordinate k)).invPositive hR)).lo) :
    (gramLogBalls P k).Encloses P (RationalInterval.logRangeWith
      (((RationalInterval.const 10).add (gramCellCoordinate k)).mul
        (((RationalInterval.const 10).sub (gramCellCoordinate k)).invPositive hR))
      RationalInterval.logSeriesTerms hT) :=
  logRangeFrac_encloses (gramLogArgument_lo hk hR) (gramLogArgument_hi hk hR) hT

/-- The lower endpoint of a recorded interval in units of `2⁻⁴⁰`. -/
private theorem recordedRange_lo (x y : ℤ) :
    ((RationalInterval.const (1 / 1099511627776)).mul
      (Profiles.NonlinearWeightBounds.integerHull x y)).lo =
      min ((x : ℚ) / 1099511627776) ((y : ℚ) / 1099511627776) := by
  have hc : (0 : ℚ) ≤ 1 / 1099511627776 := by norm_num
  rw [(const_mul_endpoints _ _).1]
  simp only [Profiles.NonlinearWeightBounds.integerHull, RationalInterval.hull_lo,
    RationalInterval.hull_hi, RationalInterval.const_lo, RationalInterval.const_hi]
  rcases le_total (x : ℚ) y with h | h
  · rw [min_eq_left h, max_eq_right h, min_eq_left (mul_le_mul_of_nonneg_left h hc),
      min_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
    ring
  · rw [min_eq_right h, max_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hc),
      min_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    ring

/-- The upper endpoint of a recorded interval in units of `2⁻⁴⁰`. -/
private theorem recordedRange_hi (x y : ℤ) :
    ((RationalInterval.const (1 / 1099511627776)).mul
      (Profiles.NonlinearWeightBounds.integerHull x y)).hi =
      max ((x : ℚ) / 1099511627776) ((y : ℚ) / 1099511627776) := by
  have hc : (0 : ℚ) ≤ 1 / 1099511627776 := by norm_num
  rw [(const_mul_endpoints _ _).2]
  simp only [Profiles.NonlinearWeightBounds.integerHull, RationalInterval.hull_lo,
    RationalInterval.hull_hi, RationalInterval.const_lo, RationalInterval.const_hi]
  rcases le_total (x : ℚ) y with h | h
  · rw [min_eq_left h, max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hc),
      max_eq_right (div_le_div_of_nonneg_right h (by norm_num))]
    ring
  · rw [min_eq_right h, max_eq_left h, max_eq_right (mul_le_mul_of_nonneg_left h hc),
      max_eq_left (div_le_div_of_nonneg_right h (by norm_num))]
    ring

private theorem gramRecordedBalls_encloses (P : ℕ) {k j : ℕ} (hk : k < 1026) (hj : j < 7) :
    (gramRecordedBalls P k j).Encloses P ((RationalInterval.const (1 / 1099511627776)).mul
      (Profiles.NonlinearWeightBounds.integerHull
        ((gramCellDyadicData[k]?.getD #[])[j]?.getD (0, 0)).1
        ((gramCellDyadicData[k]?.getD #[])[j]?.getD (0, 0)).2)) := by
  rw [gramCellDyadicData_getD hk, gramCellRow_getD k hj]
  have h₁ := Nonlocal.Canonical.Convolution.pairFracBall_encloses P
    (blockSlot 48 128 (gramCellEndpointBlocks j false) k, slotBias 48) 1099511627776
  have h₂ := Nonlocal.Canonical.Convolution.pairFracBall_encloses P
    (blockSlot 48 128 (gramCellEndpointBlocks j true) k, slotBias 48) 1099511627776
  simp only [pairValue, ← blockSignedSlot_eq] at h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [recordedRange_lo]
    exact GridBall.min_encloses h₁ h₂
  · rw [recordedRange_hi]
    exact GridBall.max_encloses h₁ h₂

/-- A cell passing the ball check passes the recorded-box check. -/
theorem gramRecordedCellCheck_of_ballCheck {k : ℕ} (hk : k < 1026)
    (h : gramCellBallsCheck P k = true) : GramRecordedCellCheck k := by
  have hX := gramCellCoordinateBalls_encloses P k
  have hF := gramCellHullBalls_encloses (S := valueBalls P) (F := valueRange) hk
    fun i hi ↦ valueBalls_encloses P hi
  have hFX := gramCellHullBalls_encloses (S := firstBalls P) (F := firstRange) hk
    fun i hi ↦ firstBalls_encloses P hi
  have hFXX := gramCellHullBalls_encloses (S := secondBalls P) (F := secondRange) hk
    fun i hi ↦ secondBalls_encloses P hi
  have hFXXX := gramCellHullBalls_encloses (S := thirdBalls P) (F := thirdRange) hk
    fun i hi ↦ thirdBalls_encloses P hi
  have hC := gramCellHullBalls_encloses (S := cutoffPanelBalls P) (F := cutoffPanelRange) hk
    fun i _ ↦ cutoffPanelBalls_encloses P i
  have hD₁ := add_encloses (const_encloses (P := P) 10) hX
  have hR := sub_encloses (const_encloses (P := P) 10) hX
  have hD₂ := add_encloses (const_encloses (P := P) 250) (powNat_encloses hX 2)
  simp only [gramCellBallsCheck, insideCertain, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, ⟨i0a, i0b⟩⟩, ⟨i1a, i1b⟩⟩, ⟨i2a, i2b⟩⟩,
    ⟨i3a, i3b⟩⟩, ⟨i4a, i4b⟩⟩, ⟨i5a, i5b⟩⟩, ⟨i6a, i6b⟩⟩ := h
  have hF₀ := lo_pos_of (neg_encloses hF) h₁
  have hD₁₀ := lo_pos_of hD₁ h₂
  have hR₀ := lo_pos_of hR h₃
  have hD₂₀ := lo_pos_of hD₂ h₄
  have hIU := invPositive_encloses (neg_encloses hF) hF₀
  have hA := dyadicHull_encloses (bits := 40) (coefficientBalls_encloses hX hFXX hIU)
  have hB := dyadicHull_encloses (bits := 40)
    (coefficientDerivBalls_encloses hX hF hFX hFXX hFXXX hIU)
  have hIP := invPositive_encloses hD₁ hD₁₀
  have hE := dyadicHull_encloses (bits := 40) (bulkBalls_encloses hX hA hB hIP
    (invPositive_encloses hD₂ hD₂₀) (decide (gramCellStart k < 5200)))
  have hH := dyadicHull_encloses (bits := 40) (gramFactorBalls_encloses hX hF hFX hC)
  have hQ := mul_encloses hD₁ (neg_encloses hH)
  have hQ₀ := lo_pos_of hQ h₅
  have hW := dyadicHull_encloses (bits := 40)
    (gramWeightBalls_encloses hX (invPositive_encloses hQ hQ₀) hE)
  have hW₀ := lo_pos_of hW h₆
  have hT₀ : 0 < (((RationalInterval.const 10).add (gramCellCoordinate k)).mul
      (((RationalInterval.const 10).sub (gramCellCoordinate k)).invPositive hR₀)).lo := by
    have hg := gramCell_geometry ⟨k, hk⟩
    simp only at hg
    rw [gramLogArgument_lo hk hR₀]
    exact div_pos (by positivity) (by exact_mod_cast (by omega : 0 < 8000 - gramCellStart k))
  have hIPI := invPositive_encloses (Nonlocal.Canonical.Convolution.piBalls_encloses P)
    Certificates.Residual.piInterval_lo_pos
  have hSC := mul_encloses (mul_encloses (mulConst_encloses
    (mul_encloses (gramLogBalls_encloses P hk hR₀ hT₀) hIPI) (1 / 10)) (powNat_encloses hX 2)) hR
  have hrec (j : ℕ) (hj : j < 7) := gramRecordedBalls_encloses P hk hj
  have hn₀ := dyadicHull_encloses (bits := 32) hSC
  have hn₁ := dyadicHull_encloses (bits := 32) (add_encloses (mul_encloses (mul_encloses
    (sub_encloses hA (const_encloses (7 / 100))) hX) (sub_encloses (const_encloses 10) hX))
    (mul_encloses (constMul_encloses (Nonlocal.Canonical.Convolution.piBalls_encloses P)
      (49 / 4400)) hSC))
  have hn₂ := dyadicHull_encloses (bits := 32) (sub_encloses hSC (mul_encloses (mul_encloses
    (constMul_encloses hX 2) (sub_encloses (const_encloses 10) hX)) hIPI))
  have hn₃ := dyadicHull_encloses (bits := 32) (cond_encloses (b := decide (gramCellStart k < 5200))
    (mul_encloses (mul_encloses hB hX) (sub_encloses (const_encloses 10) hX)) (const_encloses 0))
  have hn₄ := dyadicHull_encloses (bits := 32) (add_encloses hSC (mul_encloses (mul_encloses
    (constMul_encloses (powNat_encloses hX 3) 2) hIPI) hIP))
  have hn₅ := dyadicHull_encloses (bits := 32) (cond_encloses (b := decide (gramCellStart k < 5200))
    (const_encloses 0) (mul_encloses (neg_encloses hB)
      (powNat_encloses (sub_encloses (const_encloses 10) hX) 2)))
  have hn₆ := dyadicHull_encloses (bits := 40) (invPositive_encloses hW hW₀)
  unfold GramRecordedCellCheck gramCellBox
  simp only [hF₀, hD₁₀, hR₀, hD₂₀, hQ₀, hW₀, hT₀, ↓reduceDIte]
  unfold GramCellBox.ContainedIn
  refine ⟨fun i ↦ ?_, GridBall.le_of_leCertain (hrec 6 (by norm_num)).1 hn₆.1 i6a,
    GridBall.le_of_leCertain hn₆.2 (hrec 6 (by norm_num)).2 i6b⟩
  obtain ⟨i, b⟩ := i
  fin_cases i <;> cases b
  · exact ⟨GridBall.le_of_leCertain (hrec 0 (by norm_num)).1 hn₀.1 i0a,
      GridBall.le_of_leCertain hn₀.2 (hrec 0 (by norm_num)).2 i0b⟩
  · exact ⟨GridBall.le_of_leCertain (hrec 1 (by norm_num)).1 hn₁.1 i1a,
      GridBall.le_of_leCertain hn₁.2 (hrec 1 (by norm_num)).2 i1b⟩
  · exact ⟨GridBall.le_of_leCertain (hrec 2 (by norm_num)).1 hn₂.1 i2a,
      GridBall.le_of_leCertain hn₂.2 (hrec 2 (by norm_num)).2 i2b⟩
  · exact ⟨GridBall.le_of_leCertain (hrec 3 (by norm_num)).1 hn₃.1 i3a,
      GridBall.le_of_leCertain hn₃.2 (hrec 3 (by norm_num)).2 i3b⟩
  · exact ⟨GridBall.le_of_leCertain (hrec 4 (by norm_num)).1 hn₄.1 i4a,
      GridBall.le_of_leCertain hn₄.2 (hrec 4 (by norm_num)).2 i4b⟩
  · exact ⟨GridBall.le_of_leCertain (hrec 5 (by norm_num)).1 hn₅.1 i5a,
      GridBall.le_of_leCertain hn₅.2 (hrec 5 (by norm_num)).2 i5b⟩

end DeGregorio.Stability.Refined.Canonical
