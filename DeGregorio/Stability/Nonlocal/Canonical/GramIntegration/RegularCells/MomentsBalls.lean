/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.Moments
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells.EvaluationBalls
public import DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.ProfileCellsBalls
public import CAS.Numerics.GridBallLog

/-!
# Balls for the signed boundary moments

The six moment ranges of `Moments` have mirrors on the input balls `S`, the cutoff balls `C`
and the weight balls `W` of panel `i` at precision `P`. The endpoints of the mean-moment ratio
are the fractions `(8000 + i) / (8000 - i)` and `(8001 + i) / (7999 - i)` (`meanRatio_ends`), so
its logarithm has exact point balls (`meanLogBalls_encloses`). Each mirror encloses its exact
range (`correctedEndpointMomentBalls_encloses` and its neighbours), and `momentsValidCertain`
decides `MomentsValid i` (`momentsValid_of_certain`).
-/

@[expose] public section

namespace DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells

open CAS.Numerics IntervalBalls CAS.Continuum ReserveCells

/-- The balls of `piInterval`. -/
def piBalls (P : ℕ) : IntervalBalls :=
  ofFracs P false 314159265358979323846 (10 ^ 20) false 314159265358979323847 (10 ^ 20)

/-- The balls of `positiveLog (meanRatio i)`. -/
def meanLogBalls (P i : ℕ) : IntervalBalls :=
  dyadicHull P 40 (logRangeFrac P RationalInterval.logSeriesTerms (8000 + i) (8000 - i) (8001 + i)
    (7999 - i))

/-- The balls of `originMoment i`. -/
def originMomentBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  dyadicHull P 40 (divPositiveOrZero P (const P (-2)) ((piBalls P).mul P S.x))

/-- The balls of `meanMoment i`. -/
def meanMomentBalls (P i : ℕ) : IntervalBalls :=
  dyadicHull P 40 (divPositiveOrZero P (meanLogBalls P i) (constMul 10 (piBalls P)))

/-- The balls of `endpointMoment i`. -/
def endpointMomentBalls (P : ℕ) (S : InputsBalls) : IntervalBalls :=
  dyadicHull P 40 (divPositiveOrZero P (constMul 2 S.x) ((piBalls P).mul P (S.gap P)))

/-- The balls of `correctedOriginMoment i`. -/
def correctedOriginMomentBalls (P i : ℕ) (S : InputsBalls) (C W : IntervalBalls) :
    IntervalBalls :=
  dyadicHull P 40 (((((C.mul P (ProfileCells.originCellBalls P i)).add
    (((const P 1).sub C).mul P (ProfileCells.rightThirdCellBalls P i))).mul P W).add
      ((constMul (1 / 250) (piBalls P)).mul P (endpointMomentBalls P S))).sub
        ((constMul (1 / 800) (piBalls P)).mul P (originMomentBalls P S)))

/-- The balls of `correctedMeanMoment i`. -/
def correctedMeanMomentBalls (P i : ℕ) (C W : IntervalBalls) : IntervalBalls :=
  dyadicHull P 40 ((((C.mul P (ProfileCells.originCellBalls P i)).add
    (((const P 1).sub C).mul P (ProfileCells.rightCellBalls P i))).mul P W).sub
      (constMul (6 / 3125) (meanMomentBalls P i)))

/-- The balls of `correctedEndpointMoment i`. -/
def correctedEndpointMomentBalls (P i : ℕ) (S : InputsBalls) (C W : IntervalBalls) :
    IntervalBalls :=
  dyadicHull P 40 ((((((constMul (-2 / 3) (S.x.sub (const P 10))).mul P S.p).mul P
    ((const P 1).sub C)).mul P W).sub
      (((constMul (1 / 500) (piBalls P)).add (const P (6 / 3125))).mul P
        (endpointMomentBalls P S))).sub (constMul (12 / 3125) (meanMomentBalls P i)))

/-- The denominators of `MomentsValid i` other than the mean ratio are certainly positive. -/
def momentsValidCertain (P : ℕ) (S : InputsBalls) : Bool :=
  GridBall.posCertain ((piBalls P).mul P S.x).lo &&
    GridBall.posCertain ((const P 10).sub S.x).lo &&
    GridBall.posCertain (constMul 10 (piBalls P)).lo &&
    GridBall.posCertain ((piBalls P).mul P (S.gap P)).lo

/-! ### Enclosures -/

/-- `piBalls P` encloses `RationalInterval.piInterval`. -/
theorem piBalls_encloses (P : ℕ) : (piBalls P).Encloses P RationalInterval.piInterval :=
  ofFracs_encloses (by norm_num [RationalInterval.piInterval, RationalInterval.piLower, signedFrac])
    (by norm_num [RationalInterval.piInterval, RationalInterval.piUpper, signedFrac])

private theorem ratio_ends {X : RationalInterval} (ha : 0 ≤ X.lo) (hb : X.hi < 10) :
    (RationalInterval.divPositiveOrZero ((RationalInterval.const 10).add X)
        ((RationalInterval.const 10).sub X)).lo = (10 + X.lo) / (10 - X.lo) ∧
      (RationalInterval.divPositiveOrZero ((RationalInterval.const 10).add X)
        ((RationalInterval.const 10).sub X)).hi = (10 + X.hi) / (10 - X.hi) := by
  have hle := X.hle
  have hJ : 0 < ((RationalInterval.const 10).sub X).lo := by
    simp only [RationalInterval.sub_lo, RationalInterval.const_lo]; linarith
  unfold RationalInterval.divPositiveOrZero
  rw [dite_eq_left hJ]
  obtain ⟨hlo, hhi⟩ := divPositive_endpoints ((RationalInterval.const 10).add X)
    ((RationalInterval.const 10).sub X) hJ
  rw [hlo, hhi]
  simp only [RationalInterval.add_lo, RationalInterval.add_hi, RationalInterval.sub_lo,
    RationalInterval.sub_hi, RationalInterval.const_lo, RationalInterval.const_hi]
  have h₁ : (0 : ℚ) < 10 - X.hi := by linarith
  have h₂ : 10 - X.hi ≤ 10 - X.lo := by linarith
  exact ⟨min_eq_left (div_le_div_of_nonneg_left (by linarith) h₁ h₂),
    max_eq_right (div_le_div_of_nonneg_left (by linarith) h₁ h₂)⟩

open DeGregorio.Certificates.Residual in
/-- For `i < 7999`, `meanRatio` of cell `i` runs from `(8000 + i) / (8000 - i)` to
`(8001 + i) / (7999 - i)`. -/
theorem meanRatio_ends {i : ℕ} (hi : i < 7999) :
    (meanRatio ⟨i, by omega⟩).lo = ((8000 + i : ℕ) : ℚ) / ((8000 - i : ℕ) : ℚ) ∧
      (meanRatio ⟨i, by omega⟩).hi = ((8001 + i : ℕ) : ℚ) / ((7999 - i : ℕ) : ℚ) := by
  have hx : (inputs ⟨i, by omega⟩).x = referencePanelCell ⟨i, by omega⟩ := rfl
  have hlo : (referencePanelCell ⟨i, by omega⟩).lo = (i : ℚ) / 800 := rfl
  have hhi : (referencePanelCell ⟨i, by omega⟩).hi = ((i : ℚ) + 1) / 800 := rfl
  have hi' : (i : ℚ) < 7999 := by exact_mod_cast hi
  obtain ⟨e₁, e₂⟩ := ratio_ends (X := (inputs ⟨i, by omega⟩).x)
    (by rw [hx, hlo]; positivity) (by rw [hx, hhi]; linarith)
  unfold meanRatio
  rw [e₁, e₂, hx, hlo, hhi, Nat.cast_sub (by omega : i ≤ 8000),
    Nat.cast_sub (by omega : i ≤ 7999)]
  push_cast
  constructor
  · rw [div_eq_div_iff (by linarith : (0 : ℚ) < 10 - (i : ℚ) / 800).ne'
      (by linarith : (0 : ℚ) < 8000 - i).ne']
    ring
  · rw [div_eq_div_iff (by linarith : (0 : ℚ) < 10 - ((i : ℚ) + 1) / 800).ne'
      (by linarith : (0 : ℚ) < 7999 - i).ne']
    ring

private theorem meanRatio_pos {i : ℕ} (hi : i < 7999) : 0 < (meanRatio ⟨i, by omega⟩).lo := by
  rw [(meanRatio_ends hi).1]
  exact div_pos (by positivity) (by exact_mod_cast (by omega : 0 < 8000 - i))

private theorem meanLogBalls_encloses (P : ℕ) {i : ℕ} (hi : i < 7999) :
    (meanLogBalls P i).Encloses P (positiveLog (meanRatio ⟨i, by omega⟩)) := by
  unfold positiveLog
  rw [dite_eq_left (meanRatio_pos hi)]
  exact dyadicHull_encloses (logRangeFrac_encloses (meanRatio_ends hi).1 (meanRatio_ends hi).2 _)

variable {P : ℕ} {S : InputsBalls} {C W : IntervalBalls} {i : ℕ}

/-- `originMomentBalls P S` encloses `originMoment ⟨i, hi⟩` when `S` encloses
`inputs ⟨i, hi⟩`. -/
theorem originMomentBalls_encloses (hi : i < 8000) (h : S.Encloses P (inputs ⟨i, hi⟩)) :
    (originMomentBalls P S).Encloses P (originMoment ⟨i, hi⟩) :=
  dyadicHull_encloses (divPositiveOrZero_encloses (const_encloses _)
    (mul_encloses (piBalls_encloses P) h.1))

/-- For `i < 7999`, `meanMomentBalls P i` encloses `meanMoment` of cell `i`. -/
theorem meanMomentBalls_encloses (hi : i < 7999) :
    (meanMomentBalls P i).Encloses P (meanMoment ⟨i, by omega⟩) :=
  dyadicHull_encloses (divPositiveOrZero_encloses (meanLogBalls_encloses P hi)
    (constMul_encloses (piBalls_encloses P) 10))

/-- `endpointMomentBalls P S` encloses `endpointMoment ⟨i, hi⟩` when `S` encloses
`inputs ⟨i, hi⟩`. -/
theorem endpointMomentBalls_encloses (hi : i < 8000) (h : S.Encloses P (inputs ⟨i, hi⟩)) :
    (endpointMomentBalls P S).Encloses P (endpointMoment ⟨i, hi⟩) :=
  dyadicHull_encloses (divPositiveOrZero_encloses (constMul_encloses h.1 2)
    (mul_encloses (piBalls_encloses P) (InputsBalls.gap_encloses h)))

/-- `correctedOriginMomentBalls P i S C W` encloses `correctedOriginMoment ⟨i, hi⟩` when `S`,
`C` and `W` enclose `inputs ⟨i, hi⟩`, `Cutoff.panelRange i` and `weight ⟨i, hi⟩`. -/
theorem correctedOriginMomentBalls_encloses (hi : i < 8000) (h : S.Encloses P (inputs ⟨i, hi⟩))
    (hC : C.Encloses P (Cutoff.panelRange i)) (hW : W.Encloses P (weight ⟨i, hi⟩)) :
    (correctedOriginMomentBalls P i S C W).Encloses P (correctedOriginMoment ⟨i, hi⟩) :=
  dyadicHull_encloses (sub_encloses (add_encloses (mul_encloses (add_encloses
    (mul_encloses hC (ProfileCells.originCellBalls_encloses P hi))
    (mul_encloses (sub_encloses (const_encloses 1) hC)
      (ProfileCells.rightThirdCellBalls_encloses P hi))) hW)
    (mul_encloses (constMul_encloses (piBalls_encloses P) _) (endpointMomentBalls_encloses hi h)))
    (mul_encloses (constMul_encloses (piBalls_encloses P) _) (originMomentBalls_encloses hi h)))

/-- For `i < 7999`, `correctedMeanMomentBalls P i C W` encloses `correctedMeanMoment` of cell
`i` when `C` and `W` enclose `Cutoff.panelRange i` and `weight` of cell `i`. -/
theorem correctedMeanMomentBalls_encloses (hi : i < 7999)
    (hC : C.Encloses P (Cutoff.panelRange i)) (hW : W.Encloses P (weight ⟨i, by omega⟩)) :
    (correctedMeanMomentBalls P i C W).Encloses P (correctedMeanMoment ⟨i, by omega⟩) :=
  dyadicHull_encloses (sub_encloses (mul_encloses (add_encloses
    (mul_encloses hC (ProfileCells.originCellBalls_encloses P (by omega)))
    (mul_encloses (sub_encloses (const_encloses 1) hC)
      (ProfileCells.rightCellBalls_encloses P (by omega)))) hW)
    (constMul_encloses (meanMomentBalls_encloses hi) _))

/-- For `i < 7999`, `correctedEndpointMomentBalls P i S C W` encloses
`correctedEndpointMoment` of cell `i` when `S`, `C` and `W` enclose `inputs`,
`Cutoff.panelRange i` and `weight` of cell `i`. -/
theorem correctedEndpointMomentBalls_encloses (hi : i < 7999)
    (h : S.Encloses P (inputs ⟨i, by omega⟩)) (hC : C.Encloses P (Cutoff.panelRange i))
    (hW : W.Encloses P (weight ⟨i, by omega⟩)) :
    (correctedEndpointMomentBalls P i S C W).Encloses P (correctedEndpointMoment ⟨i, by omega⟩) :=
  dyadicHull_encloses (sub_encloses (sub_encloses (mul_encloses (mul_encloses (mul_encloses
    (constMul_encloses (sub_encloses h.1 (const_encloses 10)) _) h.2.2.1)
      (sub_encloses (const_encloses 1) hC)) hW)
    (mul_encloses (add_encloses (constMul_encloses (piBalls_encloses P) _) (const_encloses _))
      (endpointMomentBalls_encloses (by omega) h)))
    (constMul_encloses (meanMomentBalls_encloses hi) _))

/-- For `i < 7999`, when `S` encloses the inputs of cell `i`, a true `momentsValidCertain P S`
proves `MomentsValid` for cell `i`. -/
theorem momentsValid_of_certain (hi : i < 7999) (h : S.Encloses P (inputs ⟨i, by omega⟩))
    (hv : momentsValidCertain P S = true) : MomentsValid ⟨i, by omega⟩ := by
  simp only [momentsValidCertain, Bool.and_eq_true] at hv
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hv
  exact ⟨lo_pos_of (mul_encloses (piBalls_encloses P) h.1) h₁,
    lo_pos_of (sub_encloses (const_encloses 10) h.1) h₂, meanRatio_pos hi,
    lo_pos_of (constMul_encloses (piBalls_encloses P) 10) h₃,
    lo_pos_of (mul_encloses (piBalls_encloses P) (InputsBalls.gap_encloses h)) h₄⟩

end DeGregorio.Stability.Nonlocal.Canonical.GramIntegration.RegularCells
