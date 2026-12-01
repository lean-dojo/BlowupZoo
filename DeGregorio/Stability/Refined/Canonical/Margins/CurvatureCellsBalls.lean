/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.Margins.CurvatureCells
public import DeGregorio.Stability.Refined.Canonical.JetRangesBalls
public import DeGregorio.Stability.Nonlocal.Canonical.Convolution.VelocityValuesBalls
public import DeGregorio.Stability.Refined.Canonical.SupportLogBalls
public import DeGregorio.Stability.Refined.Canonical.CurvatureSourcesBalls

/-!
# Balls for the closed-cell velocity curvature

`curvatureBalls P i` evaluates `curvatureRange i` on balls at precision `P`: the checked source
sums from their slot blocks, the final slope from its stored numerator, and the support
logarithm at the exact endpoints of the support distances (`SupportLogBalls`). When the balls
decide that both support distances are positive (`curvatureBallsValid`), the exact range exists
and the balls enclose it (`curvatureRange_of_balls`).
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical.Margins

open CAS.Numerics IntervalBalls CAS.Continuum
open Certificates.Residual (piInterval_lo_pos)

/-- The balls of `midpointRegularRange i` at precision `P`. -/
def midpointRegularBalls (P i : ℕ) : IntervalBalls :=
  divPositive P ((secondSourceSumBalls P false i).sub (secondSourceSumBalls P true i))
    (Nonlocal.Canonical.Convolution.piBalls P)

/-- The balls of `regularCurvatureRange i` at precision `P`. -/
def regularCurvatureBalls (P i : ℕ) : IntervalBalls :=
  dyadicHull P 32 (inflate P (midpointRegularBalls P i) (271 / 100000))

/-- The balls of `finalSlopeRange` at precision `P`. -/
def finalSlopeBalls (P : ℕ) : IntervalBalls :=
  let s := GridBall.mulFrac 1 Profiles.GlobalReplay.denominator
    (Profiles.NonlinearWeightBounds.slopeBall P 8000)
  inflate P ⟨s, s⟩ Certificates.Residual.slopeErrorQ

/-- The balls of the support logarithm `supportLogRange (coordinateRange j)`. -/
def supportLogBalls (P j : ℕ) : IntervalBalls :=
  dyadicHull P 32 ((supportPlusLogBalls P 6 j).sub (supportMinusLogBalls P 6 j))

/-- The balls of `curvatureRange i` at precision `P`. -/
def curvatureBalls (P i : ℕ) : IntervalBalls :=
  dyadicHull P 32 ((regularCurvatureBalls P i).add
    ((divPositive P (finalSlopeBalls P) (Nonlocal.Canonical.Convolution.piBalls P)).mul P
      (supportLogBalls P i)))

/-- Both support distances of panel `i` are certainly positive at precision `P`. -/
def curvatureBallsValid (P i : ℕ) : Bool :=
  GridBall.posCertain ((coordinateBalls P i).add (const P 10)).lo &&
    GridBall.posCertain ((const P 10).sub (coordinateBalls P i)).lo

/-! ### Enclosures -/

private theorem midpointRegularBalls_encloses (P : ℕ) (i : Fin 8000) :
    (midpointRegularBalls P i.val).Encloses P (midpointRegularRange i) :=
  divPositive_encloses (sub_encloses
    (secondSourceSumBalls_eq P false i ▸
      Nonlocal.Canonical.Convolution.sourceSumBalls_encloses P 2 false i)
    (secondSourceSumBalls_eq P true i ▸
      Nonlocal.Canonical.Convolution.sourceSumBalls_encloses P 2 true i))
    (Nonlocal.Canonical.Convolution.piBalls_encloses P) piInterval_lo_pos

private theorem regularCurvatureBalls_encloses (P : ℕ) (i : Fin 8000) :
    (regularCurvatureBalls P i.val).Encloses P (regularCurvatureRange i) :=
  dyadicHull_encloses (inflate_encloses (midpointRegularBalls_encloses P i) _ _)

private theorem finalSlopeBalls_encloses (P : ℕ) :
    (finalSlopeBalls P).Encloses P finalSlopeRange := by
  have hs := GridBall.mulFrac_encloses (a := 1) (b := Profiles.GlobalReplay.denominator)
    (Profiles.NonlinearWeightBounds.slopeBall_encloses P (i := 8000) (by norm_num))
  have hq : (Profiles.GlobalReplay.slopeInteger 8000 : ℚ) *
      (((1 : ℕ) : ℚ) / (Profiles.GlobalReplay.denominator : ℕ)) =
        Certificates.Residual.candidateSlopeQ (Fin.last 8000) := by
    simp [Certificates.Residual.candidateSlopeQ, div_eq_mul_inv]
  rw [hq] at hs
  exact inflate_encloses (Nonlocal.Canonical.Convolution.pointBalls_encloses hs) _ _

/-- Balls deciding both support distances give the exact support logarithm and enclose it. -/
private theorem supportLogRange_of_balls {P j : ℕ} (hj : j < 8000)
    (h₁ : GridBall.posCertain ((coordinateBalls P j).add (const P 10)).lo = true)
    (h₂ : GridBall.posCertain ((const P 10).sub (coordinateBalls P j)).lo = true) :
    ∃ L, supportLogRange (coordinateRange j) = some L ∧ (supportLogBalls P j).Encloses P L := by
  have hX := coordinateBalls_encloses P j
  have hD₀ := lo_pos_of (add_encloses hX (const_encloses (P := P) 10)) h₁
  have hR₀ := lo_pos_of (sub_encloses (const_encloses (P := P) 10) hX) h₂
  refine ⟨_, ?_, dyadicHull_encloses (sub_encloses (supportPlusLogBalls_encloses P 6 j hD₀)
    (supportMinusLogBalls_encloses P 6 hj hR₀))⟩
  unfold supportLogRange
  simp only [hD₀, hR₀, ↓reduceDIte]

/-- Valid balls give the exact curvature range of panel `i` and enclose it. -/
theorem curvatureRange_of_balls {P : ℕ} (i : Fin 8000) (h : curvatureBallsValid P i.val = true) :
    ∃ U, curvatureRange i = some U ∧ (curvatureBalls P i.val).Encloses P U := by
  simp only [curvatureBallsValid, Bool.and_eq_true] at h
  obtain ⟨L, hL, hLb⟩ := supportLogRange_of_balls i.isLt h.1 h.2
  refine ⟨_, by rw [curvatureRange, hL]; rfl, dyadicHull_encloses (add_encloses
    (regularCurvatureBalls_encloses P i) (mul_encloses (divPositive_encloses
      (finalSlopeBalls_encloses P) (Nonlocal.Canonical.Convolution.piBalls_encloses P)
      piInterval_lo_pos) hLb))⟩

end DeGregorio.Stability.Refined.Canonical.Margins
