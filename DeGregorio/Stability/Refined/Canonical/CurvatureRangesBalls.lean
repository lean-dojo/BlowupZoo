/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureRanges
public import DeGregorio.Stability.Refined.Canonical.CurvatureSourcesBalls
public import DeGregorio.Stability.Refined.Canonical.CurvatureSupportBalls
public import DeGregorio.Stability.Refined.Canonical.JetRangesBalls
public import DeGregorio.Stability.Refined.Canonical.SupportLogBalls

/-!
# Balls for the derivative-factor enclosures of K

`curvatureFactorBalls P j` evaluates the expression of `curvatureFactorRange` on
`IntervalBalls`: the jet balls of `JetRangesBalls`, the source and support balls, the
logarithms of the support distances at their exact endpoints (`SupportLogBalls`) and the same
outward roundings.
`curvatureFactorBallCheck j` decides `curvatureFactorCheck j` from balls of precision `80`
(`curvatureFactorCheck_of_ballCheck`): the denominators are certainly positive and the lower
endpoint of the factor is certainly nonnegative.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum
open Certificates.Residual (piInterval_lo_pos)

/-- The balls of the factor of `curvatureFactorRange` on panel `j` at precision `P`, without the
denominator tests. -/
def curvatureFactorBalls (P j : ℕ) : IntervalBalls :=
  let X := coordinateBalls P j
  let F := valueBalls P j
  let FX := firstBalls P j
  let D := X.add (const P 10)
  let R := (const P 10).sub X
  let T := (const P 100).sub (X.powNat P 2)
  let LP := dyadicHull P 40 (supportPlusLogBalls P RationalInterval.logSeriesTerms j)
  let LR := dyadicHull P 40 (supportMinusLogBalls P RationalInterval.logSeriesTerms j)
  let S := curvatureSupportSlopeBalls P
  let G := curvatureSupportSecondBalls P
  let Q := Nonlocal.Canonical.Convolution.piBalls P
  let U := dyadicHull P 32
    (divPositive P ((curvatureSecondSourceBalls P j).add (S.mul P (LP.sub LR))) Q)
  let V := dyadicHull P 32
    (divPositive P ((((curvatureThirdSourceBalls P j).sub (G.mul P (LP.add LR))).add
      (S.mul P ((invPositive P D).add (invPositive P R))))) Q)
  let H := dyadicHull P 32
    ((FX.mul P (invPositive P F.neg)).sub
      ((((const P 100).add (X.powNat P 2)).mul P (invPositive P X)).mul P (invPositive P T)))
  dyadicHull P 32 (V.add (U.mul P H))

/-- The denominator tests and the sign test of `curvatureFactorCheck j`, decided on balls of
precision `80`. -/
def curvatureFactorBallCheck (j : ℕ) : Bool :=
  let X := coordinateBalls 80 j
  GridBall.posCertain X.lo && GridBall.posCertain (valueBalls 80 j).neg.lo &&
    GridBall.posCertain (X.add (const 80 10)).lo &&
    GridBall.posCertain ((const 80 10).sub X).lo &&
    GridBall.posCertain ((const 80 100).sub (X.powNat 80 2)).lo &&
    GridBall.nonnegCertain (curvatureFactorBalls 80 j).lo

/-- A panel passing the ball check passes the factor sign check. -/
theorem curvatureFactorCheck_of_ballCheck {i : ℕ} (hi : i < 8000)
    (h : curvatureFactorBallCheck i = true) : curvatureFactorCheck i = true := by
  have hX := coordinateBalls_encloses 80 i
  have hF := valueBalls_encloses 80 hi
  have hFX := firstBalls_encloses 80 hi
  have hD := add_encloses hX (const_encloses (P := 80) 10)
  have hR := sub_encloses (const_encloses (P := 80) 10) hX
  have hT := sub_encloses (const_encloses (P := 80) 100) (powNat_encloses hX 2)
  simp only [curvatureFactorBallCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  have hX₀ := lo_pos_of hX h₁
  have hF₀ := lo_pos_of (neg_encloses hF) h₂
  have hD₀ := lo_pos_of hD h₃
  have hR₀ := lo_pos_of hR h₄
  have hT₀ := lo_pos_of hT h₅
  have hLP := dyadicHull_encloses (bits := 40)
    (supportPlusLogBalls_encloses 80 RationalInterval.logSeriesTerms i hD₀)
  have hLR := dyadicHull_encloses (bits := 40)
    (supportMinusLogBalls_encloses 80 RationalInterval.logSeriesTerms hi hR₀)
  have hS := curvatureSupportSlopeBalls_encloses 80
  have hG := curvatureSupportSecondBalls_encloses 80
  have hQ := Nonlocal.Canonical.Convolution.piBalls_encloses 80
  have hU := dyadicHull_encloses (bits := 32) (divPositive_encloses
    (add_encloses (curvatureSecondSourceBalls_encloses 80 ⟨i, hi⟩)
      (mul_encloses hS (sub_encloses hLP hLR))) hQ piInterval_lo_pos)
  have hV := dyadicHull_encloses (bits := 32) (divPositive_encloses
    (add_encloses (sub_encloses (curvatureThirdSourceBalls_encloses 80 ⟨i, hi⟩)
      (mul_encloses hG (add_encloses hLP hLR)))
      (mul_encloses hS (add_encloses (invPositive_encloses hD hD₀)
        (invPositive_encloses hR hR₀)))) hQ piInterval_lo_pos)
  have hH := dyadicHull_encloses (bits := 32) (sub_encloses
    (mul_encloses hFX (invPositive_encloses (neg_encloses hF) hF₀))
    (mul_encloses (mul_encloses (add_encloses (const_encloses 100) (powNat_encloses hX 2))
      (invPositive_encloses hX hX₀)) (invPositive_encloses hT hT₀)))
  have hres : (curvatureFactorBalls 80 i).Encloses 80 _ :=
    dyadicHull_encloses (bits := 32) (add_encloses hV (mul_encloses hU hH))
  have h₀ := GridBall.nonneg_of_nonnegCertain hres.1 h₆
  unfold curvatureFactorCheck curvatureFactorRange
  simp only [hi, ↓reduceDIte, hX₀, hF₀, hD₀, hR₀, hT₀, decide_eq_true_eq]
  exact h₀

end DeGregorio.Stability.Refined.Canonical
