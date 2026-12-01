/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureSources
public import DeGregorio.Stability.Refined.Canonical.CurvatureSupport
public import CAS.Continuum.Interval.Elementary.Log
public import CAS.Continuum.Interval.Rational.DyadicHull

/-!
# Rational derivative-factor enclosures for K

The two source ranges contain the canonical logarithmic integrals on
each closed coarse comparison panel. Both support coefficients and the
logarithmic derivative of the weight are retained. Outward dyadic rounding
controls rational arithmetic size between the stages.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Continuum RationalInterval
open Certificates.Residual (piInterval_lo_pos)

/-- Enclose the derivative factor on one closed coarse panel, rejecting nonpositive denominators. -/
def curvatureFactorRange (j : Fin 8000) : Option RationalInterval :=
  let X := coordinateRange j.val
  let F := valueRange j.val
  let FX := firstRange j.val
  let P := X.add (const 10)
  let R := (const 10).sub X
  let T := (const 100).sub (X.powNat 2)
  if hX : 0 < X.lo then
    if hF : 0 < F.neg.lo then
      if hP : 0 < P.lo then
        if hR : 0 < R.lo then
          if hT : 0 < T.lo then
            let LP := dyadicHull 40 (logRange P hP)
            let LR := dyadicHull 40 (logRange R hR)
            let S := curvatureSupportSlopeRange
            let G := curvatureSupportSecondRange
            let U := dyadicHull 32
              (((curvatureSecondSourceRange j).add (S.mul (LP.sub LR))).divPositive
                piInterval piInterval_lo_pos)
            let V := dyadicHull 32
              ((((curvatureThirdSourceRange j).sub (G.mul (LP.add LR))).add
                (S.mul ((P.invPositive hP).add (R.invPositive hR)))).divPositive
                  piInterval piInterval_lo_pos)
            let H := dyadicHull 32
              ((FX.mul (F.neg.invPositive hF)).sub
                ((((const 100).add (X.powNat 2)).mul (X.invPositive hX)).mul
                  (T.invPositive hT)))
            some (dyadicHull 32 (V.add (U.mul H)))
          else none
        else none
      else none
    else none
  else none

/-- The finite sign check for one comparison panel. -/
def curvatureFactorCheck (i : ℕ) : Bool :=
  if hi : i < 8000 then
    match curvatureFactorRange ⟨i, hi⟩ with
    | some I => decide (0 ≤ I.lo)
    | none => false
  else false

end DeGregorio.Stability.Refined.Canonical
