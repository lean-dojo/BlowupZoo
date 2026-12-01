/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureSources
public import DeGregorio.Certificates.Residual.Convolution.ThirdSource.ValuesBalls

/-!
# Balls for the curvature source enclosures

The ball mirrors of `curvatureSecondSourceRange` and `curvatureThirdSourceRange`: the checked
source sums read from their slot blocks, combined and inflated by the same radii
(`curvatureSecondSourceBalls_encloses`, `curvatureThirdSourceBalls_encloses`). The second-jet
source sums read their two product columns directly (`secondSourceSumBalls`, equal to
`sourceSumBalls P 2`), without the selector over the three jet orders.
-/

@[expose] public section

namespace DeGregorio.Stability.Refined.Canonical

open CAS.Numerics IntervalBalls CAS.Continuum
open Certificates.Residual.Convolution

/-- The numerator pair of `Products.value 2 reflected j` at the coefficient address `i`, read
from the two second-jet product columns. -/
def secondNumeratorPair (i : ℕ) : ℕ × ℕ :=
  pairAdd (pairSmul 2 (Nonlocal.Canonical.Convolution.coefficientPair
      (blockSlot 192 128 Nonlocal.Canonical.Convolution.Products.pair20Blocks i)))
    (pairSmul 6 (Nonlocal.Canonical.Convolution.coefficientPair
      (blockSlot 192 128 Nonlocal.Canonical.Convolution.Products.pair31Blocks i)))

/-- The balls of `sourceSumInterval 2 reflected j` at precision `P`. -/
def secondSourceSumBalls (P : ℕ) (reflected : Bool) (j : ℕ) : IntervalBalls :=
  let v := Nonlocal.Canonical.Convolution.pairFracBall P
    (secondNumeratorPair (Nonlocal.Canonical.Convolution.momentIndex reflected j))
    Nonlocal.Canonical.Convolution.Products.denominator
  ⟨v.sub (Nonlocal.Canonical.Convolution.momentErrorBall P),
    v.add (Nonlocal.Canonical.Convolution.momentErrorBall P)⟩

/-- `secondSourceSumBalls P reflected j` is `sourceSumBalls P 2 reflected j` by definition. -/
theorem secondSourceSumBalls_eq (P : ℕ) (reflected : Bool) (j : ℕ) :
    secondSourceSumBalls P reflected j =
      Nonlocal.Canonical.Convolution.sourceSumBalls P 2 reflected j :=
  rfl

/-- The balls of `curvatureSecondSourceRange j` at precision `P`. -/
def curvatureSecondSourceBalls (P j : ℕ) : IntervalBalls :=
  inflate P ((secondSourceSumBalls P false j).sub (secondSourceSumBalls P true j)) (1 / 30)

/-- The balls of `curvatureThirdSourceRange j` at precision `P`. -/
def curvatureThirdSourceBalls (P j : ℕ) : IntervalBalls :=
  inflate P ((ThirdSource.sourceSumBalls P false j).add (ThirdSource.sourceSumBalls P true j))
    (1 / 25)

/-- `curvatureSecondSourceBalls P j.val` encloses `curvatureSecondSourceRange j`. -/
theorem curvatureSecondSourceBalls_encloses (P : ℕ) (j : Fin 8000) :
    (curvatureSecondSourceBalls P j.val).Encloses P (curvatureSecondSourceRange j) :=
  inflate_encloses (sub_encloses
    (secondSourceSumBalls_eq P false j ▸
      Nonlocal.Canonical.Convolution.sourceSumBalls_encloses P 2 false j)
    (secondSourceSumBalls_eq P true j ▸
      Nonlocal.Canonical.Convolution.sourceSumBalls_encloses P 2 true j)) (1 / 30) (by norm_num)

/-- `curvatureThirdSourceBalls P j.val` encloses `curvatureThirdSourceRange j`. -/
theorem curvatureThirdSourceBalls_encloses (P : ℕ) (j : Fin 8000) :
    (curvatureThirdSourceBalls P j.val).Encloses P (curvatureThirdSourceRange j) :=
  inflate_encloses (add_encloses (ThirdSource.sourceSumBalls_encloses P false j)
    (ThirdSource.sourceSumBalls_encloses P true j)) (1 / 25) (by norm_num)

end DeGregorio.Stability.Refined.Canonical
