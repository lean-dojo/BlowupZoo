/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Profiles.NonlinearWeightBounds.SpatialBalls

/-!
# Balls for the cutoff margins of the transition panels

`transitionMarginBalls` is the cutoff-corner margin `transitionMarginRange` evaluated on
`IntervalBalls`: the same expression, each interval operation replaced by its ball version at
precision `P`. Its enclosure of the exact margin is proved next to the margin itself.
-/

@[expose] public section

namespace DeGregorio.Profiles.NonlinearWeightBounds

open CAS.Numerics IntervalBalls

/-- The balls of `transitionMarginRange X F Q R c left origin upper` at precision `P`. -/
def transitionMarginBalls (P : ℕ) (X F Q R : IntervalBalls) (c : ℤ)
    (left origin upper : Bool) : IntervalBalls :=
  let N := ((const P (100000 * 800 ^ 4)).sub (constMul (500 * 800 ^ 2) (X.powNat P 2))).add
    (constMul 3 (X.powNat P 4))
  let NX := (constMul (-1000 * 800 ^ 2) X).add (constMul 12 (X.powNat P 3))
  let V := (const P (8000 ^ 2)).sub (X.powNat P 2)
  let XV := X.mul P V
  let K := XV.mul P N
  let NK := ((XV.mul P NX).sub ((constMul 3 V).mul P N)).add
    ((constMul 2 (X.powNat P 2)).mul P N)
  let d := cond left X ((const P 8000).sub X)
  let H₀ := (constMul 15 F).sub ((constMul 3 X).mul P Q)
  let H₁ := (constMul 15 F).sub ((constMul 5 (X.sub (const P 8000))).mul P Q)
  let D₀ := (constMul 12 Q).sub ((constMul 3 X).mul P R)
  let D₁ := (constMul 10 Q).sub ((constMul 5 (X.sub (const P 8000))).mul P R)
  let H := cond origin H₀ H₁
  let HD := cond origin D₀ D₁
  let HP := (constMul (c : ℚ) (H₀.sub H₁)).add (constMul 8000 HD)
  let num := (((constMul 8000 d).mul P NK).mul P H).sub ((d.mul P K).mul P HP)
  (cond upper num num.neg).sub ((constMul 32000 K).mul P H)

end DeGregorio.Profiles.NonlinearWeightBounds
