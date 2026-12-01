/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.ModeBounds
public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.ModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# Amplitude, Lipschitz and rate bounds of the even modes

`evenAmp a`, on the grid `2 ^ (-20)`, bounds the amplitude `radialAmpBound` of the even mode `a`;
every Lipschitz constant `radialLipschitzQ` is at most `2 ^ 14`, the stored root satisfies
`l + (N + 1) / 2 ^ 64 ≤ 200` and `N = 0` or `N > 1`, and the degree is positive
(`evenModeCheck_all`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The amplitude bounds of the even modes on the grid `2 ^ (-20)`, computed during
elaboration. -/
def evenAmpTable : ℕ :=
  computed_nat% (packSlots 64 1257 fun a ↦
    ((radialAmpBound (evenRadialMode a) * 2 ^ 20).ceil.toNat))

/-- The amplitude bound of the even mode `a`, in units of `2 ^ (-20)`. -/
def evenAmp (a : ℕ) : ℕ := slot 64 a evenAmpTable

/-- The checks of the even mode `a`: amplitude, Lipschitz constants, rate, a positive degree and a
stored root numerator `0` or above `1`. -/
def evenModeCheck (a : ℕ) : Bool :=
  decide (radialAmpBound (evenRadialMode a) ≤ (evenAmp a : ℚ) / 2 ^ 20) &&
    decide (radialLipschitzQ (evenRadialMode a) 0 ≤ 2 ^ 14) &&
    decide (radialLipschitzQ (evenRadialMode a) 1 ≤ 2 ^ 14) &&
    Nat.ble ((evenRadialMode a).numerator + 1) ((200 - (evenRadialMode a).degree) * 2 ^ 64) &&
    Nat.ble 1 (evenRadialMode a).degree &&
    (Nat.beq (evenRadialMode a).numerator 0 || Nat.blt 1 (evenRadialMode a).numerator)

/-- All 1,257 even modes satisfy the stored amplitude bound at scale `2^-20`, both root-sensitivity
bounds `2^14`, and `degree + (numerator+1)/2^64 ≤ 200`. Their degrees are positive and their
root numerators are zero or greater than one. -/
theorem evenModeCheck_all : ∀ a : Fin 1257, evenModeCheck a = true := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
