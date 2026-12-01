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
# Amplitude, Lipschitz and rate bounds of the odd modes

`oddAmp a`, on the grid `2 ^ (-20)`, bounds the amplitude `radialAmpBound` of the odd mode `a`;
every Lipschitz constant `radialLipschitzQ` is at most `2 ^ 14`, the stored root satisfies
`l + (N + 1) / 2 ^ 64 ≤ 200` and `N = 0` or `N > 1`, and the degree is positive
(`oddModeCheck_all`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The amplitude bounds of the odd modes on the grid `2 ^ (-20)`, computed during
elaboration. -/
def oddAmpTable : ℕ :=
  computed_nat% (packSlots 64 1260 fun a ↦
    ((radialAmpBound (oddRadialMode a) * 2 ^ 20).ceil.toNat))

/-- The amplitude bound of the odd mode `a`, in units of `2 ^ (-20)`. -/
def oddAmp (a : ℕ) : ℕ := slot 64 a oddAmpTable

/-- The checks of the odd mode `a`: amplitude, Lipschitz constants, rate, a positive degree and a
stored root numerator `0` or above `1`. -/
def oddModeCheck (a : ℕ) : Bool :=
  decide (radialAmpBound (oddRadialMode a) ≤ (oddAmp a : ℚ) / 2 ^ 20) &&
    decide (radialLipschitzQ (oddRadialMode a) 0 ≤ 2 ^ 14) &&
    decide (radialLipschitzQ (oddRadialMode a) 1 ≤ 2 ^ 14) &&
    Nat.ble ((oddRadialMode a).numerator + 1) ((200 - (oddRadialMode a).degree) * 2 ^ 64) &&
    Nat.ble 1 (oddRadialMode a).degree &&
    (Nat.beq (oddRadialMode a).numerator 0 || Nat.blt 1 (oddRadialMode a).numerator)

/-- All 1,260 odd modes satisfy the stored amplitude bound at scale `2^-20`, both root-sensitivity
bounds `2^14`, and `degree + (numerator+1)/2^64 ≤ 200`. Their degrees are positive and their
root numerators are zero or greater than one. -/
theorem oddModeCheck_all : ∀ a : Fin 1260, oddModeCheck a = true := by
  cega [fast, batch := 64]

end NavierStokes.Nonuniqueness.Ball
