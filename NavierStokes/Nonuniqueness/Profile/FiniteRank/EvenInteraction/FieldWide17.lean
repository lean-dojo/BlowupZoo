/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Bounds
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenInteraction.Bounds -- shake: keep

/-!
# The scaled numerators and coefficient sums of the stored even field 17

The wide rows hold the scaled numerators of `storedEvenTables 17` and have weighted coefficient
sums at most `coeffBound` (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The radial and swirl rows of stored even field `17` contain its numerators rescaled to `2^36` in
signed 127-bit slots. -/
theorem storedWide_check17 :
    storedWideCheck 127 36 (storedEvenTables 17) (evenRad 17) (evenSw 17) = true := by
  cega [fast]

/-- For stored even field `17`, each radial, overwritten polar and swirl array has weighted absolute
numerator sum at most `coeffBound`, with radial weights `2m + 2`. -/
theorem coeffSum_check17 :
    coeffSumCheck 300 150 127 coeffBound (evenRad 17) (evenPol 17) (evenSw 17) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
