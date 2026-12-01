/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.LaurentGram
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import CAS.Numerics.PackedSlots -- shake: keep

/-!
# The moment kernels of the even residual pairings

The pairings of the even program integrate products of rows against the quarter-sine rule with the
moments `1 / (1 - 4s²)` of the even distances `2s`, as those of the residual kernel
(`NavierStokes.Nonuniqueness.Determinant.ResidualMoments`), but at `2^56`: the integer kernel is
`2^56` at `s = 0` and `-evMomentNat s` otherwise, `evMomentNat s` the rounding of
`2^56 / (4s² - 1)`, so that its rounding error is at most `2^-57` per distance. `evMomentRow W q`
packs minus the kernel on the `2q - 1` distances of a window of `q` slots, as `laurentApply` reads
it; the rows of the even program are stored literals in slots of `192` bits (`evMomentRowR`,
`evMomentRowE`, `evMomentRowP`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- `round (2^56 / (4k² - 1))`. -/
def evMomentNat (k : ℕ) : ℕ :=
  Nat.div (Nat.add (2 * 2 ^ 56) (Nat.sub (4 * k ^ 2) 1)) (2 * Nat.sub (4 * k ^ 2) 1)

/-- Minus the integer kernel at the compact distance `|r - (q - 1)|`: `evMomentNat` at nonzero
distances, `0` at the middle. -/
def evMomentEntry (q r : ℕ) : ℕ :=
  let u := Nat.add (Nat.sub r (q - 1)) (Nat.sub (q - 1) r)
  cond (Nat.blt 0 u) (evMomentNat u) 0

/-- Minus the kernel on the `2q - 1` distances of a window of `q` slots. -/
def evMomentRow (W q : ℕ) : ℕ := packSlots W (2 * q - 1) (evMomentEntry q)

/-- The packed kernel of the odd-frequency residual rows (`602` coefficients) in slots of
`192` bits. -/
def evMomentRowR : ℕ := nat_literal% (evMomentRow 192 602)

/-- The packed kernel of the even-frequency residual rows (`601` coefficients). -/
def evMomentRowE : ℕ := nat_literal% (evMomentRow 192 601)

/-- The packed kernel of the pressure rows (`301` coefficients). -/
def evMomentRowP : ℕ := nat_literal% (evMomentRow 192 301)

end NavierStokes.Nonuniqueness.EvenResidual
