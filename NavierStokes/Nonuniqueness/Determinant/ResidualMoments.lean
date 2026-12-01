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
# The moment kernels of the residual pairings

The pairings of two rows of exponential coefficients integrate `cos (uθ)` against the quarter-sine
rule, with moments `1 / (1 - 4 (u/2)²)` for even `u`. Two rows of one frequency parity, stored by
their coefficients of that parity (`q` of them), pair through the moments of the even distances
`2s`, `s` the distance of the compact indices from the middle `q - 1`. At `2^40` the integer
kernel is `2^40` at `s = 0` and `-momentNat s` otherwise, `momentNat s` the rounding of
`2^40 / (4s² - 1)`. `momentRow W q` packs minus the kernel on the `2q - 1` distances, as
`laurentApply` reads it, and `momentCst W q c0 N c d` is the constant row of the applied rows of
slots `c + η` with offset `d`: `d + window (N (c 𝟙)) - c0 c`. The packed kernels are stored
literals (`momentRowR`, `momentRowE`, `momentRowP`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- `round (2^40 / (4k² - 1))`. -/
def momentNat (k : ℕ) : ℕ :=
  Nat.div (Nat.add (2 * 2 ^ 40) (Nat.sub (4 * k ^ 2) 1)) (2 * Nat.sub (4 * k ^ 2) 1)

/-- Minus the integer kernel at the compact distance `|r - (q - 1)|` (the frequency distance
`2 |r - (q - 1)|`): `momentNat` at nonzero distances, `0` at the middle. -/
def momentEntry (q r : ℕ) : ℕ :=
  let u := Nat.add (Nat.sub r (q - 1)) (Nat.sub (q - 1) r)
  cond (Nat.blt 0 u) (momentNat u) 0

/-- Minus the kernel on the `2q - 1` distances of a window of `q` slots. -/
def momentRow (W q : ℕ) : ℕ := packSlots W (2 * q - 1) (momentEntry q)

/-- The constant row of the applied rows of slots `c + η`, with offset `d`. -/
def momentCst (W q c0 N c d : ℕ) : ℕ :=
  Nat.sub (Nat.add (constSlots W q d) (laurentWindow W q N (constSlots W q c)))
    (constSlots W q (c0 * c))

/-- The packed kernel of the odd residual rows (`602` coefficients) in slots of `168` bits. -/
def momentRowR : ℕ := nat_literal% (momentRow 168 602)

/-- The packed kernel of the even residual row (`601` coefficients). -/
def momentRowE : ℕ := nat_literal% (momentRow 168 601)

/-- The packed kernel of the pressure rows (`300` coefficients). -/
def momentRowP : ℕ := nat_literal% (momentRow 168 300)

end NavierStokes.Nonuniqueness.Determinant
