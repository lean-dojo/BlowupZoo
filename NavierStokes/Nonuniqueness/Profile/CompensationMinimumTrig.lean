/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData
public import CAS.Numerics.PackedSlots
public import CAS.Numerics.TrigTable
public meta import CAS.Numerics.NatLiteral
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import CAS.Numerics.PackedSlots -- shake: keep
meta import CAS.Numerics.TrigTable -- shake: keep

/-!
# The cosine table of the compensation lower bound

The lower bound of the compensation matrix evaluates its entries on the fine grid of spacing
`π / 4096`. Every radial and angular basis function takes its value at a node from one table:
`compensationMinimumCosTable` holds `trigPi 2048 28`, the integers within `1` of
`2 ^ 28 cos (k π / 4096)`, for `k < 8192` in biased `32`-bit slots, and the sine of `k π / 4096`
is the cosine at the index `k + 6144` (`compensationMinimumTrigWord`).

`compensationMinimumAngularRow slot l` packs the values of angular basis function `l` of an entry
at the `2051` angular nodes `θ = (κ - 1) π / 4096`, `κ ≤ 2050`, into biased `116`-bit slots, the
width of the packed values. The node `κ = 0` lies one step below `0` and `κ = 2050` one step above
`π / 2`, for the second differences at the ends. The table is computed during elaboration from its
definition; `Certificates.CompensationMinimumTrig0` and `1` check every entry against
`trigPi 2048 28`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Slot `k` of the table: the cosine of `trigPi 2048 28` at entry `k`, biased in `32` bits. -/
def compensationMinimumCosWord (k : ℕ) : ℕ := encodeSlot 32 (trigPi 2048 28 k).1

/-- The cosines of `trigPi 2048 28` at the entries `k < 8192` in biased `32`-bit slots. -/
def compensationMinimumCosTable : ℕ :=
  nat_literal% (packSlots 32 8192 compensationMinimumCosWord)

/-- The biased `32`-bit value of `cos (k π / 4096)` (`sine = 0`) or `sin (k π / 4096)`
(`sine = 1`): the sine is the cosine a quarter period earlier, at the index `k + 6144`. -/
def compensationMinimumTrigWord (sine k : ℕ) : ℕ :=
  slot 32 (Nat.mod (Nat.add k (Nat.mul 6144 sine)) 8192) compensationMinimumCosTable

/-- Whether the angular basis of an entry is a sine (`1`) or a cosine (`0`). -/
def compensationMinimumAngularSine : Fin 6 → ℕ := ![0, 1, 1, 0, 1, 0]

/-- The values of angular basis function `l` of an entry at the nodes `θ = (κ - 1) π / 4096`,
`κ ≤ 2050`, read from the table and biased in `116`-bit slots. The phase index
`f (κ + 8191)` is `f (κ - 1)` modulo `8192`. -/
def compensationMinimumAngularRow (slot : Fin 6) (l : ℕ) : ℕ :=
  packSlots 116 2051 fun κ ↦
    Nat.add
      (compensationMinimumTrigWord (compensationMinimumAngularSine slot)
        (Nat.mul (compensationAngularFrequencyNat slot l) (Nat.add κ 8191)))
      (Nat.sub (slotBias 116) (slotBias 32))

end NavierStokes.SpectralProfile
