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
meta import NavierStokes.Nonuniqueness.Profile.PublishedCompensationData -- shake: keep
meta import CAS.Numerics.PackedSlots -- shake: keep
meta import CAS.Numerics.TrigTable -- shake: keep

/-!
# Trigonometric tables of the compensation vertex cover

The vertex cover of the compensation matrix has the radial nodes `ρ = i / 512` and the angular
nodes `θ = (π / 2) (j / 1024)`, `i ≤ 512`, `j ≤ 1024`. Every radial and angular basis function
of the six entries takes its value at a node from one table: the radial phase `f (π / 2) ρ` is
`2 f i π / 2048` and the angular phase `f θ` is `f j π / 2048`, so both are entries of
`trigPi 1024 24`, whose entry `k` approximates `2 ^ 24 cos (k π / 2048)` and
`2 ^ 24 sin (k π / 2048)` to within `1`.

`compensationVertexTrigTable` holds the `4096` entries in biased `32`-bit slots, the cosine of
entry `k` in slot `2 k` and its sine in slot `2 k + 1`. `compensationVertexAngularRow slot l`
packs the values of angular basis function `l` of an entry at the `1025` angular nodes into
biased `98`-bit slots, the width of the packed vertex values. The three angular bases (even
cosines, even sines and odd sines) are stored in blocks of `15` rows, one literal each;
`compensationVertexAngularRowAt τ l` selects the block by a balanced `cond` tree and the row by
one shift of its literal. Both tables are computed during elaboration from these definitions; the
certificates `Certificates.CompensationVertexTrig` and
`Certificates.CompensationVertexAngularRows0` to `2` check every stored entry against them.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Slot `i` of the stored table: the cosine (`i` even) or sine (`i` odd) of `trigPi 1024 24`
at entry `i / 2`, biased in `32` bits. -/
def compensationVertexTrigWord (i : ℕ) : ℕ :=
  encodeSlot 32 (if i % 2 = 0 then (trigPi 1024 24 (i / 2)).1 else (trigPi 1024 24 (i / 2)).2)

/-- The `4096` entries of `trigPi 1024 24` in `8192` biased `32`-bit slots. -/
def compensationVertexTrigTable : ℕ :=
  nat_literal% (packSlots 32 8192 compensationVertexTrigWord)

/-- Whether the angular basis of an entry is a sine (`1`) or a cosine (`0`). -/
def compensationVertexAngularSine : Fin 6 → ℕ := ![0, 1, 1, 0, 1, 0]

/-- The values of angular basis function `l` of an entry at the nodes `θ = j π / 2048`,
`j ≤ 1024`, read from the stored table and biased in `98`-bit slots. -/
def compensationVertexAngularRow (slot : Fin 6) (l : ℕ) : ℕ :=
  packSlots 98 1025 fun j ↦
    Nat.add
      (CAS.Numerics.slot 32
        (2 * (compensationAngularFrequencyNat slot l * j % 4096) +
          compensationVertexAngularSine slot) compensationVertexTrigTable)
      (Nat.sub (slotBias 98) (slotBias 32))

/-- The angular basis of each entry: even cosines (`A11, A22, A33`), even sines
(`A12, A23`) and odd sines (`A13`). -/
def compensationVertexAngularType : Fin 6 → ℕ := ![0, 1, 2, 0, 1, 0]

/-- Angular rows `0` to `14` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_0 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (0 + r))

/-- Angular rows `15` to `29` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_1 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (15 + r))

/-- Angular rows `30` to `44` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_2 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (30 + r))

/-- Angular rows `45` to `59` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_3 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (45 + r))

/-- Angular rows `60` to `74` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_4 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (60 + r))

/-- Angular rows `75` to `89` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_5 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (75 + r))

/-- Angular rows `90` to `104` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_6 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (90 + r))

/-- Angular rows `105` to `119` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_7 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (105 + r))

/-- Angular rows `120` to `134` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_8 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (120 + r))

/-- Angular rows `135` to `149` of the even cosines `cos (2 l θ)`. -/
def compensationVertexAngularBlockEvenCos_9 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 0 (135 + r))

/-- Angular rows `0` to `14` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_0 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (0 + r))

/-- Angular rows `15` to `29` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_1 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (15 + r))

/-- Angular rows `30` to `44` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_2 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (30 + r))

/-- Angular rows `45` to `59` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_3 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (45 + r))

/-- Angular rows `60` to `74` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_4 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (60 + r))

/-- Angular rows `75` to `89` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_5 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (75 + r))

/-- Angular rows `90` to `104` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_6 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (90 + r))

/-- Angular rows `105` to `119` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_7 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (105 + r))

/-- Angular rows `120` to `134` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_8 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (120 + r))

/-- Angular rows `135` to `149` of the even sines `sin ((2 l + 2) θ)`. -/
def compensationVertexAngularBlockEvenSin_9 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 1 (135 + r))

/-- Angular rows `0` to `14` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_0 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (0 + r))

/-- Angular rows `15` to `29` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_1 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (15 + r))

/-- Angular rows `30` to `44` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_2 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (30 + r))

/-- Angular rows `45` to `59` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_3 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (45 + r))

/-- Angular rows `60` to `74` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_4 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (60 + r))

/-- Angular rows `75` to `89` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_5 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (75 + r))

/-- Angular rows `90` to `104` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_6 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (90 + r))

/-- Angular rows `105` to `119` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_7 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (105 + r))

/-- Angular rows `120` to `134` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_8 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (120 + r))

/-- Angular rows `135` to `149` of the odd sines `sin ((2 l + 1) θ)`. -/
def compensationVertexAngularBlockOddSin_9 : ℕ :=
  nat_literal% (packSlots (98 * 1025) 15 fun r ↦ compensationVertexAngularRow 2 (135 + r))

/-- Stored block `b` of the even cosines, selected by a balanced `cond` tree. -/
def compensationVertexAngularBlockEvenCos (b : ℕ) : ℕ :=
  cond (Nat.blt b 5)
    (cond (Nat.blt b 2)
      (cond (Nat.blt b 1)
        compensationVertexAngularBlockEvenCos_0
        compensationVertexAngularBlockEvenCos_1)
      (cond (Nat.blt b 3)
        compensationVertexAngularBlockEvenCos_2
        (cond (Nat.blt b 4)
          compensationVertexAngularBlockEvenCos_3
          compensationVertexAngularBlockEvenCos_4)))
    (cond (Nat.blt b 7)
      (cond (Nat.blt b 6)
        compensationVertexAngularBlockEvenCos_5
        compensationVertexAngularBlockEvenCos_6)
      (cond (Nat.blt b 8)
        compensationVertexAngularBlockEvenCos_7
        (cond (Nat.blt b 9)
          compensationVertexAngularBlockEvenCos_8
          compensationVertexAngularBlockEvenCos_9)))

/-- Stored block `b` of the even sines, selected by a balanced `cond` tree. -/
def compensationVertexAngularBlockEvenSin (b : ℕ) : ℕ :=
  cond (Nat.blt b 5)
    (cond (Nat.blt b 2)
      (cond (Nat.blt b 1)
        compensationVertexAngularBlockEvenSin_0
        compensationVertexAngularBlockEvenSin_1)
      (cond (Nat.blt b 3)
        compensationVertexAngularBlockEvenSin_2
        (cond (Nat.blt b 4)
          compensationVertexAngularBlockEvenSin_3
          compensationVertexAngularBlockEvenSin_4)))
    (cond (Nat.blt b 7)
      (cond (Nat.blt b 6)
        compensationVertexAngularBlockEvenSin_5
        compensationVertexAngularBlockEvenSin_6)
      (cond (Nat.blt b 8)
        compensationVertexAngularBlockEvenSin_7
        (cond (Nat.blt b 9)
          compensationVertexAngularBlockEvenSin_8
          compensationVertexAngularBlockEvenSin_9)))

/-- Stored block `b` of the odd sines, selected by a balanced `cond` tree. -/
def compensationVertexAngularBlockOddSin (b : ℕ) : ℕ :=
  cond (Nat.blt b 5)
    (cond (Nat.blt b 2)
      (cond (Nat.blt b 1)
        compensationVertexAngularBlockOddSin_0
        compensationVertexAngularBlockOddSin_1)
      (cond (Nat.blt b 3)
        compensationVertexAngularBlockOddSin_2
        (cond (Nat.blt b 4)
          compensationVertexAngularBlockOddSin_3
          compensationVertexAngularBlockOddSin_4)))
    (cond (Nat.blt b 7)
      (cond (Nat.blt b 6)
        compensationVertexAngularBlockOddSin_5
        compensationVertexAngularBlockOddSin_6)
      (cond (Nat.blt b 8)
        compensationVertexAngularBlockOddSin_7
        (cond (Nat.blt b 9)
          compensationVertexAngularBlockOddSin_8
          compensationVertexAngularBlockOddSin_9)))

/-- Stored block `b` of basis `τ` (even cosines, even sines, odd sines). -/
def compensationVertexAngularBlock (τ b : ℕ) : ℕ :=
  cond (Nat.blt τ 1)
    (compensationVertexAngularBlockEvenCos b)
    (cond (Nat.blt τ 2)
      (compensationVertexAngularBlockEvenSin b)
      (compensationVertexAngularBlockOddSin b))

/-- Stored angular row `l` of basis `τ`, from its block of `15` rows. -/
def compensationVertexAngularRowAt (τ l : ℕ) : ℕ :=
  CAS.Numerics.slot (98 * 1025) (l % 15)
    (compensationVertexAngularBlock τ (l / 15))

end NavierStokes.SpectralProfile
