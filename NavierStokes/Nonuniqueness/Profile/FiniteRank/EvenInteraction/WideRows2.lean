/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionStored
public import CAS.Numerics.NatLiteral

-- Compiled producers used by nat_literal% while elaborating these stored tables.
meta import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionStored -- shake: keep

/-!
# Wide data rows of the stored even fields 10 to 14

The radial, polar and swirl rows of `storedWideRow` on the grid `2^36`, in slots of 127 bits, by
chunks of 32 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Rows `0` to `31` of array `0` of field `10`. -/
def wideChunk10_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 0)

/-- Rows `32` to `63` of array `0` of field `10`. -/
def wideChunk10_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 1)

/-- Rows `64` to `95` of array `0` of field `10`. -/
def wideChunk10_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 2)

/-- Rows `96` to `127` of array `0` of field `10`. -/
def wideChunk10_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 3)

/-- Rows `128` to `159` of array `0` of field `10`. -/
def wideChunk10_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 4)

/-- Rows `160` to `191` of array `0` of field `10`. -/
def wideChunk10_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 5)

/-- Rows `192` to `223` of array `0` of field `10`. -/
def wideChunk10_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 6)

/-- Rows `224` to `255` of array `0` of field `10`. -/
def wideChunk10_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 7)

/-- Rows `256` to `287` of array `0` of field `10`. -/
def wideChunk10_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 8)

/-- Rows `288` to `319` of array `0` of field `10`. -/
def wideChunk10_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 0 9)

/-- Rows `0` to `31` of array `1` of field `10`. -/
def wideChunk10_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 0)

/-- Rows `32` to `63` of array `1` of field `10`. -/
def wideChunk10_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 1)

/-- Rows `64` to `95` of array `1` of field `10`. -/
def wideChunk10_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 2)

/-- Rows `96` to `127` of array `1` of field `10`. -/
def wideChunk10_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 3)

/-- Rows `128` to `159` of array `1` of field `10`. -/
def wideChunk10_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 4)

/-- Rows `160` to `191` of array `1` of field `10`. -/
def wideChunk10_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 5)

/-- Rows `192` to `223` of array `1` of field `10`. -/
def wideChunk10_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 6)

/-- Rows `224` to `255` of array `1` of field `10`. -/
def wideChunk10_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 7)

/-- Rows `256` to `287` of array `1` of field `10`. -/
def wideChunk10_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 8)

/-- Rows `288` to `319` of array `1` of field `10`. -/
def wideChunk10_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 1 9)

/-- Rows `0` to `31` of array `2` of field `10`. -/
def wideChunk10_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 0)

/-- Rows `32` to `63` of array `2` of field `10`. -/
def wideChunk10_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 1)

/-- Rows `64` to `95` of array `2` of field `10`. -/
def wideChunk10_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 2)

/-- Rows `96` to `127` of array `2` of field `10`. -/
def wideChunk10_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 3)

/-- Rows `128` to `159` of array `2` of field `10`. -/
def wideChunk10_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 4)

/-- Rows `160` to `191` of array `2` of field `10`. -/
def wideChunk10_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 5)

/-- Rows `192` to `223` of array `2` of field `10`. -/
def wideChunk10_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 6)

/-- Rows `224` to `255` of array `2` of field `10`. -/
def wideChunk10_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 7)

/-- Rows `256` to `287` of array `2` of field `10`. -/
def wideChunk10_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 8)

/-- Rows `288` to `319` of array `2` of field `10`. -/
def wideChunk10_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables10 2 9)

/-- The chunks of the arrays of field `10`. -/
def wideChunks10 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk10_0_0, wideChunk10_0_1, wideChunk10_0_2, wideChunk10_0_3, wideChunk10_0_4,
    wideChunk10_0_5, wideChunk10_0_6, wideChunk10_0_7, wideChunk10_0_8, wideChunk10_0_9]
    (cond (Nat.beq A 1)
    [wideChunk10_1_0, wideChunk10_1_1, wideChunk10_1_2, wideChunk10_1_3, wideChunk10_1_4,
    wideChunk10_1_5, wideChunk10_1_6, wideChunk10_1_7, wideChunk10_1_8, wideChunk10_1_9]
    [wideChunk10_2_0, wideChunk10_2_1, wideChunk10_2_2, wideChunk10_2_3, wideChunk10_2_4,
    wideChunk10_2_5, wideChunk10_2_6, wideChunk10_2_7, wideChunk10_2_8, wideChunk10_2_9])

/-- Rows `0` to `31` of array `0` of field `11`. -/
def wideChunk11_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 0)

/-- Rows `32` to `63` of array `0` of field `11`. -/
def wideChunk11_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 1)

/-- Rows `64` to `95` of array `0` of field `11`. -/
def wideChunk11_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 2)

/-- Rows `96` to `127` of array `0` of field `11`. -/
def wideChunk11_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 3)

/-- Rows `128` to `159` of array `0` of field `11`. -/
def wideChunk11_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 4)

/-- Rows `160` to `191` of array `0` of field `11`. -/
def wideChunk11_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 5)

/-- Rows `192` to `223` of array `0` of field `11`. -/
def wideChunk11_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 6)

/-- Rows `224` to `255` of array `0` of field `11`. -/
def wideChunk11_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 7)

/-- Rows `256` to `287` of array `0` of field `11`. -/
def wideChunk11_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 8)

/-- Rows `288` to `319` of array `0` of field `11`. -/
def wideChunk11_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 0 9)

/-- Rows `0` to `31` of array `1` of field `11`. -/
def wideChunk11_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 0)

/-- Rows `32` to `63` of array `1` of field `11`. -/
def wideChunk11_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 1)

/-- Rows `64` to `95` of array `1` of field `11`. -/
def wideChunk11_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 2)

/-- Rows `96` to `127` of array `1` of field `11`. -/
def wideChunk11_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 3)

/-- Rows `128` to `159` of array `1` of field `11`. -/
def wideChunk11_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 4)

/-- Rows `160` to `191` of array `1` of field `11`. -/
def wideChunk11_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 5)

/-- Rows `192` to `223` of array `1` of field `11`. -/
def wideChunk11_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 6)

/-- Rows `224` to `255` of array `1` of field `11`. -/
def wideChunk11_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 7)

/-- Rows `256` to `287` of array `1` of field `11`. -/
def wideChunk11_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 8)

/-- Rows `288` to `319` of array `1` of field `11`. -/
def wideChunk11_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 1 9)

/-- Rows `0` to `31` of array `2` of field `11`. -/
def wideChunk11_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 0)

/-- Rows `32` to `63` of array `2` of field `11`. -/
def wideChunk11_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 1)

/-- Rows `64` to `95` of array `2` of field `11`. -/
def wideChunk11_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 2)

/-- Rows `96` to `127` of array `2` of field `11`. -/
def wideChunk11_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 3)

/-- Rows `128` to `159` of array `2` of field `11`. -/
def wideChunk11_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 4)

/-- Rows `160` to `191` of array `2` of field `11`. -/
def wideChunk11_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 5)

/-- Rows `192` to `223` of array `2` of field `11`. -/
def wideChunk11_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 6)

/-- Rows `224` to `255` of array `2` of field `11`. -/
def wideChunk11_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 7)

/-- Rows `256` to `287` of array `2` of field `11`. -/
def wideChunk11_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 8)

/-- Rows `288` to `319` of array `2` of field `11`. -/
def wideChunk11_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables11 2 9)

/-- The chunks of the arrays of field `11`. -/
def wideChunks11 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk11_0_0, wideChunk11_0_1, wideChunk11_0_2, wideChunk11_0_3, wideChunk11_0_4,
    wideChunk11_0_5, wideChunk11_0_6, wideChunk11_0_7, wideChunk11_0_8, wideChunk11_0_9]
    (cond (Nat.beq A 1)
    [wideChunk11_1_0, wideChunk11_1_1, wideChunk11_1_2, wideChunk11_1_3, wideChunk11_1_4,
    wideChunk11_1_5, wideChunk11_1_6, wideChunk11_1_7, wideChunk11_1_8, wideChunk11_1_9]
    [wideChunk11_2_0, wideChunk11_2_1, wideChunk11_2_2, wideChunk11_2_3, wideChunk11_2_4,
    wideChunk11_2_5, wideChunk11_2_6, wideChunk11_2_7, wideChunk11_2_8, wideChunk11_2_9])

/-- Rows `0` to `31` of array `0` of field `12`. -/
def wideChunk12_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 0)

/-- Rows `32` to `63` of array `0` of field `12`. -/
def wideChunk12_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 1)

/-- Rows `64` to `95` of array `0` of field `12`. -/
def wideChunk12_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 2)

/-- Rows `96` to `127` of array `0` of field `12`. -/
def wideChunk12_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 3)

/-- Rows `128` to `159` of array `0` of field `12`. -/
def wideChunk12_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 4)

/-- Rows `160` to `191` of array `0` of field `12`. -/
def wideChunk12_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 5)

/-- Rows `192` to `223` of array `0` of field `12`. -/
def wideChunk12_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 6)

/-- Rows `224` to `255` of array `0` of field `12`. -/
def wideChunk12_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 7)

/-- Rows `256` to `287` of array `0` of field `12`. -/
def wideChunk12_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 8)

/-- Rows `288` to `319` of array `0` of field `12`. -/
def wideChunk12_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 0 9)

/-- Rows `0` to `31` of array `1` of field `12`. -/
def wideChunk12_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 0)

/-- Rows `32` to `63` of array `1` of field `12`. -/
def wideChunk12_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 1)

/-- Rows `64` to `95` of array `1` of field `12`. -/
def wideChunk12_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 2)

/-- Rows `96` to `127` of array `1` of field `12`. -/
def wideChunk12_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 3)

/-- Rows `128` to `159` of array `1` of field `12`. -/
def wideChunk12_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 4)

/-- Rows `160` to `191` of array `1` of field `12`. -/
def wideChunk12_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 5)

/-- Rows `192` to `223` of array `1` of field `12`. -/
def wideChunk12_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 6)

/-- Rows `224` to `255` of array `1` of field `12`. -/
def wideChunk12_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 7)

/-- Rows `256` to `287` of array `1` of field `12`. -/
def wideChunk12_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 8)

/-- Rows `288` to `319` of array `1` of field `12`. -/
def wideChunk12_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 1 9)

/-- Rows `0` to `31` of array `2` of field `12`. -/
def wideChunk12_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 0)

/-- Rows `32` to `63` of array `2` of field `12`. -/
def wideChunk12_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 1)

/-- Rows `64` to `95` of array `2` of field `12`. -/
def wideChunk12_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 2)

/-- Rows `96` to `127` of array `2` of field `12`. -/
def wideChunk12_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 3)

/-- Rows `128` to `159` of array `2` of field `12`. -/
def wideChunk12_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 4)

/-- Rows `160` to `191` of array `2` of field `12`. -/
def wideChunk12_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 5)

/-- Rows `192` to `223` of array `2` of field `12`. -/
def wideChunk12_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 6)

/-- Rows `224` to `255` of array `2` of field `12`. -/
def wideChunk12_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 7)

/-- Rows `256` to `287` of array `2` of field `12`. -/
def wideChunk12_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 8)

/-- Rows `288` to `319` of array `2` of field `12`. -/
def wideChunk12_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables12 2 9)

/-- The chunks of the arrays of field `12`. -/
def wideChunks12 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk12_0_0, wideChunk12_0_1, wideChunk12_0_2, wideChunk12_0_3, wideChunk12_0_4,
    wideChunk12_0_5, wideChunk12_0_6, wideChunk12_0_7, wideChunk12_0_8, wideChunk12_0_9]
    (cond (Nat.beq A 1)
    [wideChunk12_1_0, wideChunk12_1_1, wideChunk12_1_2, wideChunk12_1_3, wideChunk12_1_4,
    wideChunk12_1_5, wideChunk12_1_6, wideChunk12_1_7, wideChunk12_1_8, wideChunk12_1_9]
    [wideChunk12_2_0, wideChunk12_2_1, wideChunk12_2_2, wideChunk12_2_3, wideChunk12_2_4,
    wideChunk12_2_5, wideChunk12_2_6, wideChunk12_2_7, wideChunk12_2_8, wideChunk12_2_9])

/-- Rows `0` to `31` of array `0` of field `13`. -/
def wideChunk13_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 0)

/-- Rows `32` to `63` of array `0` of field `13`. -/
def wideChunk13_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 1)

/-- Rows `64` to `95` of array `0` of field `13`. -/
def wideChunk13_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 2)

/-- Rows `96` to `127` of array `0` of field `13`. -/
def wideChunk13_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 3)

/-- Rows `128` to `159` of array `0` of field `13`. -/
def wideChunk13_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 4)

/-- Rows `160` to `191` of array `0` of field `13`. -/
def wideChunk13_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 5)

/-- Rows `192` to `223` of array `0` of field `13`. -/
def wideChunk13_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 6)

/-- Rows `224` to `255` of array `0` of field `13`. -/
def wideChunk13_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 7)

/-- Rows `256` to `287` of array `0` of field `13`. -/
def wideChunk13_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 8)

/-- Rows `288` to `319` of array `0` of field `13`. -/
def wideChunk13_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 0 9)

/-- Rows `0` to `31` of array `1` of field `13`. -/
def wideChunk13_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 0)

/-- Rows `32` to `63` of array `1` of field `13`. -/
def wideChunk13_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 1)

/-- Rows `64` to `95` of array `1` of field `13`. -/
def wideChunk13_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 2)

/-- Rows `96` to `127` of array `1` of field `13`. -/
def wideChunk13_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 3)

/-- Rows `128` to `159` of array `1` of field `13`. -/
def wideChunk13_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 4)

/-- Rows `160` to `191` of array `1` of field `13`. -/
def wideChunk13_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 5)

/-- Rows `192` to `223` of array `1` of field `13`. -/
def wideChunk13_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 6)

/-- Rows `224` to `255` of array `1` of field `13`. -/
def wideChunk13_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 7)

/-- Rows `256` to `287` of array `1` of field `13`. -/
def wideChunk13_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 8)

/-- Rows `288` to `319` of array `1` of field `13`. -/
def wideChunk13_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 1 9)

/-- Rows `0` to `31` of array `2` of field `13`. -/
def wideChunk13_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 0)

/-- Rows `32` to `63` of array `2` of field `13`. -/
def wideChunk13_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 1)

/-- Rows `64` to `95` of array `2` of field `13`. -/
def wideChunk13_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 2)

/-- Rows `96` to `127` of array `2` of field `13`. -/
def wideChunk13_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 3)

/-- Rows `128` to `159` of array `2` of field `13`. -/
def wideChunk13_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 4)

/-- Rows `160` to `191` of array `2` of field `13`. -/
def wideChunk13_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 5)

/-- Rows `192` to `223` of array `2` of field `13`. -/
def wideChunk13_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 6)

/-- Rows `224` to `255` of array `2` of field `13`. -/
def wideChunk13_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 7)

/-- Rows `256` to `287` of array `2` of field `13`. -/
def wideChunk13_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 8)

/-- Rows `288` to `319` of array `2` of field `13`. -/
def wideChunk13_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables13 2 9)

/-- The chunks of the arrays of field `13`. -/
def wideChunks13 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk13_0_0, wideChunk13_0_1, wideChunk13_0_2, wideChunk13_0_3, wideChunk13_0_4,
    wideChunk13_0_5, wideChunk13_0_6, wideChunk13_0_7, wideChunk13_0_8, wideChunk13_0_9]
    (cond (Nat.beq A 1)
    [wideChunk13_1_0, wideChunk13_1_1, wideChunk13_1_2, wideChunk13_1_3, wideChunk13_1_4,
    wideChunk13_1_5, wideChunk13_1_6, wideChunk13_1_7, wideChunk13_1_8, wideChunk13_1_9]
    [wideChunk13_2_0, wideChunk13_2_1, wideChunk13_2_2, wideChunk13_2_3, wideChunk13_2_4,
    wideChunk13_2_5, wideChunk13_2_6, wideChunk13_2_7, wideChunk13_2_8, wideChunk13_2_9])

/-- Rows `0` to `31` of array `0` of field `14`. -/
def wideChunk14_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 0)

/-- Rows `32` to `63` of array `0` of field `14`. -/
def wideChunk14_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 1)

/-- Rows `64` to `95` of array `0` of field `14`. -/
def wideChunk14_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 2)

/-- Rows `96` to `127` of array `0` of field `14`. -/
def wideChunk14_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 3)

/-- Rows `128` to `159` of array `0` of field `14`. -/
def wideChunk14_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 4)

/-- Rows `160` to `191` of array `0` of field `14`. -/
def wideChunk14_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 5)

/-- Rows `192` to `223` of array `0` of field `14`. -/
def wideChunk14_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 6)

/-- Rows `224` to `255` of array `0` of field `14`. -/
def wideChunk14_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 7)

/-- Rows `256` to `287` of array `0` of field `14`. -/
def wideChunk14_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 8)

/-- Rows `288` to `319` of array `0` of field `14`. -/
def wideChunk14_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 0 9)

/-- Rows `0` to `31` of array `1` of field `14`. -/
def wideChunk14_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 0)

/-- Rows `32` to `63` of array `1` of field `14`. -/
def wideChunk14_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 1)

/-- Rows `64` to `95` of array `1` of field `14`. -/
def wideChunk14_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 2)

/-- Rows `96` to `127` of array `1` of field `14`. -/
def wideChunk14_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 3)

/-- Rows `128` to `159` of array `1` of field `14`. -/
def wideChunk14_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 4)

/-- Rows `160` to `191` of array `1` of field `14`. -/
def wideChunk14_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 5)

/-- Rows `192` to `223` of array `1` of field `14`. -/
def wideChunk14_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 6)

/-- Rows `224` to `255` of array `1` of field `14`. -/
def wideChunk14_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 7)

/-- Rows `256` to `287` of array `1` of field `14`. -/
def wideChunk14_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 8)

/-- Rows `288` to `319` of array `1` of field `14`. -/
def wideChunk14_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 1 9)

/-- Rows `0` to `31` of array `2` of field `14`. -/
def wideChunk14_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 0)

/-- Rows `32` to `63` of array `2` of field `14`. -/
def wideChunk14_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 1)

/-- Rows `64` to `95` of array `2` of field `14`. -/
def wideChunk14_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 2)

/-- Rows `96` to `127` of array `2` of field `14`. -/
def wideChunk14_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 3)

/-- Rows `128` to `159` of array `2` of field `14`. -/
def wideChunk14_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 4)

/-- Rows `160` to `191` of array `2` of field `14`. -/
def wideChunk14_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 5)

/-- Rows `192` to `223` of array `2` of field `14`. -/
def wideChunk14_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 6)

/-- Rows `224` to `255` of array `2` of field `14`. -/
def wideChunk14_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 7)

/-- Rows `256` to `287` of array `2` of field `14`. -/
def wideChunk14_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 8)

/-- Rows `288` to `319` of array `2` of field `14`. -/
def wideChunk14_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables14 2 9)

/-- The chunks of the arrays of field `14`. -/
def wideChunks14 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk14_0_0, wideChunk14_0_1, wideChunk14_0_2, wideChunk14_0_3, wideChunk14_0_4,
    wideChunk14_0_5, wideChunk14_0_6, wideChunk14_0_7, wideChunk14_0_8, wideChunk14_0_9]
    (cond (Nat.beq A 1)
    [wideChunk14_1_0, wideChunk14_1_1, wideChunk14_1_2, wideChunk14_1_3, wideChunk14_1_4,
    wideChunk14_1_5, wideChunk14_1_6, wideChunk14_1_7, wideChunk14_1_8, wideChunk14_1_9]
    [wideChunk14_2_0, wideChunk14_2_1, wideChunk14_2_2, wideChunk14_2_3, wideChunk14_2_4,
    wideChunk14_2_5, wideChunk14_2_6, wideChunk14_2_7, wideChunk14_2_8, wideChunk14_2_9])

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
