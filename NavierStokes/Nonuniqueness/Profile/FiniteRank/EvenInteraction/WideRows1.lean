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
# Wide data rows of the stored even fields 5 to 9

The radial, polar and swirl rows of `storedWideRow` on the grid `2^36`, in slots of 127 bits, by
chunks of 32 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Rows `0` to `31` of array `0` of field `5`. -/
def wideChunk05_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 0)

/-- Rows `32` to `63` of array `0` of field `5`. -/
def wideChunk05_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 1)

/-- Rows `64` to `95` of array `0` of field `5`. -/
def wideChunk05_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 2)

/-- Rows `96` to `127` of array `0` of field `5`. -/
def wideChunk05_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 3)

/-- Rows `128` to `159` of array `0` of field `5`. -/
def wideChunk05_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 4)

/-- Rows `160` to `191` of array `0` of field `5`. -/
def wideChunk05_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 5)

/-- Rows `192` to `223` of array `0` of field `5`. -/
def wideChunk05_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 6)

/-- Rows `224` to `255` of array `0` of field `5`. -/
def wideChunk05_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 7)

/-- Rows `256` to `287` of array `0` of field `5`. -/
def wideChunk05_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 8)

/-- Rows `288` to `319` of array `0` of field `5`. -/
def wideChunk05_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 0 9)

/-- Rows `0` to `31` of array `1` of field `5`. -/
def wideChunk05_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 0)

/-- Rows `32` to `63` of array `1` of field `5`. -/
def wideChunk05_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 1)

/-- Rows `64` to `95` of array `1` of field `5`. -/
def wideChunk05_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 2)

/-- Rows `96` to `127` of array `1` of field `5`. -/
def wideChunk05_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 3)

/-- Rows `128` to `159` of array `1` of field `5`. -/
def wideChunk05_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 4)

/-- Rows `160` to `191` of array `1` of field `5`. -/
def wideChunk05_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 5)

/-- Rows `192` to `223` of array `1` of field `5`. -/
def wideChunk05_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 6)

/-- Rows `224` to `255` of array `1` of field `5`. -/
def wideChunk05_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 7)

/-- Rows `256` to `287` of array `1` of field `5`. -/
def wideChunk05_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 8)

/-- Rows `288` to `319` of array `1` of field `5`. -/
def wideChunk05_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 1 9)

/-- Rows `0` to `31` of array `2` of field `5`. -/
def wideChunk05_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 0)

/-- Rows `32` to `63` of array `2` of field `5`. -/
def wideChunk05_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 1)

/-- Rows `64` to `95` of array `2` of field `5`. -/
def wideChunk05_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 2)

/-- Rows `96` to `127` of array `2` of field `5`. -/
def wideChunk05_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 3)

/-- Rows `128` to `159` of array `2` of field `5`. -/
def wideChunk05_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 4)

/-- Rows `160` to `191` of array `2` of field `5`. -/
def wideChunk05_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 5)

/-- Rows `192` to `223` of array `2` of field `5`. -/
def wideChunk05_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 6)

/-- Rows `224` to `255` of array `2` of field `5`. -/
def wideChunk05_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 7)

/-- Rows `256` to `287` of array `2` of field `5`. -/
def wideChunk05_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 8)

/-- Rows `288` to `319` of array `2` of field `5`. -/
def wideChunk05_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables05 2 9)

/-- The chunks of the arrays of field `5`. -/
def wideChunks05 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk05_0_0, wideChunk05_0_1, wideChunk05_0_2, wideChunk05_0_3, wideChunk05_0_4,
    wideChunk05_0_5, wideChunk05_0_6, wideChunk05_0_7, wideChunk05_0_8, wideChunk05_0_9]
    (cond (Nat.beq A 1)
    [wideChunk05_1_0, wideChunk05_1_1, wideChunk05_1_2, wideChunk05_1_3, wideChunk05_1_4,
    wideChunk05_1_5, wideChunk05_1_6, wideChunk05_1_7, wideChunk05_1_8, wideChunk05_1_9]
    [wideChunk05_2_0, wideChunk05_2_1, wideChunk05_2_2, wideChunk05_2_3, wideChunk05_2_4,
    wideChunk05_2_5, wideChunk05_2_6, wideChunk05_2_7, wideChunk05_2_8, wideChunk05_2_9])

/-- Rows `0` to `31` of array `0` of field `6`. -/
def wideChunk06_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 0)

/-- Rows `32` to `63` of array `0` of field `6`. -/
def wideChunk06_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 1)

/-- Rows `64` to `95` of array `0` of field `6`. -/
def wideChunk06_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 2)

/-- Rows `96` to `127` of array `0` of field `6`. -/
def wideChunk06_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 3)

/-- Rows `128` to `159` of array `0` of field `6`. -/
def wideChunk06_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 4)

/-- Rows `160` to `191` of array `0` of field `6`. -/
def wideChunk06_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 5)

/-- Rows `192` to `223` of array `0` of field `6`. -/
def wideChunk06_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 6)

/-- Rows `224` to `255` of array `0` of field `6`. -/
def wideChunk06_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 7)

/-- Rows `256` to `287` of array `0` of field `6`. -/
def wideChunk06_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 8)

/-- Rows `288` to `319` of array `0` of field `6`. -/
def wideChunk06_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 0 9)

/-- Rows `0` to `31` of array `1` of field `6`. -/
def wideChunk06_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 0)

/-- Rows `32` to `63` of array `1` of field `6`. -/
def wideChunk06_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 1)

/-- Rows `64` to `95` of array `1` of field `6`. -/
def wideChunk06_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 2)

/-- Rows `96` to `127` of array `1` of field `6`. -/
def wideChunk06_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 3)

/-- Rows `128` to `159` of array `1` of field `6`. -/
def wideChunk06_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 4)

/-- Rows `160` to `191` of array `1` of field `6`. -/
def wideChunk06_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 5)

/-- Rows `192` to `223` of array `1` of field `6`. -/
def wideChunk06_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 6)

/-- Rows `224` to `255` of array `1` of field `6`. -/
def wideChunk06_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 7)

/-- Rows `256` to `287` of array `1` of field `6`. -/
def wideChunk06_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 8)

/-- Rows `288` to `319` of array `1` of field `6`. -/
def wideChunk06_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 1 9)

/-- Rows `0` to `31` of array `2` of field `6`. -/
def wideChunk06_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 0)

/-- Rows `32` to `63` of array `2` of field `6`. -/
def wideChunk06_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 1)

/-- Rows `64` to `95` of array `2` of field `6`. -/
def wideChunk06_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 2)

/-- Rows `96` to `127` of array `2` of field `6`. -/
def wideChunk06_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 3)

/-- Rows `128` to `159` of array `2` of field `6`. -/
def wideChunk06_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 4)

/-- Rows `160` to `191` of array `2` of field `6`. -/
def wideChunk06_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 5)

/-- Rows `192` to `223` of array `2` of field `6`. -/
def wideChunk06_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 6)

/-- Rows `224` to `255` of array `2` of field `6`. -/
def wideChunk06_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 7)

/-- Rows `256` to `287` of array `2` of field `6`. -/
def wideChunk06_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 8)

/-- Rows `288` to `319` of array `2` of field `6`. -/
def wideChunk06_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables06 2 9)

/-- The chunks of the arrays of field `6`. -/
def wideChunks06 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk06_0_0, wideChunk06_0_1, wideChunk06_0_2, wideChunk06_0_3, wideChunk06_0_4,
    wideChunk06_0_5, wideChunk06_0_6, wideChunk06_0_7, wideChunk06_0_8, wideChunk06_0_9]
    (cond (Nat.beq A 1)
    [wideChunk06_1_0, wideChunk06_1_1, wideChunk06_1_2, wideChunk06_1_3, wideChunk06_1_4,
    wideChunk06_1_5, wideChunk06_1_6, wideChunk06_1_7, wideChunk06_1_8, wideChunk06_1_9]
    [wideChunk06_2_0, wideChunk06_2_1, wideChunk06_2_2, wideChunk06_2_3, wideChunk06_2_4,
    wideChunk06_2_5, wideChunk06_2_6, wideChunk06_2_7, wideChunk06_2_8, wideChunk06_2_9])

/-- Rows `0` to `31` of array `0` of field `7`. -/
def wideChunk07_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 0)

/-- Rows `32` to `63` of array `0` of field `7`. -/
def wideChunk07_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 1)

/-- Rows `64` to `95` of array `0` of field `7`. -/
def wideChunk07_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 2)

/-- Rows `96` to `127` of array `0` of field `7`. -/
def wideChunk07_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 3)

/-- Rows `128` to `159` of array `0` of field `7`. -/
def wideChunk07_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 4)

/-- Rows `160` to `191` of array `0` of field `7`. -/
def wideChunk07_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 5)

/-- Rows `192` to `223` of array `0` of field `7`. -/
def wideChunk07_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 6)

/-- Rows `224` to `255` of array `0` of field `7`. -/
def wideChunk07_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 7)

/-- Rows `256` to `287` of array `0` of field `7`. -/
def wideChunk07_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 8)

/-- Rows `288` to `319` of array `0` of field `7`. -/
def wideChunk07_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 0 9)

/-- Rows `0` to `31` of array `1` of field `7`. -/
def wideChunk07_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 0)

/-- Rows `32` to `63` of array `1` of field `7`. -/
def wideChunk07_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 1)

/-- Rows `64` to `95` of array `1` of field `7`. -/
def wideChunk07_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 2)

/-- Rows `96` to `127` of array `1` of field `7`. -/
def wideChunk07_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 3)

/-- Rows `128` to `159` of array `1` of field `7`. -/
def wideChunk07_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 4)

/-- Rows `160` to `191` of array `1` of field `7`. -/
def wideChunk07_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 5)

/-- Rows `192` to `223` of array `1` of field `7`. -/
def wideChunk07_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 6)

/-- Rows `224` to `255` of array `1` of field `7`. -/
def wideChunk07_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 7)

/-- Rows `256` to `287` of array `1` of field `7`. -/
def wideChunk07_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 8)

/-- Rows `288` to `319` of array `1` of field `7`. -/
def wideChunk07_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 1 9)

/-- Rows `0` to `31` of array `2` of field `7`. -/
def wideChunk07_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 0)

/-- Rows `32` to `63` of array `2` of field `7`. -/
def wideChunk07_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 1)

/-- Rows `64` to `95` of array `2` of field `7`. -/
def wideChunk07_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 2)

/-- Rows `96` to `127` of array `2` of field `7`. -/
def wideChunk07_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 3)

/-- Rows `128` to `159` of array `2` of field `7`. -/
def wideChunk07_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 4)

/-- Rows `160` to `191` of array `2` of field `7`. -/
def wideChunk07_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 5)

/-- Rows `192` to `223` of array `2` of field `7`. -/
def wideChunk07_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 6)

/-- Rows `224` to `255` of array `2` of field `7`. -/
def wideChunk07_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 7)

/-- Rows `256` to `287` of array `2` of field `7`. -/
def wideChunk07_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 8)

/-- Rows `288` to `319` of array `2` of field `7`. -/
def wideChunk07_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables07 2 9)

/-- The chunks of the arrays of field `7`. -/
def wideChunks07 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk07_0_0, wideChunk07_0_1, wideChunk07_0_2, wideChunk07_0_3, wideChunk07_0_4,
    wideChunk07_0_5, wideChunk07_0_6, wideChunk07_0_7, wideChunk07_0_8, wideChunk07_0_9]
    (cond (Nat.beq A 1)
    [wideChunk07_1_0, wideChunk07_1_1, wideChunk07_1_2, wideChunk07_1_3, wideChunk07_1_4,
    wideChunk07_1_5, wideChunk07_1_6, wideChunk07_1_7, wideChunk07_1_8, wideChunk07_1_9]
    [wideChunk07_2_0, wideChunk07_2_1, wideChunk07_2_2, wideChunk07_2_3, wideChunk07_2_4,
    wideChunk07_2_5, wideChunk07_2_6, wideChunk07_2_7, wideChunk07_2_8, wideChunk07_2_9])

/-- Rows `0` to `31` of array `0` of field `8`. -/
def wideChunk08_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 0)

/-- Rows `32` to `63` of array `0` of field `8`. -/
def wideChunk08_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 1)

/-- Rows `64` to `95` of array `0` of field `8`. -/
def wideChunk08_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 2)

/-- Rows `96` to `127` of array `0` of field `8`. -/
def wideChunk08_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 3)

/-- Rows `128` to `159` of array `0` of field `8`. -/
def wideChunk08_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 4)

/-- Rows `160` to `191` of array `0` of field `8`. -/
def wideChunk08_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 5)

/-- Rows `192` to `223` of array `0` of field `8`. -/
def wideChunk08_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 6)

/-- Rows `224` to `255` of array `0` of field `8`. -/
def wideChunk08_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 7)

/-- Rows `256` to `287` of array `0` of field `8`. -/
def wideChunk08_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 8)

/-- Rows `288` to `319` of array `0` of field `8`. -/
def wideChunk08_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 0 9)

/-- Rows `0` to `31` of array `1` of field `8`. -/
def wideChunk08_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 0)

/-- Rows `32` to `63` of array `1` of field `8`. -/
def wideChunk08_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 1)

/-- Rows `64` to `95` of array `1` of field `8`. -/
def wideChunk08_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 2)

/-- Rows `96` to `127` of array `1` of field `8`. -/
def wideChunk08_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 3)

/-- Rows `128` to `159` of array `1` of field `8`. -/
def wideChunk08_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 4)

/-- Rows `160` to `191` of array `1` of field `8`. -/
def wideChunk08_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 5)

/-- Rows `192` to `223` of array `1` of field `8`. -/
def wideChunk08_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 6)

/-- Rows `224` to `255` of array `1` of field `8`. -/
def wideChunk08_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 7)

/-- Rows `256` to `287` of array `1` of field `8`. -/
def wideChunk08_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 8)

/-- Rows `288` to `319` of array `1` of field `8`. -/
def wideChunk08_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 1 9)

/-- Rows `0` to `31` of array `2` of field `8`. -/
def wideChunk08_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 0)

/-- Rows `32` to `63` of array `2` of field `8`. -/
def wideChunk08_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 1)

/-- Rows `64` to `95` of array `2` of field `8`. -/
def wideChunk08_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 2)

/-- Rows `96` to `127` of array `2` of field `8`. -/
def wideChunk08_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 3)

/-- Rows `128` to `159` of array `2` of field `8`. -/
def wideChunk08_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 4)

/-- Rows `160` to `191` of array `2` of field `8`. -/
def wideChunk08_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 5)

/-- Rows `192` to `223` of array `2` of field `8`. -/
def wideChunk08_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 6)

/-- Rows `224` to `255` of array `2` of field `8`. -/
def wideChunk08_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 7)

/-- Rows `256` to `287` of array `2` of field `8`. -/
def wideChunk08_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 8)

/-- Rows `288` to `319` of array `2` of field `8`. -/
def wideChunk08_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables08 2 9)

/-- The chunks of the arrays of field `8`. -/
def wideChunks08 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk08_0_0, wideChunk08_0_1, wideChunk08_0_2, wideChunk08_0_3, wideChunk08_0_4,
    wideChunk08_0_5, wideChunk08_0_6, wideChunk08_0_7, wideChunk08_0_8, wideChunk08_0_9]
    (cond (Nat.beq A 1)
    [wideChunk08_1_0, wideChunk08_1_1, wideChunk08_1_2, wideChunk08_1_3, wideChunk08_1_4,
    wideChunk08_1_5, wideChunk08_1_6, wideChunk08_1_7, wideChunk08_1_8, wideChunk08_1_9]
    [wideChunk08_2_0, wideChunk08_2_1, wideChunk08_2_2, wideChunk08_2_3, wideChunk08_2_4,
    wideChunk08_2_5, wideChunk08_2_6, wideChunk08_2_7, wideChunk08_2_8, wideChunk08_2_9])

/-- Rows `0` to `31` of array `0` of field `9`. -/
def wideChunk09_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 0)

/-- Rows `32` to `63` of array `0` of field `9`. -/
def wideChunk09_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 1)

/-- Rows `64` to `95` of array `0` of field `9`. -/
def wideChunk09_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 2)

/-- Rows `96` to `127` of array `0` of field `9`. -/
def wideChunk09_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 3)

/-- Rows `128` to `159` of array `0` of field `9`. -/
def wideChunk09_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 4)

/-- Rows `160` to `191` of array `0` of field `9`. -/
def wideChunk09_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 5)

/-- Rows `192` to `223` of array `0` of field `9`. -/
def wideChunk09_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 6)

/-- Rows `224` to `255` of array `0` of field `9`. -/
def wideChunk09_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 7)

/-- Rows `256` to `287` of array `0` of field `9`. -/
def wideChunk09_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 8)

/-- Rows `288` to `319` of array `0` of field `9`. -/
def wideChunk09_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 0 9)

/-- Rows `0` to `31` of array `1` of field `9`. -/
def wideChunk09_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 0)

/-- Rows `32` to `63` of array `1` of field `9`. -/
def wideChunk09_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 1)

/-- Rows `64` to `95` of array `1` of field `9`. -/
def wideChunk09_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 2)

/-- Rows `96` to `127` of array `1` of field `9`. -/
def wideChunk09_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 3)

/-- Rows `128` to `159` of array `1` of field `9`. -/
def wideChunk09_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 4)

/-- Rows `160` to `191` of array `1` of field `9`. -/
def wideChunk09_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 5)

/-- Rows `192` to `223` of array `1` of field `9`. -/
def wideChunk09_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 6)

/-- Rows `224` to `255` of array `1` of field `9`. -/
def wideChunk09_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 7)

/-- Rows `256` to `287` of array `1` of field `9`. -/
def wideChunk09_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 8)

/-- Rows `288` to `319` of array `1` of field `9`. -/
def wideChunk09_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 1 9)

/-- Rows `0` to `31` of array `2` of field `9`. -/
def wideChunk09_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 0)

/-- Rows `32` to `63` of array `2` of field `9`. -/
def wideChunk09_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 1)

/-- Rows `64` to `95` of array `2` of field `9`. -/
def wideChunk09_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 2)

/-- Rows `96` to `127` of array `2` of field `9`. -/
def wideChunk09_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 3)

/-- Rows `128` to `159` of array `2` of field `9`. -/
def wideChunk09_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 4)

/-- Rows `160` to `191` of array `2` of field `9`. -/
def wideChunk09_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 5)

/-- Rows `192` to `223` of array `2` of field `9`. -/
def wideChunk09_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 6)

/-- Rows `224` to `255` of array `2` of field `9`. -/
def wideChunk09_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 7)

/-- Rows `256` to `287` of array `2` of field `9`. -/
def wideChunk09_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 8)

/-- Rows `288` to `319` of array `2` of field `9`. -/
def wideChunk09_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables09 2 9)

/-- The chunks of the arrays of field `9`. -/
def wideChunks09 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk09_0_0, wideChunk09_0_1, wideChunk09_0_2, wideChunk09_0_3, wideChunk09_0_4,
    wideChunk09_0_5, wideChunk09_0_6, wideChunk09_0_7, wideChunk09_0_8, wideChunk09_0_9]
    (cond (Nat.beq A 1)
    [wideChunk09_1_0, wideChunk09_1_1, wideChunk09_1_2, wideChunk09_1_3, wideChunk09_1_4,
    wideChunk09_1_5, wideChunk09_1_6, wideChunk09_1_7, wideChunk09_1_8, wideChunk09_1_9]
    [wideChunk09_2_0, wideChunk09_2_1, wideChunk09_2_2, wideChunk09_2_3, wideChunk09_2_4,
    wideChunk09_2_5, wideChunk09_2_6, wideChunk09_2_7, wideChunk09_2_8, wideChunk09_2_9])

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
