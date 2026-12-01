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
# Wide data rows of the stored even fields 15 to 18

The radial, polar and swirl rows of `storedWideRow` on the grid `2^36`, in slots of 127 bits, by
chunks of 32 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Rows `0` to `31` of array `0` of field `15`. -/
def wideChunk15_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 0)

/-- Rows `32` to `63` of array `0` of field `15`. -/
def wideChunk15_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 1)

/-- Rows `64` to `95` of array `0` of field `15`. -/
def wideChunk15_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 2)

/-- Rows `96` to `127` of array `0` of field `15`. -/
def wideChunk15_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 3)

/-- Rows `128` to `159` of array `0` of field `15`. -/
def wideChunk15_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 4)

/-- Rows `160` to `191` of array `0` of field `15`. -/
def wideChunk15_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 5)

/-- Rows `192` to `223` of array `0` of field `15`. -/
def wideChunk15_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 6)

/-- Rows `224` to `255` of array `0` of field `15`. -/
def wideChunk15_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 7)

/-- Rows `256` to `287` of array `0` of field `15`. -/
def wideChunk15_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 8)

/-- Rows `288` to `319` of array `0` of field `15`. -/
def wideChunk15_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 0 9)

/-- Rows `0` to `31` of array `1` of field `15`. -/
def wideChunk15_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 0)

/-- Rows `32` to `63` of array `1` of field `15`. -/
def wideChunk15_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 1)

/-- Rows `64` to `95` of array `1` of field `15`. -/
def wideChunk15_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 2)

/-- Rows `96` to `127` of array `1` of field `15`. -/
def wideChunk15_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 3)

/-- Rows `128` to `159` of array `1` of field `15`. -/
def wideChunk15_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 4)

/-- Rows `160` to `191` of array `1` of field `15`. -/
def wideChunk15_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 5)

/-- Rows `192` to `223` of array `1` of field `15`. -/
def wideChunk15_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 6)

/-- Rows `224` to `255` of array `1` of field `15`. -/
def wideChunk15_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 7)

/-- Rows `256` to `287` of array `1` of field `15`. -/
def wideChunk15_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 8)

/-- Rows `288` to `319` of array `1` of field `15`. -/
def wideChunk15_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 1 9)

/-- Rows `0` to `31` of array `2` of field `15`. -/
def wideChunk15_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 0)

/-- Rows `32` to `63` of array `2` of field `15`. -/
def wideChunk15_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 1)

/-- Rows `64` to `95` of array `2` of field `15`. -/
def wideChunk15_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 2)

/-- Rows `96` to `127` of array `2` of field `15`. -/
def wideChunk15_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 3)

/-- Rows `128` to `159` of array `2` of field `15`. -/
def wideChunk15_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 4)

/-- Rows `160` to `191` of array `2` of field `15`. -/
def wideChunk15_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 5)

/-- Rows `192` to `223` of array `2` of field `15`. -/
def wideChunk15_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 6)

/-- Rows `224` to `255` of array `2` of field `15`. -/
def wideChunk15_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 7)

/-- Rows `256` to `287` of array `2` of field `15`. -/
def wideChunk15_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 8)

/-- Rows `288` to `319` of array `2` of field `15`. -/
def wideChunk15_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables15 2 9)

/-- The chunks of the arrays of field `15`. -/
def wideChunks15 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk15_0_0, wideChunk15_0_1, wideChunk15_0_2, wideChunk15_0_3, wideChunk15_0_4,
    wideChunk15_0_5, wideChunk15_0_6, wideChunk15_0_7, wideChunk15_0_8, wideChunk15_0_9]
    (cond (Nat.beq A 1)
    [wideChunk15_1_0, wideChunk15_1_1, wideChunk15_1_2, wideChunk15_1_3, wideChunk15_1_4,
    wideChunk15_1_5, wideChunk15_1_6, wideChunk15_1_7, wideChunk15_1_8, wideChunk15_1_9]
    [wideChunk15_2_0, wideChunk15_2_1, wideChunk15_2_2, wideChunk15_2_3, wideChunk15_2_4,
    wideChunk15_2_5, wideChunk15_2_6, wideChunk15_2_7, wideChunk15_2_8, wideChunk15_2_9])

/-- Rows `0` to `31` of array `0` of field `16`. -/
def wideChunk16_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 0)

/-- Rows `32` to `63` of array `0` of field `16`. -/
def wideChunk16_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 1)

/-- Rows `64` to `95` of array `0` of field `16`. -/
def wideChunk16_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 2)

/-- Rows `96` to `127` of array `0` of field `16`. -/
def wideChunk16_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 3)

/-- Rows `128` to `159` of array `0` of field `16`. -/
def wideChunk16_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 4)

/-- Rows `160` to `191` of array `0` of field `16`. -/
def wideChunk16_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 5)

/-- Rows `192` to `223` of array `0` of field `16`. -/
def wideChunk16_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 6)

/-- Rows `224` to `255` of array `0` of field `16`. -/
def wideChunk16_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 7)

/-- Rows `256` to `287` of array `0` of field `16`. -/
def wideChunk16_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 8)

/-- Rows `288` to `319` of array `0` of field `16`. -/
def wideChunk16_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 0 9)

/-- Rows `0` to `31` of array `1` of field `16`. -/
def wideChunk16_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 0)

/-- Rows `32` to `63` of array `1` of field `16`. -/
def wideChunk16_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 1)

/-- Rows `64` to `95` of array `1` of field `16`. -/
def wideChunk16_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 2)

/-- Rows `96` to `127` of array `1` of field `16`. -/
def wideChunk16_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 3)

/-- Rows `128` to `159` of array `1` of field `16`. -/
def wideChunk16_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 4)

/-- Rows `160` to `191` of array `1` of field `16`. -/
def wideChunk16_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 5)

/-- Rows `192` to `223` of array `1` of field `16`. -/
def wideChunk16_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 6)

/-- Rows `224` to `255` of array `1` of field `16`. -/
def wideChunk16_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 7)

/-- Rows `256` to `287` of array `1` of field `16`. -/
def wideChunk16_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 8)

/-- Rows `288` to `319` of array `1` of field `16`. -/
def wideChunk16_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 1 9)

/-- Rows `0` to `31` of array `2` of field `16`. -/
def wideChunk16_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 0)

/-- Rows `32` to `63` of array `2` of field `16`. -/
def wideChunk16_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 1)

/-- Rows `64` to `95` of array `2` of field `16`. -/
def wideChunk16_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 2)

/-- Rows `96` to `127` of array `2` of field `16`. -/
def wideChunk16_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 3)

/-- Rows `128` to `159` of array `2` of field `16`. -/
def wideChunk16_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 4)

/-- Rows `160` to `191` of array `2` of field `16`. -/
def wideChunk16_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 5)

/-- Rows `192` to `223` of array `2` of field `16`. -/
def wideChunk16_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 6)

/-- Rows `224` to `255` of array `2` of field `16`. -/
def wideChunk16_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 7)

/-- Rows `256` to `287` of array `2` of field `16`. -/
def wideChunk16_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 8)

/-- Rows `288` to `319` of array `2` of field `16`. -/
def wideChunk16_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables16 2 9)

/-- The chunks of the arrays of field `16`. -/
def wideChunks16 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk16_0_0, wideChunk16_0_1, wideChunk16_0_2, wideChunk16_0_3, wideChunk16_0_4,
    wideChunk16_0_5, wideChunk16_0_6, wideChunk16_0_7, wideChunk16_0_8, wideChunk16_0_9]
    (cond (Nat.beq A 1)
    [wideChunk16_1_0, wideChunk16_1_1, wideChunk16_1_2, wideChunk16_1_3, wideChunk16_1_4,
    wideChunk16_1_5, wideChunk16_1_6, wideChunk16_1_7, wideChunk16_1_8, wideChunk16_1_9]
    [wideChunk16_2_0, wideChunk16_2_1, wideChunk16_2_2, wideChunk16_2_3, wideChunk16_2_4,
    wideChunk16_2_5, wideChunk16_2_6, wideChunk16_2_7, wideChunk16_2_8, wideChunk16_2_9])

/-- Rows `0` to `31` of array `0` of field `17`. -/
def wideChunk17_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 0)

/-- Rows `32` to `63` of array `0` of field `17`. -/
def wideChunk17_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 1)

/-- Rows `64` to `95` of array `0` of field `17`. -/
def wideChunk17_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 2)

/-- Rows `96` to `127` of array `0` of field `17`. -/
def wideChunk17_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 3)

/-- Rows `128` to `159` of array `0` of field `17`. -/
def wideChunk17_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 4)

/-- Rows `160` to `191` of array `0` of field `17`. -/
def wideChunk17_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 5)

/-- Rows `192` to `223` of array `0` of field `17`. -/
def wideChunk17_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 6)

/-- Rows `224` to `255` of array `0` of field `17`. -/
def wideChunk17_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 7)

/-- Rows `256` to `287` of array `0` of field `17`. -/
def wideChunk17_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 8)

/-- Rows `288` to `319` of array `0` of field `17`. -/
def wideChunk17_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 0 9)

/-- Rows `0` to `31` of array `1` of field `17`. -/
def wideChunk17_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 0)

/-- Rows `32` to `63` of array `1` of field `17`. -/
def wideChunk17_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 1)

/-- Rows `64` to `95` of array `1` of field `17`. -/
def wideChunk17_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 2)

/-- Rows `96` to `127` of array `1` of field `17`. -/
def wideChunk17_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 3)

/-- Rows `128` to `159` of array `1` of field `17`. -/
def wideChunk17_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 4)

/-- Rows `160` to `191` of array `1` of field `17`. -/
def wideChunk17_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 5)

/-- Rows `192` to `223` of array `1` of field `17`. -/
def wideChunk17_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 6)

/-- Rows `224` to `255` of array `1` of field `17`. -/
def wideChunk17_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 7)

/-- Rows `256` to `287` of array `1` of field `17`. -/
def wideChunk17_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 8)

/-- Rows `288` to `319` of array `1` of field `17`. -/
def wideChunk17_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 1 9)

/-- Rows `0` to `31` of array `2` of field `17`. -/
def wideChunk17_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 0)

/-- Rows `32` to `63` of array `2` of field `17`. -/
def wideChunk17_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 1)

/-- Rows `64` to `95` of array `2` of field `17`. -/
def wideChunk17_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 2)

/-- Rows `96` to `127` of array `2` of field `17`. -/
def wideChunk17_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 3)

/-- Rows `128` to `159` of array `2` of field `17`. -/
def wideChunk17_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 4)

/-- Rows `160` to `191` of array `2` of field `17`. -/
def wideChunk17_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 5)

/-- Rows `192` to `223` of array `2` of field `17`. -/
def wideChunk17_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 6)

/-- Rows `224` to `255` of array `2` of field `17`. -/
def wideChunk17_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 7)

/-- Rows `256` to `287` of array `2` of field `17`. -/
def wideChunk17_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 8)

/-- Rows `288` to `319` of array `2` of field `17`. -/
def wideChunk17_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables17 2 9)

/-- The chunks of the arrays of field `17`. -/
def wideChunks17 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk17_0_0, wideChunk17_0_1, wideChunk17_0_2, wideChunk17_0_3, wideChunk17_0_4,
    wideChunk17_0_5, wideChunk17_0_6, wideChunk17_0_7, wideChunk17_0_8, wideChunk17_0_9]
    (cond (Nat.beq A 1)
    [wideChunk17_1_0, wideChunk17_1_1, wideChunk17_1_2, wideChunk17_1_3, wideChunk17_1_4,
    wideChunk17_1_5, wideChunk17_1_6, wideChunk17_1_7, wideChunk17_1_8, wideChunk17_1_9]
    [wideChunk17_2_0, wideChunk17_2_1, wideChunk17_2_2, wideChunk17_2_3, wideChunk17_2_4,
    wideChunk17_2_5, wideChunk17_2_6, wideChunk17_2_7, wideChunk17_2_8, wideChunk17_2_9])

/-- Rows `0` to `31` of array `0` of field `18`. -/
def wideChunk18_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 0)

/-- Rows `32` to `63` of array `0` of field `18`. -/
def wideChunk18_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 1)

/-- Rows `64` to `95` of array `0` of field `18`. -/
def wideChunk18_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 2)

/-- Rows `96` to `127` of array `0` of field `18`. -/
def wideChunk18_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 3)

/-- Rows `128` to `159` of array `0` of field `18`. -/
def wideChunk18_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 4)

/-- Rows `160` to `191` of array `0` of field `18`. -/
def wideChunk18_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 5)

/-- Rows `192` to `223` of array `0` of field `18`. -/
def wideChunk18_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 6)

/-- Rows `224` to `255` of array `0` of field `18`. -/
def wideChunk18_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 7)

/-- Rows `256` to `287` of array `0` of field `18`. -/
def wideChunk18_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 8)

/-- Rows `288` to `319` of array `0` of field `18`. -/
def wideChunk18_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 0 9)

/-- Rows `0` to `31` of array `1` of field `18`. -/
def wideChunk18_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 0)

/-- Rows `32` to `63` of array `1` of field `18`. -/
def wideChunk18_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 1)

/-- Rows `64` to `95` of array `1` of field `18`. -/
def wideChunk18_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 2)

/-- Rows `96` to `127` of array `1` of field `18`. -/
def wideChunk18_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 3)

/-- Rows `128` to `159` of array `1` of field `18`. -/
def wideChunk18_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 4)

/-- Rows `160` to `191` of array `1` of field `18`. -/
def wideChunk18_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 5)

/-- Rows `192` to `223` of array `1` of field `18`. -/
def wideChunk18_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 6)

/-- Rows `224` to `255` of array `1` of field `18`. -/
def wideChunk18_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 7)

/-- Rows `256` to `287` of array `1` of field `18`. -/
def wideChunk18_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 8)

/-- Rows `288` to `319` of array `1` of field `18`. -/
def wideChunk18_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 1 9)

/-- Rows `0` to `31` of array `2` of field `18`. -/
def wideChunk18_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 0)

/-- Rows `32` to `63` of array `2` of field `18`. -/
def wideChunk18_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 1)

/-- Rows `64` to `95` of array `2` of field `18`. -/
def wideChunk18_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 2)

/-- Rows `96` to `127` of array `2` of field `18`. -/
def wideChunk18_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 3)

/-- Rows `128` to `159` of array `2` of field `18`. -/
def wideChunk18_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 4)

/-- Rows `160` to `191` of array `2` of field `18`. -/
def wideChunk18_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 5)

/-- Rows `192` to `223` of array `2` of field `18`. -/
def wideChunk18_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 6)

/-- Rows `224` to `255` of array `2` of field `18`. -/
def wideChunk18_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 7)

/-- Rows `256` to `287` of array `2` of field `18`. -/
def wideChunk18_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 8)

/-- Rows `288` to `319` of array `2` of field `18`. -/
def wideChunk18_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables18 2 9)

/-- The chunks of the arrays of field `18`. -/
def wideChunks18 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk18_0_0, wideChunk18_0_1, wideChunk18_0_2, wideChunk18_0_3, wideChunk18_0_4,
    wideChunk18_0_5, wideChunk18_0_6, wideChunk18_0_7, wideChunk18_0_8, wideChunk18_0_9]
    (cond (Nat.beq A 1)
    [wideChunk18_1_0, wideChunk18_1_1, wideChunk18_1_2, wideChunk18_1_3, wideChunk18_1_4,
    wideChunk18_1_5, wideChunk18_1_6, wideChunk18_1_7, wideChunk18_1_8, wideChunk18_1_9]
    [wideChunk18_2_0, wideChunk18_2_1, wideChunk18_2_2, wideChunk18_2_3, wideChunk18_2_4,
    wideChunk18_2_5, wideChunk18_2_6, wideChunk18_2_7, wideChunk18_2_8, wideChunk18_2_9])

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
