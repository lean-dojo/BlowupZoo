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
# Wide data rows of the stored even fields 0 to 4

The radial, polar and swirl rows of `storedWideRow` on the grid `2^36`, in slots of 127 bits, by
chunks of 32 rows computed during elaboration.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- Rows `0` to `31` of array `0` of field `0`. -/
def wideChunk00_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 0)

/-- Rows `32` to `63` of array `0` of field `0`. -/
def wideChunk00_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 1)

/-- Rows `64` to `95` of array `0` of field `0`. -/
def wideChunk00_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 2)

/-- Rows `96` to `127` of array `0` of field `0`. -/
def wideChunk00_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 3)

/-- Rows `128` to `159` of array `0` of field `0`. -/
def wideChunk00_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 4)

/-- Rows `160` to `191` of array `0` of field `0`. -/
def wideChunk00_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 5)

/-- Rows `192` to `223` of array `0` of field `0`. -/
def wideChunk00_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 6)

/-- Rows `224` to `255` of array `0` of field `0`. -/
def wideChunk00_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 7)

/-- Rows `256` to `287` of array `0` of field `0`. -/
def wideChunk00_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 8)

/-- Rows `288` to `319` of array `0` of field `0`. -/
def wideChunk00_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 0 9)

/-- Rows `0` to `31` of array `1` of field `0`. -/
def wideChunk00_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 0)

/-- Rows `32` to `63` of array `1` of field `0`. -/
def wideChunk00_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 1)

/-- Rows `64` to `95` of array `1` of field `0`. -/
def wideChunk00_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 2)

/-- Rows `96` to `127` of array `1` of field `0`. -/
def wideChunk00_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 3)

/-- Rows `128` to `159` of array `1` of field `0`. -/
def wideChunk00_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 4)

/-- Rows `160` to `191` of array `1` of field `0`. -/
def wideChunk00_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 5)

/-- Rows `192` to `223` of array `1` of field `0`. -/
def wideChunk00_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 6)

/-- Rows `224` to `255` of array `1` of field `0`. -/
def wideChunk00_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 7)

/-- Rows `256` to `287` of array `1` of field `0`. -/
def wideChunk00_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 8)

/-- Rows `288` to `319` of array `1` of field `0`. -/
def wideChunk00_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 1 9)

/-- Rows `0` to `31` of array `2` of field `0`. -/
def wideChunk00_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 0)

/-- Rows `32` to `63` of array `2` of field `0`. -/
def wideChunk00_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 1)

/-- Rows `64` to `95` of array `2` of field `0`. -/
def wideChunk00_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 2)

/-- Rows `96` to `127` of array `2` of field `0`. -/
def wideChunk00_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 3)

/-- Rows `128` to `159` of array `2` of field `0`. -/
def wideChunk00_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 4)

/-- Rows `160` to `191` of array `2` of field `0`. -/
def wideChunk00_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 5)

/-- Rows `192` to `223` of array `2` of field `0`. -/
def wideChunk00_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 6)

/-- Rows `224` to `255` of array `2` of field `0`. -/
def wideChunk00_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 7)

/-- Rows `256` to `287` of array `2` of field `0`. -/
def wideChunk00_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 8)

/-- Rows `288` to `319` of array `2` of field `0`. -/
def wideChunk00_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables00 2 9)

/-- The chunks of the arrays of field `0`. -/
def wideChunks00 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk00_0_0, wideChunk00_0_1, wideChunk00_0_2, wideChunk00_0_3, wideChunk00_0_4,
    wideChunk00_0_5, wideChunk00_0_6, wideChunk00_0_7, wideChunk00_0_8, wideChunk00_0_9]
    (cond (Nat.beq A 1)
    [wideChunk00_1_0, wideChunk00_1_1, wideChunk00_1_2, wideChunk00_1_3, wideChunk00_1_4,
    wideChunk00_1_5, wideChunk00_1_6, wideChunk00_1_7, wideChunk00_1_8, wideChunk00_1_9]
    [wideChunk00_2_0, wideChunk00_2_1, wideChunk00_2_2, wideChunk00_2_3, wideChunk00_2_4,
    wideChunk00_2_5, wideChunk00_2_6, wideChunk00_2_7, wideChunk00_2_8, wideChunk00_2_9])

/-- Rows `0` to `31` of array `0` of field `1`. -/
def wideChunk01_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 0)

/-- Rows `32` to `63` of array `0` of field `1`. -/
def wideChunk01_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 1)

/-- Rows `64` to `95` of array `0` of field `1`. -/
def wideChunk01_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 2)

/-- Rows `96` to `127` of array `0` of field `1`. -/
def wideChunk01_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 3)

/-- Rows `128` to `159` of array `0` of field `1`. -/
def wideChunk01_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 4)

/-- Rows `160` to `191` of array `0` of field `1`. -/
def wideChunk01_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 5)

/-- Rows `192` to `223` of array `0` of field `1`. -/
def wideChunk01_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 6)

/-- Rows `224` to `255` of array `0` of field `1`. -/
def wideChunk01_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 7)

/-- Rows `256` to `287` of array `0` of field `1`. -/
def wideChunk01_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 8)

/-- Rows `288` to `319` of array `0` of field `1`. -/
def wideChunk01_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 0 9)

/-- Rows `0` to `31` of array `1` of field `1`. -/
def wideChunk01_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 0)

/-- Rows `32` to `63` of array `1` of field `1`. -/
def wideChunk01_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 1)

/-- Rows `64` to `95` of array `1` of field `1`. -/
def wideChunk01_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 2)

/-- Rows `96` to `127` of array `1` of field `1`. -/
def wideChunk01_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 3)

/-- Rows `128` to `159` of array `1` of field `1`. -/
def wideChunk01_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 4)

/-- Rows `160` to `191` of array `1` of field `1`. -/
def wideChunk01_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 5)

/-- Rows `192` to `223` of array `1` of field `1`. -/
def wideChunk01_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 6)

/-- Rows `224` to `255` of array `1` of field `1`. -/
def wideChunk01_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 7)

/-- Rows `256` to `287` of array `1` of field `1`. -/
def wideChunk01_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 8)

/-- Rows `288` to `319` of array `1` of field `1`. -/
def wideChunk01_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 1 9)

/-- Rows `0` to `31` of array `2` of field `1`. -/
def wideChunk01_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 0)

/-- Rows `32` to `63` of array `2` of field `1`. -/
def wideChunk01_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 1)

/-- Rows `64` to `95` of array `2` of field `1`. -/
def wideChunk01_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 2)

/-- Rows `96` to `127` of array `2` of field `1`. -/
def wideChunk01_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 3)

/-- Rows `128` to `159` of array `2` of field `1`. -/
def wideChunk01_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 4)

/-- Rows `160` to `191` of array `2` of field `1`. -/
def wideChunk01_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 5)

/-- Rows `192` to `223` of array `2` of field `1`. -/
def wideChunk01_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 6)

/-- Rows `224` to `255` of array `2` of field `1`. -/
def wideChunk01_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 7)

/-- Rows `256` to `287` of array `2` of field `1`. -/
def wideChunk01_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 8)

/-- Rows `288` to `319` of array `2` of field `1`. -/
def wideChunk01_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables01 2 9)

/-- The chunks of the arrays of field `1`. -/
def wideChunks01 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk01_0_0, wideChunk01_0_1, wideChunk01_0_2, wideChunk01_0_3, wideChunk01_0_4,
    wideChunk01_0_5, wideChunk01_0_6, wideChunk01_0_7, wideChunk01_0_8, wideChunk01_0_9]
    (cond (Nat.beq A 1)
    [wideChunk01_1_0, wideChunk01_1_1, wideChunk01_1_2, wideChunk01_1_3, wideChunk01_1_4,
    wideChunk01_1_5, wideChunk01_1_6, wideChunk01_1_7, wideChunk01_1_8, wideChunk01_1_9]
    [wideChunk01_2_0, wideChunk01_2_1, wideChunk01_2_2, wideChunk01_2_3, wideChunk01_2_4,
    wideChunk01_2_5, wideChunk01_2_6, wideChunk01_2_7, wideChunk01_2_8, wideChunk01_2_9])

/-- Rows `0` to `31` of array `0` of field `2`. -/
def wideChunk02_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 0)

/-- Rows `32` to `63` of array `0` of field `2`. -/
def wideChunk02_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 1)

/-- Rows `64` to `95` of array `0` of field `2`. -/
def wideChunk02_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 2)

/-- Rows `96` to `127` of array `0` of field `2`. -/
def wideChunk02_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 3)

/-- Rows `128` to `159` of array `0` of field `2`. -/
def wideChunk02_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 4)

/-- Rows `160` to `191` of array `0` of field `2`. -/
def wideChunk02_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 5)

/-- Rows `192` to `223` of array `0` of field `2`. -/
def wideChunk02_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 6)

/-- Rows `224` to `255` of array `0` of field `2`. -/
def wideChunk02_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 7)

/-- Rows `256` to `287` of array `0` of field `2`. -/
def wideChunk02_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 8)

/-- Rows `288` to `319` of array `0` of field `2`. -/
def wideChunk02_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 0 9)

/-- Rows `0` to `31` of array `1` of field `2`. -/
def wideChunk02_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 0)

/-- Rows `32` to `63` of array `1` of field `2`. -/
def wideChunk02_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 1)

/-- Rows `64` to `95` of array `1` of field `2`. -/
def wideChunk02_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 2)

/-- Rows `96` to `127` of array `1` of field `2`. -/
def wideChunk02_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 3)

/-- Rows `128` to `159` of array `1` of field `2`. -/
def wideChunk02_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 4)

/-- Rows `160` to `191` of array `1` of field `2`. -/
def wideChunk02_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 5)

/-- Rows `192` to `223` of array `1` of field `2`. -/
def wideChunk02_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 6)

/-- Rows `224` to `255` of array `1` of field `2`. -/
def wideChunk02_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 7)

/-- Rows `256` to `287` of array `1` of field `2`. -/
def wideChunk02_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 8)

/-- Rows `288` to `319` of array `1` of field `2`. -/
def wideChunk02_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 1 9)

/-- Rows `0` to `31` of array `2` of field `2`. -/
def wideChunk02_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 0)

/-- Rows `32` to `63` of array `2` of field `2`. -/
def wideChunk02_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 1)

/-- Rows `64` to `95` of array `2` of field `2`. -/
def wideChunk02_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 2)

/-- Rows `96` to `127` of array `2` of field `2`. -/
def wideChunk02_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 3)

/-- Rows `128` to `159` of array `2` of field `2`. -/
def wideChunk02_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 4)

/-- Rows `160` to `191` of array `2` of field `2`. -/
def wideChunk02_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 5)

/-- Rows `192` to `223` of array `2` of field `2`. -/
def wideChunk02_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 6)

/-- Rows `224` to `255` of array `2` of field `2`. -/
def wideChunk02_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 7)

/-- Rows `256` to `287` of array `2` of field `2`. -/
def wideChunk02_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 8)

/-- Rows `288` to `319` of array `2` of field `2`. -/
def wideChunk02_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables02 2 9)

/-- The chunks of the arrays of field `2`. -/
def wideChunks02 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk02_0_0, wideChunk02_0_1, wideChunk02_0_2, wideChunk02_0_3, wideChunk02_0_4,
    wideChunk02_0_5, wideChunk02_0_6, wideChunk02_0_7, wideChunk02_0_8, wideChunk02_0_9]
    (cond (Nat.beq A 1)
    [wideChunk02_1_0, wideChunk02_1_1, wideChunk02_1_2, wideChunk02_1_3, wideChunk02_1_4,
    wideChunk02_1_5, wideChunk02_1_6, wideChunk02_1_7, wideChunk02_1_8, wideChunk02_1_9]
    [wideChunk02_2_0, wideChunk02_2_1, wideChunk02_2_2, wideChunk02_2_3, wideChunk02_2_4,
    wideChunk02_2_5, wideChunk02_2_6, wideChunk02_2_7, wideChunk02_2_8, wideChunk02_2_9])

/-- Rows `0` to `31` of array `0` of field `3`. -/
def wideChunk03_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 0)

/-- Rows `32` to `63` of array `0` of field `3`. -/
def wideChunk03_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 1)

/-- Rows `64` to `95` of array `0` of field `3`. -/
def wideChunk03_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 2)

/-- Rows `96` to `127` of array `0` of field `3`. -/
def wideChunk03_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 3)

/-- Rows `128` to `159` of array `0` of field `3`. -/
def wideChunk03_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 4)

/-- Rows `160` to `191` of array `0` of field `3`. -/
def wideChunk03_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 5)

/-- Rows `192` to `223` of array `0` of field `3`. -/
def wideChunk03_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 6)

/-- Rows `224` to `255` of array `0` of field `3`. -/
def wideChunk03_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 7)

/-- Rows `256` to `287` of array `0` of field `3`. -/
def wideChunk03_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 8)

/-- Rows `288` to `319` of array `0` of field `3`. -/
def wideChunk03_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 0 9)

/-- Rows `0` to `31` of array `1` of field `3`. -/
def wideChunk03_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 0)

/-- Rows `32` to `63` of array `1` of field `3`. -/
def wideChunk03_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 1)

/-- Rows `64` to `95` of array `1` of field `3`. -/
def wideChunk03_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 2)

/-- Rows `96` to `127` of array `1` of field `3`. -/
def wideChunk03_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 3)

/-- Rows `128` to `159` of array `1` of field `3`. -/
def wideChunk03_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 4)

/-- Rows `160` to `191` of array `1` of field `3`. -/
def wideChunk03_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 5)

/-- Rows `192` to `223` of array `1` of field `3`. -/
def wideChunk03_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 6)

/-- Rows `224` to `255` of array `1` of field `3`. -/
def wideChunk03_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 7)

/-- Rows `256` to `287` of array `1` of field `3`. -/
def wideChunk03_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 8)

/-- Rows `288` to `319` of array `1` of field `3`. -/
def wideChunk03_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 1 9)

/-- Rows `0` to `31` of array `2` of field `3`. -/
def wideChunk03_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 0)

/-- Rows `32` to `63` of array `2` of field `3`. -/
def wideChunk03_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 1)

/-- Rows `64` to `95` of array `2` of field `3`. -/
def wideChunk03_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 2)

/-- Rows `96` to `127` of array `2` of field `3`. -/
def wideChunk03_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 3)

/-- Rows `128` to `159` of array `2` of field `3`. -/
def wideChunk03_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 4)

/-- Rows `160` to `191` of array `2` of field `3`. -/
def wideChunk03_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 5)

/-- Rows `192` to `223` of array `2` of field `3`. -/
def wideChunk03_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 6)

/-- Rows `224` to `255` of array `2` of field `3`. -/
def wideChunk03_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 7)

/-- Rows `256` to `287` of array `2` of field `3`. -/
def wideChunk03_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 8)

/-- Rows `288` to `319` of array `2` of field `3`. -/
def wideChunk03_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables03 2 9)

/-- The chunks of the arrays of field `3`. -/
def wideChunks03 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk03_0_0, wideChunk03_0_1, wideChunk03_0_2, wideChunk03_0_3, wideChunk03_0_4,
    wideChunk03_0_5, wideChunk03_0_6, wideChunk03_0_7, wideChunk03_0_8, wideChunk03_0_9]
    (cond (Nat.beq A 1)
    [wideChunk03_1_0, wideChunk03_1_1, wideChunk03_1_2, wideChunk03_1_3, wideChunk03_1_4,
    wideChunk03_1_5, wideChunk03_1_6, wideChunk03_1_7, wideChunk03_1_8, wideChunk03_1_9]
    [wideChunk03_2_0, wideChunk03_2_1, wideChunk03_2_2, wideChunk03_2_3, wideChunk03_2_4,
    wideChunk03_2_5, wideChunk03_2_6, wideChunk03_2_7, wideChunk03_2_8, wideChunk03_2_9])

/-- Rows `0` to `31` of array `0` of field `4`. -/
def wideChunk04_0_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 0)

/-- Rows `32` to `63` of array `0` of field `4`. -/
def wideChunk04_0_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 1)

/-- Rows `64` to `95` of array `0` of field `4`. -/
def wideChunk04_0_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 2)

/-- Rows `96` to `127` of array `0` of field `4`. -/
def wideChunk04_0_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 3)

/-- Rows `128` to `159` of array `0` of field `4`. -/
def wideChunk04_0_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 4)

/-- Rows `160` to `191` of array `0` of field `4`. -/
def wideChunk04_0_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 5)

/-- Rows `192` to `223` of array `0` of field `4`. -/
def wideChunk04_0_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 6)

/-- Rows `224` to `255` of array `0` of field `4`. -/
def wideChunk04_0_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 7)

/-- Rows `256` to `287` of array `0` of field `4`. -/
def wideChunk04_0_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 8)

/-- Rows `288` to `319` of array `0` of field `4`. -/
def wideChunk04_0_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 0 9)

/-- Rows `0` to `31` of array `1` of field `4`. -/
def wideChunk04_1_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 0)

/-- Rows `32` to `63` of array `1` of field `4`. -/
def wideChunk04_1_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 1)

/-- Rows `64` to `95` of array `1` of field `4`. -/
def wideChunk04_1_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 2)

/-- Rows `96` to `127` of array `1` of field `4`. -/
def wideChunk04_1_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 3)

/-- Rows `128` to `159` of array `1` of field `4`. -/
def wideChunk04_1_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 4)

/-- Rows `160` to `191` of array `1` of field `4`. -/
def wideChunk04_1_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 5)

/-- Rows `192` to `223` of array `1` of field `4`. -/
def wideChunk04_1_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 6)

/-- Rows `224` to `255` of array `1` of field `4`. -/
def wideChunk04_1_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 7)

/-- Rows `256` to `287` of array `1` of field `4`. -/
def wideChunk04_1_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 8)

/-- Rows `288` to `319` of array `1` of field `4`. -/
def wideChunk04_1_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 1 9)

/-- Rows `0` to `31` of array `2` of field `4`. -/
def wideChunk04_2_0 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 0)

/-- Rows `32` to `63` of array `2` of field `4`. -/
def wideChunk04_2_1 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 1)

/-- Rows `64` to `95` of array `2` of field `4`. -/
def wideChunk04_2_2 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 2)

/-- Rows `96` to `127` of array `2` of field `4`. -/
def wideChunk04_2_3 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 3)

/-- Rows `128` to `159` of array `2` of field `4`. -/
def wideChunk04_2_4 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 4)

/-- Rows `160` to `191` of array `2` of field `4`. -/
def wideChunk04_2_5 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 5)

/-- Rows `192` to `223` of array `2` of field `4`. -/
def wideChunk04_2_6 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 6)

/-- Rows `224` to `255` of array `2` of field `4`. -/
def wideChunk04_2_7 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 7)

/-- Rows `256` to `287` of array `2` of field `4`. -/
def wideChunk04_2_8 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 8)

/-- Rows `288` to `319` of array `2` of field `4`. -/
def wideChunk04_2_9 : ℕ :=
  nat_literal% (storedWideChunk 127 36 storedEvenTables04 2 9)

/-- The chunks of the arrays of field `4`. -/
def wideChunks04 (A : ℕ) : List ℕ :=
  cond (Nat.beq A 0)
    [wideChunk04_0_0, wideChunk04_0_1, wideChunk04_0_2, wideChunk04_0_3, wideChunk04_0_4,
    wideChunk04_0_5, wideChunk04_0_6, wideChunk04_0_7, wideChunk04_0_8, wideChunk04_0_9]
    (cond (Nat.beq A 1)
    [wideChunk04_1_0, wideChunk04_1_1, wideChunk04_1_2, wideChunk04_1_3, wideChunk04_1_4,
    wideChunk04_1_5, wideChunk04_1_6, wideChunk04_1_7, wideChunk04_1_8, wideChunk04_1_9]
    [wideChunk04_2_0, wideChunk04_2_1, wideChunk04_2_2, wideChunk04_2_3, wideChunk04_2_4,
    wideChunk04_2_5, wideChunk04_2_6, wideChunk04_2_7, wideChunk04_2_8, wideChunk04_2_9])

end NavierStokes.Nonuniqueness.FiniteRank.EvenInteraction
