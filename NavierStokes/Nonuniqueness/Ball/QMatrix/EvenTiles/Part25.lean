/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.Groups

/-!
# Tiles 280 to 291 of the even compensation pairing

The blocks of row groups 67 to 72 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 280, in slots of `7` bits. -/
def evenTile280Idx : ℕ :=
  0x14a84e992a446890a03e78e9c3668c982e58a94

/-- The certified block outputs of tile 280, precomputed (`precomputed%`). -/
def evenTile280 : ℕ := precomputed% 40784 0xf745b21032998771
  computed_nat% (tileCert 17 8 15424 evenNodeRowE (evenGroup 67)
    (tileInput evenGroup 67 22 evenTile280Idx))

/-- The stored even tile `280` equals `tileCert` for row group `67`. Its column list
`evenTile280Idx` has length `22` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `15424` bits. -/
theorem evenTile280_eq : evenTile280 = tileCert 17 8 15424 evenNodeRowE (evenGroup 67)
    (tileInput evenGroup 67 22 evenTile280Idx) := by
  cega [fast]

/-- The column group indices of tile 281, in slots of `7` bits. -/
def evenTile281Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549911e345890d7ae5ab15aa

/-- The certified block outputs of tile 281, precomputed (`precomputed%`). -/
def evenTile281 : ℕ := precomputed% 70336 0x288f7a77a20231af
  computed_nat% (tileCert 17 8 16512 evenNodeRowE (evenGroup 67)
    (tileInput evenGroup 67 35 evenTile281Idx))

/-- The stored even tile `281` equals `tileCert` for row group `67`. Its column list
`evenTile281Idx` has length `35` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem evenTile281_eq : evenTile281 = tileCert 17 8 16512 evenNodeRowE (evenGroup 67)
    (tileInput evenGroup 67 35 evenTile281Idx) := by
  cega [fast]

/-- The column group indices of tile 282, in slots of `7` bits. -/
def evenTile282Idx : ℕ :=
  0xb15aa52a13a64a911a24280f9e3a70d9a3260b96

/-- The certified block outputs of tile 282, precomputed (`precomputed%`). -/
def evenTile282 : ℕ := precomputed% 37288 0xc0c4bc6d1fa05ca4
  computed_nat% (tileCert 16 8 13504 evenNodeRowE (evenGroup 68)
    (tileInput evenGroup 68 23 evenTile282Idx))

/-- The stored even tile `282` equals `tileCert` for row group `68`. Its column list
`evenTile282Idx` has length `23` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `13504` bits. -/
theorem evenTile282_eq : evenTile282 = tileCert 16 8 13504 evenNodeRowE (evenGroup 68)
    (tileInput evenGroup 68 23 evenTile282Idx) := by
  cega [fast]

/-- The column group indices of tile 283, in slots of `7` bits. -/
def evenTile283Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549911e34588bd72d

/-- The certified block outputs of tile 283, precomputed (`precomputed%`). -/
def evenTile283 : ℕ := precomputed% 54632 0xc1e710738afc672c
  computed_nat% (tileCert 16 8 14528 evenNodeRowE (evenGroup 68)
    (tileInput evenGroup 68 31 evenTile283Idx))

/-- The stored even tile `283` equals `tileCert` for row group `68`. Its column list
`evenTile283Idx` has length `31` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem evenTile283_eq : evenTile283 = tileCert 16 8 14528 evenNodeRowE (evenGroup 68)
    (tileInput evenGroup 68 31 evenTile283Idx) := by
  cega [fast]

/-- The column group indices of tile 284, in slots of `7` bits. -/
def evenTile284Idx : ℕ :=
  0x5cb562b54a54274c95223448501f3c74e1b3464c17

/-- The certified block outputs of tile 284, precomputed (`precomputed%`). -/
def evenTile284 : ℕ := precomputed% 33816 0x2d6cf6c349bb3988
  computed_nat% (tileCert 15 8 11712 evenNodeRowE (evenGroup 69)
    (tileInput evenGroup 69 24 evenTile284Idx))

/-- The stored even tile `284` equals `tileCert` for row group `69`. Its column list
`evenTile284Idx` has length `24` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `11712` bits. -/
theorem evenTile284_eq : evenTile284 = tileCert 15 8 11712 evenNodeRowE (evenGroup 69)
    (tileInput evenGroup 69 24 evenTile284Idx) := by
  cega [fast]

/-- The column group indices of tile 285, in slots of `7` bits. -/
def evenTile285Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2af

/-- The certified block outputs of tile 285, precomputed (`precomputed%`). -/
def evenTile285 : ℕ := precomputed% 42912 0x1fea5c8c3d8accbd
  computed_nat% (tileCert 15 8 12672 evenNodeRowE (evenGroup 69)
    (tileInput evenGroup 69 28 evenTile285Idx))

/-- The stored even tile `285` equals `tileCert` for row group `69`. Its column list
`evenTile285Idx` has length `28` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem evenTile285_eq : evenTile285 = tileCert 15 8 12672 evenNodeRowE (evenGroup 69)
    (tileInput evenGroup 69 28 evenTile285Idx) := by
  cega [fast]

/-- The column group indices of tile 286, in slots of `7` bits. -/
def evenTile286Idx : ℕ :=
  0x5cb562b54a54274c95223448501f3c74e1b3464c17

/-- The certified block outputs of tile 286, precomputed (`precomputed%`). -/
def evenTile286 : ℕ := precomputed% 33816 0x845d0a7c6788e7b3
  computed_nat% (tileCert 15 8 11712 evenNodeRowE (evenGroup 70)
    (tileInput evenGroup 70 24 evenTile286Idx))

/-- The stored even tile `286` equals `tileCert` for row group `70`. Its column list
`evenTile286Idx` has length `24` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `11712` bits. -/
theorem evenTile286_eq : evenTile286 = tileCert 15 8 11712 evenNodeRowE (evenGroup 70)
    (tileInput evenGroup 70 24 evenTile286Idx) := by
  cega [fast]

/-- The column group indices of tile 287, in slots of `7` bits. -/
def evenTile287Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549911e32f

/-- The certified block outputs of tile 287, precomputed (`precomputed%`). -/
def evenTile287 : ℕ := precomputed% 41328 0x5b0455dee692e5e0
  computed_nat% (tileCert 15 8 12672 evenNodeRowE (evenGroup 70)
    (tileInput evenGroup 70 27 evenTile287Idx))

/-- The stored even tile `287` equals `tileCert` for row group `70`. Its column list
`evenTile287Idx` has length `27` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem evenTile287_eq : evenTile287 = tileCert 15 8 12672 evenNodeRowE (evenGroup 70)
    (tileInput evenGroup 70 27 evenTile287Idx) := by
  cega [fast]

/-- The column group indices of tile 288, in slots of `7` bits. -/
def evenTile288Idx : ℕ :=
  0x475eb96ac56a94a84e992a446890a03e78e9c3668c98

/-- The certified block outputs of tile 288, precomputed (`precomputed%`). -/
def evenTile288 : ℕ := precomputed% 34200 0xdfaaebce6fdda448
  computed_nat% (tileCert 14 8 10944 evenNodeRowE (evenGroup 71)
    (tileInput evenGroup 71 25 evenTile288Idx))

/-- The stored even tile `288` equals `tileCert` for row group `71`. Its column list
`evenTile288Idx` has length `25` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem evenTile288_eq : evenTile288 = tileCert 14 8 10944 evenNodeRowE (evenGroup 71)
    (tileInput evenGroup 71 25 evenTile288Idx) := by
  cega [fast]

/-- The column group indices of tile 289, in slots of `7` bits. -/
def evenTile289Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8

/-- The certified block outputs of tile 289, precomputed (`precomputed%`). -/
def evenTile289 : ℕ := precomputed% 29024 0x36f9aa6536debe99
  computed_nat% (tileCert 14 8 10048 evenNodeRowE (evenGroup 71)
    (tileInput evenGroup 71 24 evenTile289Idx))

/-- The stored even tile `289` equals `tileCert` for row group `71`. Its column list
`evenTile289Idx` has length `24` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10048` bits. -/
theorem evenTile289_eq : evenTile289 = tileCert 14 8 10048 evenNodeRowE (evenGroup 71)
    (tileInput evenGroup 71 24 evenTile289Idx) := by
  cega [fast]

/-- The column group indices of tile 290, in slots of `7` bits. -/
def evenTile290Idx : ℕ :=
  0x9b325ca93217ae5ab15aa52a13a64a911a24280f9e3a70d9a

/-- The certified block outputs of tile 290, precomputed (`precomputed%`). -/
def evenTile290 : ℕ := precomputed% 32392 0xc5517cadf43b345f
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 72)
    (tileInput evenGroup 72 28 evenTile290Idx))

/-- The stored even tile `290` equals `tileCert` for row group `72`. Its column list
`evenTile290Idx` has length `28` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile290_eq : evenTile290 = tileCert 13 8 9344 evenNodeRowE (evenGroup 72)
    (tileInput evenGroup 72 28 evenTile290Idx) := by
  cega [fast]

/-- The column group indices of tile 291, in slots of `7` bits. -/
def evenTile291Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3427ce

/-- The certified block outputs of tile 291, precomputed (`precomputed%`). -/
def evenTile291 : ℕ := precomputed% 14680 0x4b31b5aeaf880a88
  computed_nat% (tileCert 13 7 6848 evenNodeRowE (evenGroup 72)
    (tileInput evenGroup 72 18 evenTile291Idx))

/-- The stored even tile `291` equals `tileCert` for row group `72`. Its column list
`evenTile291Idx` has length `18` in `7`-bit slots; the stride is `13`, the halving
depth `7` and the block width `6848` bits. -/
theorem evenTile291_eq : evenTile291 = tileCert 13 7 6848 evenNodeRowE (evenGroup 72)
    (tileInput evenGroup 72 18 evenTile291Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
