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
# Tiles 80 to 91 of the even compensation pairing

The blocks of row groups 8 to 10 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 80, in slots of `7` bits. -/
def evenTile80Idx : ℕ :=
  0x74e5c2f5cb562b54a5427

/-- The certified block outputs of tile 80, precomputed (`precomputed%`). -/
def evenTile80 : ℕ := precomputed% 59776 0xf641373a94e0598b
  computed_nat% (tileCert 26 10 40128 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 12 evenTile80Idx))

/-- The stored even tile `80` equals `tileCert` for row group `8`. Its column list
`evenTile80Idx` has length `12` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `40128` bits. -/
theorem evenTile80_eq : evenTile80 = tileCert 26 10 40128 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 12 evenTile80Idx) := by
  cega [fast]

/-- The column group indices of tile 81, in slots of `7` bits. -/
def evenTile81Idx : ℕ :=
  0x24478d16243850603f7cf5e3b

/-- The certified block outputs of tile 81, precomputed (`precomputed%`). -/
def evenTile81 : ℕ := precomputed% 59408 0x74db7cd0cd8a76ac
  computed_nat% (tileCert 26 10 35136 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 14 evenTile81Idx))

/-- The stored even tile `81` equals `tileCert` for row group `8`. Its column list
`evenTile81Idx` has length `14` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `35136` bits. -/
theorem evenTile81_eq : evenTile81 = tileCert 26 10 35136 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 14 evenTile81Idx) := by
  cega [fast]

/-- The column group indices of tile 82, in slots of `7` bits. -/
def evenTile82Idx : ℕ :=
  0x5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 82, precomputed (`precomputed%`). -/
def evenTile82 : ℕ := precomputed% 46472 0x7368164aa83cbe32
  computed_nat% (tileCert 26 9 18496 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 21 evenTile82Idx))

/-- The stored even tile `82` equals `tileCert` for row group `8`. Its column list
`evenTile82Idx` has length `21` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `18496` bits. -/
theorem evenTile82_eq : evenTile82 = tileCert 26 9 18496 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 21 evenTile82Idx) := by
  cega [fast]

/-- The column group indices of tile 83, in slots of `7` bits. -/
def evenTile83Idx : ℕ :=
  0x2fde

/-- The certified block outputs of tile 83, precomputed (`precomputed%`). -/
def evenTile83 : ℕ := precomputed% 464 0x728a124d323eea1c
  computed_nat% (tileCert 26 5 1856 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 2 evenTile83Idx))

/-- The stored even tile `83` equals `tileCert` for row group `8`. Its column list
`evenTile83Idx` has length `2` in `7`-bit slots; the stride is `26`, the halving
depth `5` and the block width `1856` bits. -/
theorem evenTile83_eq : evenTile83 = tileCert 26 5 1856 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 2 evenTile83Idx) := by
  cega [fast]

/-- The column group indices of tile 84, in slots of `7` bits. -/
def evenTile84Idx : ℕ :=
  0x70d182c509

/-- The certified block outputs of tile 84, precomputed (`precomputed%`). -/
def evenTile84 : ℕ := precomputed% 26944 0x061d632cc6d0a88e
  computed_nat% (tileCert 25 10 36992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 6 evenTile84Idx))

/-- The stored even tile `84` equals `tileCert` for row group `9`. Its column list
`evenTile84Idx` has length `6` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem evenTile84_eq : evenTile84 = tileCert 25 10 36992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 6 evenTile84Idx) := by
  cega [fast]

/-- The column group indices of tile 85, in slots of `7` bits. -/
def evenTile85Idx : ℕ :=
  0x54a13244480f

/-- The certified block outputs of tile 85, precomputed (`precomputed%`). -/
def evenTile85 : ℕ := precomputed% 24568 0x1572c95c3092c049
  computed_nat% (tileCert 25 9 28992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 7 evenTile85Idx))

/-- The stored even tile `85` equals `tileCert` for row group `9`. Its column list
`evenTile85Idx` has length `7` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `28992` bits. -/
theorem evenTile85_eq : evenTile85 = tileCert 25 9 28992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 7 evenTile85Idx) := by
  cega [fast]

/-- The column group indices of tile 86, in slots of `7` bits. -/
def evenTile86Idx : ℕ :=
  0x3a70d9a3260b96

/-- The certified block outputs of tile 86, precomputed (`precomputed%`). -/
def evenTile86 : ℕ := precomputed% 19992 0x97c1fed4432f5725
  computed_nat% (tileCert 25 9 20992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 8 evenTile86Idx))

/-- The stored even tile `86` equals `tileCert` for row group `9`. Its column list
`evenTile86Idx` has length `8` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `20992` bits. -/
theorem evenTile86_eq : evenTile86 = tileCert 25 9 20992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 8 evenTile86Idx) := by
  cega [fast]

/-- The column group indices of tile 87, in slots of `7` bits. -/
def evenTile87Idx : ℕ :=
  0xa13a64a911a24280f9e

/-- The certified block outputs of tile 87, precomputed (`precomputed%`). -/
def evenTile87 : ℕ := precomputed% 16864 0x840f6de863060e3e
  computed_nat% (tileCert 25 8 12992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 11 evenTile87Idx))

/-- The stored even tile `87` equals `tileCert` for row group `9`. Its column list
`evenTile87Idx` has length `11` in `7`-bit slots; the stride is `25`, the halving
depth `8` and the block width `12992` bits. -/
theorem evenTile87_eq : evenTile87 = tileCert 25 8 12992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 11 evenTile87Idx) := by
  cega [fast]

/-- The column group indices of tile 88, in slots of `7` bits. -/
def evenTile88Idx : ℕ :=
  0x3e7af1dba72bd72d58ad529

/-- The certified block outputs of tile 88, precomputed (`precomputed%`). -/
def evenTile88 : ℕ := precomputed% 59312 0x6a2a31f3575ec315
  computed_nat% (tileCert 25 10 36992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 13 evenTile88Idx))

/-- The stored even tile `88` equals `tileCert` for row group `9`. Its column list
`evenTile88Idx` has length `13` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem evenTile88_eq : evenTile88 = tileCert 25 10 36992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 13 evenTile88Idx) := by
  cega [fast]

/-- The column group indices of tile 89, in slots of `7` bits. -/
def evenTile89Idx : ℕ :=
  0x9d3664b95264478d16243850603f

/-- The certified block outputs of tile 89, precomputed (`precomputed%`). -/
def evenTile89 : ℕ := precomputed% 55984 0x7a2717dadc40f6de
  computed_nat% (tileCert 25 9 28992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 16 evenTile89Idx))

/-- The stored even tile `89` equals `tileCert` for row group `9`. Its column list
`evenTile89Idx` has length `16` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `28992` bits. -/
theorem evenTile89_eq : evenTile89 = tileCert 25 9 28992 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 16 evenTile89Idx) := by
  cega [fast]

/-- The column group indices of tile 90, in slots of `7` bits. -/
def evenTile90Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f

/-- The certified block outputs of tile 90, precomputed (`precomputed%`). -/
def evenTile90 : ℕ := precomputed% 23008 0xc3ddfb8612e6b030
  computed_nat% (tileCert 25 8 11392 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 17 evenTile90Idx))

/-- The stored even tile `90` equals `tileCert` for row group `9`. Its column list
`evenTile90Idx` has length `17` in `7`-bit slots; the stride is `25`, the halving
depth `8` and the block width `11392` bits. -/
theorem evenTile90_eq : evenTile90 = tileCert 25 8 11392 evenNodeRowE (evenGroup 9)
    (tileInput evenGroup 9 17 evenTile90Idx) := by
  cega [fast]

/-- The column group indices of tile 91, in slots of `7` bits. -/
def evenTile91Idx : ℕ :=
  0x78e1a3058a

/-- The certified block outputs of tile 91, precomputed (`precomputed%`). -/
def evenTile91 : ℕ := precomputed% 24720 0x7d4a7ccecf9dfedc
  computed_nat% (tileCert 24 10 33984 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 6 evenTile91Idx))

/-- The stored even tile `91` equals `tileCert` for row group `10`. Its column list
`evenTile91Idx` has length `6` in `7`-bit slots; the stride is `24`, the halving
depth `10` and the block width `33984` bits. -/
theorem evenTile91_eq : evenTile91 = tileCert 24 10 33984 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 6 evenTile91Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
