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
# Tiles 0 to 10 of the even compensation pairing

The blocks of row group 0 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 0, in slots of `7` bits. -/
def evenTile0Idx : ℕ :=
  0x608080

/-- The certified block outputs of tile 0, precomputed (`precomputed%`). -/
def evenTile0 : ℕ := precomputed% 32040 0xd1563fd1c2fabd66
  computed_nat% (tileCert 33 10 65664 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 4 evenTile0Idx))

/-- The stored even tile `0` equals `tileCert` for row group `0`. Its column list
`evenTile0Idx` has length `4` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `65664` bits. -/
theorem evenTile0_eq : evenTile0 = tileCert 33 10 65664 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 4 evenTile0Idx) := by
  cega [fast]

/-- The column group indices of tile 1, in slots of `7` bits. -/
def evenTile1Idx : ℕ :=
  0xe18284

/-- The certified block outputs of tile 1, precomputed (`precomputed%`). -/
def evenTile1 : ℕ := precomputed% 28872 0x85ac7cdcf5019826
  computed_nat% (tileCert 33 10 59328 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 4 evenTile1Idx))

/-- The stored even tile `1` equals `tileCert` for row group `0`. Its column list
`evenTile1Idx` has length `4` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `59328` bits. -/
theorem evenTile1_eq : evenTile1 = tileCert 33 10 59328 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 4 evenTile1Idx) := by
  cega [fast]

/-- The column group indices of tile 2, in slots of `7` bits. -/
def evenTile2Idx : ℕ :=
  0xc1628488

/-- The certified block outputs of tile 2, precomputed (`precomputed%`). -/
def evenTile2 : ℕ := precomputed% 30744 0xf32102c5fd47d60f
  computed_nat% (tileCert 33 10 50880 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 5 evenTile2Idx))

/-- The stored even tile `2` equals `tileCert` for row group `0`. Its column list
`evenTile2Idx` has length `5` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `50880` bits. -/
theorem evenTile2_eq : evenTile2 = tileCert 33 10 50880 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 5 evenTile2Idx) := by
  cega [fast]

/-- The column group indices of tile 3, in slots of `7` bits. -/
def evenTile3Idx : ℕ :=
  0x11203c70d

/-- The certified block outputs of tile 3, precomputed (`precomputed%`). -/
def evenTile3 : ℕ := precomputed% 25464 0x78fd1c74ac8b4b1c
  computed_nat% (tileCert 33 10 42432 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 5 evenTile3Idx))

/-- The stored even tile `3` equals `tileCert` for row group `0`. Its column list
`evenTile3Idx` has length `5` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `42432` bits. -/
theorem evenTile3_eq : evenTile3 = tileCert 33 10 42432 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 5 evenTile3Idx) := by
  cega [fast]

/-- The column group indices of tile 4, in slots of `7` bits. -/
def evenTile4Idx : ℕ :=
  0xb962a50992

/-- The certified block outputs of tile 4, precomputed (`precomputed%`). -/
def evenTile4 : ℕ := precomputed% 24432 0x2b2e93965c4958bd
  computed_nat% (tileCert 33 10 33984 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 6 evenTile4Idx))

/-- The stored even tile `4` equals `tileCert` for row group `0`. Its column list
`evenTile4Idx` has length `6` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `33984` bits. -/
theorem evenTile4_eq : evenTile4 = tileCert 33 10 33984 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 6 evenTile4Idx) := by
  cega [fast]

/-- The column group indices of tile 5, in slots of `7` bits. -/
def evenTile5Idx : ℕ :=
  0x3e78e9c3668c98

/-- The certified block outputs of tile 5, precomputed (`precomputed%`). -/
def evenTile5 : ℕ := precomputed% 22368 0x9a934493dccb8691
  computed_nat% (tileCert 33 9 23424 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 8 evenTile5Idx))

/-- The stored even tile `5` equals `tileCert` for row group `0`. Its column list
`evenTile5Idx` has length `8` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `23424` bits. -/
theorem evenTile5_eq : evenTile5 = tileCert 33 9 23424 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 8 evenTile5Idx) := by
  cega [fast]

/-- The column group indices of tile 6, in slots of `7` bits. -/
def evenTile6Idx : ℕ :=
  0x14a84e992a446890a0

/-- The certified block outputs of tile 6, precomputed (`precomputed%`). -/
def evenTile6 : ℕ := precomputed% 15024 0xabc85e9a6ff89449
  computed_nat% (tileCert 33 8 12864 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 10 evenTile6Idx))

/-- The stored even tile `6` equals `tileCert` for row group `0`. Its column list
`evenTile6Idx` has length `10` in `7`-bit slots; the stride is `33`, the halving
depth `8` and the block width `12864` bits. -/
theorem evenTile6_eq : evenTile6 = tileCert 33 8 12864 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 10 evenTile6Idx) := by
  cega [fast]

/-- The column group indices of tile 7, in slots of `7` bits. -/
def evenTile7Idx : ℕ :=
  0x19b262c17ae5ab15aa

/-- The certified block outputs of tile 7, precomputed (`precomputed%`). -/
def evenTile7 : ℕ := precomputed% 81288 0x116b18eeb5ad56a7
  computed_nat% (tileCert 33 10 65664 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 10 evenTile7Idx))

/-- The stored even tile `7` equals `tileCert` for row group `0`. Its column list
`evenTile7Idx` has length `10` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `65664` bits. -/
theorem evenTile7_eq : evenTile7 = tileCert 33 10 65664 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 10 evenTile7Idx) := by
  cega [fast]

/-- The column group indices of tile 8, in slots of `7` bits. -/
def evenTile8Idx : ℕ :=
  0x1ebc76e9cb86ed9ab4

/-- The certified block outputs of tile 8, precomputed (`precomputed%`). -/
def evenTile8 : ℕ := precomputed% 69672 0x2f0988e7e149f87f
  computed_nat% (tileCert 33 10 57216 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 10 evenTile8Idx))

/-- The stored even tile `8` equals `tileCert` for row group `0`. Its column list
`evenTile8Idx` has length `10` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `57216` bits. -/
theorem evenTile8_eq : evenTile8 = tileCert 33 10 57216 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 10 evenTile8Idx) := by
  cega [fast]

/-- The column group indices of tile 9, in slots of `7` bits. -/
def evenTile9Idx : ℕ :=
  0x4a93223c68b121c28301fbe

/-- The certified block outputs of tile 9, precomputed (`precomputed%`). -/
def evenTile9 : ℕ := precomputed% 63144 0xf7782c13f88050ce
  computed_nat% (tileCert 33 10 40320 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 13 evenTile9Idx))

/-- The stored even tile `9` equals `tileCert` for row group `0`. Its column list
`evenTile9Idx` has length `13` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `40320` bits. -/
theorem evenTile9_eq : evenTile9 = tileCert 33 10 40320 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 13 evenTile9Idx) := by
  cega [fast]

/-- The column group indices of tile 10, in slots of `7` bits. -/
def evenTile10Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f9d3664b

/-- The certified block outputs of tile 10, precomputed (`precomputed%`). -/
def evenTile10 : ℕ := precomputed% 48288 0x77a406b3aae3c97b
  computed_nat% (tileCert 33 9 19200 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 21 evenTile10Idx))

/-- The stored even tile `10` equals `tileCert` for row group `0`. Its column list
`evenTile10Idx` has length `21` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `19200` bits. -/
theorem evenTile10_eq : evenTile10 = tileCert 33 9 19200 evenNodeRowE (evenGroup 0)
    (tileInput evenGroup 0 21 evenTile10Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
