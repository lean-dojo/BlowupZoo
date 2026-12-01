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
# Tiles 11 to 22 of the even compensation pairing

The blocks of row groups 1 to 2 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 11, in slots of `7` bits. -/
def evenTile11Idx : ℕ :=
  0x80c101

/-- The certified block outputs of tile 11, precomputed (`precomputed%`). -/
def evenTile11 : ℕ := precomputed% 30304 0xdc228b7bcaeb78d6
  computed_nat% (tileCert 32 10 61632 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 4 evenTile11Idx))

/-- The stored even tile `11` equals `tileCert` for row group `1`. Its column list
`evenTile11Idx` has length `4` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `61632` bits. -/
theorem evenTile11_eq : evenTile11 = tileCert 32 10 61632 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 4 evenTile11Idx) := by
  cega [fast]

/-- The column group indices of tile 12, in slots of `7` bits. -/
def evenTile12Idx : ℕ :=
  0x101c305

/-- The certified block outputs of tile 12, precomputed (`precomputed%`). -/
def evenTile12 : ℕ := precomputed% 26976 0xf19a2c5afa3c43b2
  computed_nat% (tileCert 32 10 55488 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 4 evenTile12Idx))

/-- The stored even tile `12` equals `tileCert` for row group `1`. Its column list
`evenTile12Idx` has length `4` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `55488` bits. -/
theorem evenTile12_eq : evenTile12 = tileCert 32 10 55488 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 4 evenTile12Idx) := by
  cega [fast]

/-- The column group indices of tile 13, in slots of `7` bits. -/
def evenTile13Idx : ℕ :=
  0xd182c509

/-- The certified block outputs of tile 13, precomputed (`precomputed%`). -/
def evenTile13 : ℕ := precomputed% 28792 0x79dfa416645fc997
  computed_nat% (tileCert 32 10 47296 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 5 evenTile13Idx))

/-- The stored even tile `13` equals `tileCert` for row group `1`. Its column list
`evenTile13Idx` has length `5` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `47296` bits. -/
theorem evenTile13_eq : evenTile13 = tileCert 32 10 47296 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 5 evenTile13Idx) := by
  cega [fast]

/-- The column group indices of tile 14, in slots of `7` bits. -/
def evenTile14Idx : ℕ :=
  0x992224078e

/-- The certified block outputs of tile 14, precomputed (`precomputed%`). -/
def evenTile14 : ℕ := precomputed% 28304 0xc9925a42f2dabe9b
  computed_nat% (tileCert 32 10 39104 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 6 evenTile14Idx))

/-- The stored even tile `14` equals `tileCert` for row group `1`. Its column list
`evenTile14Idx` has length `6` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `39104` bits. -/
theorem evenTile14_eq : evenTile14 = tileCert 32 10 39104 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 6 evenTile14Idx) := by
  cega [fast]

/-- The column group indices of tile 15, in slots of `7` bits. -/
def evenTile15Idx : ℕ :=
  0x68c982e58a94

/-- The certified block outputs of tile 15, precomputed (`precomputed%`). -/
def evenTile15 : ℕ := precomputed% 24232 0x720b5b54f60c04fc
  computed_nat% (tileCert 32 9 28864 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 7 evenTile15Idx))

/-- The stored even tile `15` equals `tileCert` for row group `1`. Its column list
`evenTile15Idx` has length `7` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `28864` bits. -/
theorem evenTile15_eq : evenTile15 = tileCert 32 9 28864 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 7 evenTile15Idx) := by
  cega [fast]

/-- The column group indices of tile 16, in slots of `7` bits. -/
def evenTile16Idx : ℕ :=
  0x23448501f3c74e1b

/-- The certified block outputs of tile 16, precomputed (`precomputed%`). -/
def evenTile16 : ℕ := precomputed% 19928 0x88bc115e0ef2e1f8
  computed_nat% (tileCert 32 9 18624 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 9 evenTile16Idx))

/-- The stored even tile `16` equals `tileCert` for row group `1`. Its column list
`evenTile16Idx` has length `9` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile16_eq : evenTile16 = tileCert 32 9 18624 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 9 evenTile16Idx) := by
  cega [fast]

/-- The column group indices of tile 17, in slots of `7` bits. -/
def evenTile17Idx : ℕ :=
  0x5eb96ac56a94a84e992a4

/-- The certified block outputs of tile 17, precomputed (`precomputed%`). -/
def evenTile17 : ℕ := precomputed% 11808 0x7c1dc795973b4b03
  computed_nat% (tileCert 32 7 8384 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 12 evenTile17Idx))

/-- The stored even tile `17` equals `tileCert` for row group `1`. Its column list
`evenTile17Idx` has length `12` in `7`-bit slots; the stride is `32`, the halving
depth `7` and the block width `8384` bits. -/
theorem evenTile17_eq : evenTile17 = tileCert 32 7 8384 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 12 evenTile17Idx) := by
  cega [fast]

/-- The column group indices of tile 18, in slots of `7` bits. -/
def evenTile18Idx : ℕ :=
  0x3970ddb3568cd931

/-- The certified block outputs of tile 18, precomputed (`precomputed%`). -/
def evenTile18 : ℕ := precomputed% 67544 0x488d4cf17be599f9
  computed_nat% (tileCert 32 10 61632 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 9 evenTile18Idx))

/-- The stored even tile `18` equals `tileCert` for row group `1`. Its column list
`evenTile18Idx` has length `9` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `61632` bits. -/
theorem evenTile18_eq : evenTile18 = tileCert 32 10 61632 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 9 evenTile18Idx) := by
  cega [fast]

/-- The column group indices of tile 19, in slots of `7` bits. -/
def evenTile19Idx : ℕ :=
  0x8b121c28301fbe7af1dba

/-- The certified block outputs of tile 19, precomputed (`precomputed%`). -/
def evenTile19 : ℕ := precomputed% 65568 0x1753cfea9c379ff9
  computed_nat% (tileCert 32 10 45248 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 12 evenTile19Idx))

/-- The stored even tile `19` equals `tileCert` for row group `1`. Its column list
`evenTile19Idx` has length `12` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `45248` bits. -/
theorem evenTile19_eq : evenTile19 = tileCert 32 10 45248 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 12 evenTile19Idx) := by
  cega [fast]

/-- The column group indices of tile 20, in slots of `7` bits. -/
def evenTile20Idx : ℕ :=
  0x2bd6ab529d2a3427ce9b325ca93223c6

/-- The certified block outputs of tile 20, precomputed (`precomputed%`). -/
def evenTile20 : ℕ := precomputed% 57776 0xb5dd748a3a0fae8f
  computed_nat% (tileCert 32 9 26816 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 18 evenTile20Idx))

/-- The stored even tile `20` equals `tileCert` for row group `1`. Its column list
`evenTile20Idx` has length `18` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `26816` bits. -/
theorem evenTile20_eq : evenTile20 = tileCert 32 9 26816 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 18 evenTile20Idx) := by
  cega [fast]

/-- The column group indices of tile 21, in slots of `7` bits. -/
def evenTile21Idx : ℕ :=
  0xbf7aedcb76acd8

/-- The certified block outputs of tile 21, precomputed (`precomputed%`). -/
def evenTile21 : ℕ := precomputed% 5824 0xfb313a5b7f90cfe7
  computed_nat% (tileCert 32 7 6336 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 8 evenTile21Idx))

/-- The stored even tile `21` equals `tileCert` for row group `1`. Its column list
`evenTile21Idx` has length `8` in `7`-bit slots; the stride is `32`, the halving
depth `7` and the block width `6336` bits. -/
theorem evenTile21_eq : evenTile21 = tileCert 32 7 6336 evenNodeRowE (evenGroup 1)
    (tileInput evenGroup 1 8 evenTile21Idx) := by
  cega [fast]

/-- The column group indices of tile 22, in slots of `7` bits. -/
def evenTile22Idx : ℕ :=
  0xa10182

/-- The certified block outputs of tile 22, precomputed (`precomputed%`). -/
def evenTile22 : ℕ := precomputed% 28368 0x09721b2529c68deb
  computed_nat% (tileCert 31 10 57728 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 4 evenTile22Idx))

/-- The stored even tile `22` equals `tileCert` for row group `2`. Its column list
`evenTile22Idx` has length `4` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `57728` bits. -/
theorem evenTile22_eq : evenTile22 = tileCert 31 10 57728 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 4 evenTile22Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
