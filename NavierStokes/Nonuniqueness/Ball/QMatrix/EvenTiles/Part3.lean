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
# Tiles 34 to 45 of the even compensation pairing

The blocks of row groups 3 to 4 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 34, in slots of `7` bits. -/
def evenTile34Idx : ℕ :=
  0x8901e3868c

/-- The certified block outputs of tile 34, precomputed (`precomputed%`). -/
def evenTile34 : ℕ := precomputed% 27984 0xc6e2269b77cb2b53
  computed_nat% (tileCert 30 10 38592 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 6 evenTile34Idx))

/-- The stored even tile `34` equals `tileCert` for row group `3`. Its column list
`evenTile34Idx` has length `6` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `38592` bits. -/
theorem evenTile34_eq : evenTile34 = tileCert 30 10 38592 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 6 evenTile34Idx) := by
  cega [fast]

/-- The column group indices of tile 35, in slots of `7` bits. -/
def evenTile35Idx : ℕ :=
  0x60b962a50992

/-- The certified block outputs of tile 35, precomputed (`precomputed%`). -/
def evenTile35 : ℕ := precomputed% 25848 0xc131b6f4dd5578e5
  computed_nat% (tileCert 30 9 30912 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 7 evenTile35Idx))

/-- The stored even tile `35` equals `tileCert` for row group `3`. Its column list
`evenTile35Idx` has length `7` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `30912` bits. -/
theorem evenTile35_eq : evenTile35 = tileCert 30 9 30912 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 7 evenTile35Idx) := by
  cega [fast]

/-- The column group indices of tile 36, in slots of `7` bits. -/
def evenTile36Idx : ℕ :=
  0x407cf1d386cd19

/-- The certified block outputs of tile 36, precomputed (`precomputed%`). -/
def evenTile36 : ℕ := precomputed% 20112 0x5fb20399c2fb529f
  computed_nat% (tileCert 30 9 21312 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 8 evenTile36Idx))

/-- The stored even tile `36` equals `tileCert` for row group `3`. Its column list
`evenTile36Idx` has length `8` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `21312` bits. -/
theorem evenTile36_eq : evenTile36 = tileCert 30 9 21312 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 8 evenTile36Idx) := by
  cega [fast]

/-- The column group indices of tile 37, in slots of `7` bits. -/
def evenTile37Idx : ℕ :=
  0xad529509d325488d121

/-- The certified block outputs of tile 37, precomputed (`precomputed%`). -/
def evenTile37 : ℕ := precomputed% 14904 0x4c605c013fb0be33
  computed_nat% (tileCert 30 8 11712 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 11 evenTile37Idx))

/-- The stored even tile `37` equals `tileCert` for row group `3`. Its column list
`evenTile37Idx` has length `11` in `7`-bit slots; the stride is `30`, the halving
depth `8` and the block width `11712` bits. -/
theorem evenTile37_eq : evenTile37 = tileCert 30 8 11712 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 11 evenTile37Idx) := by
  cega [fast]

/-- The column group indices of tile 38, in slots of `7` bits. -/
def evenTile38Idx : ℕ :=
  0xe5c376cd5a335eb96ac

/-- The certified block outputs of tile 38, precomputed (`precomputed%`). -/
def evenTile38 : ℕ := precomputed% 72984 0xcecaabe9e0ba4ef8
  computed_nat% (tileCert 30 10 53952 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 11 evenTile38Idx))

/-- The stored even tile `38` equals `tileCert` for row group `3`. Its column list
`evenTile38Idx` has length `11` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem evenTile38_eq : evenTile38 = tileCert 30 10 53952 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 11 evenTile38Idx) := by
  cega [fast]

/-- The column group indices of tile 39, in slots of `7` bits. -/
def evenTile39Idx : ℕ :=
  0x8b121c28301fbe7af1dba

/-- The certified block outputs of tile 39, precomputed (`precomputed%`). -/
def evenTile39 : ℕ := precomputed% 61488 0xd4b1f5a0ee8802c4
  computed_nat% (tileCert 30 10 42432 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 12 evenTile39Idx))

/-- The stored even tile `39` equals `tileCert` for row group `3`. Its column list
`evenTile39Idx` has length `12` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `42432` bits. -/
theorem evenTile39_eq : evenTile39 = tileCert 30 10 42432 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 12 evenTile39Idx) := by
  cega [fast]

/-- The column group indices of tile 40, in slots of `7` bits. -/
def evenTile40Idx : ℕ :=
  0x2bd6ab529d2a3427ce9b325ca93223c6

/-- The certified block outputs of tile 40, precomputed (`precomputed%`). -/
def evenTile40 : ℕ := precomputed% 54192 0x21d52fdd053da654
  computed_nat% (tileCert 30 9 25152 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 18 evenTile40Idx))

/-- The stored even tile `40` equals `tileCert` for row group `3`. Its column list
`evenTile40Idx` has length `18` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `25152` bits. -/
theorem evenTile40_eq : evenTile40 = tileCert 30 9 25152 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 18 evenTile40Idx) := by
  cega [fast]

/-- The column group indices of tile 41, in slots of `7` bits. -/
def evenTile41Idx : ℕ :=
  0xbf7aedcb76acd8

/-- The certified block outputs of tile 41, precomputed (`precomputed%`). -/
def evenTile41 : ℕ := precomputed% 5472 0x4e28cca05988d605
  computed_nat% (tileCert 30 7 5952 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 8 evenTile41Idx))

/-- The stored even tile `41` equals `tileCert` for row group `3`. Its column list
`evenTile41Idx` has length `8` in `7`-bit slots; the stride is `30`, the halving
depth `7` and the block width `5952` bits. -/
theorem evenTile41_eq : evenTile41 = tileCert 30 7 5952 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 8 evenTile41Idx) := by
  cega [fast]

/-- The column group indices of tile 42, in slots of `7` bits. -/
def evenTile42Idx : ℕ :=
  0x80e18284

/-- The certified block outputs of tile 42, precomputed (`precomputed%`). -/
def evenTile42 : ℕ := precomputed% 32760 0x10ddd1796442ef85
  computed_nat% (tileCert 30 10 53952 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 5 evenTile42Idx))

/-- The stored even tile `42` equals `tileCert` for row group `4`. Its column list
`evenTile42Idx` has length `5` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem evenTile42_eq : evenTile42 = tileCert 30 10 53952 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 5 evenTile42Idx) := by
  cega [fast]

/-- The column group indices of tile 43, in slots of `7` bits. -/
def evenTile43Idx : ℕ :=
  0xd182c509

/-- The certified block outputs of tile 43, precomputed (`precomputed%`). -/
def evenTile43 : ℕ := precomputed% 27000 0x2bd2cd0056fe167c
  computed_nat% (tileCert 30 10 44352 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 5 evenTile43Idx))

/-- The stored even tile `43` equals `tileCert` for row group `4`. Its column list
`evenTile43Idx` has length `5` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `44352` bits. -/
theorem evenTile43_eq : evenTile43 = tileCert 30 10 44352 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 5 evenTile43Idx) := by
  cega [fast]

/-- The column group indices of tile 44, in slots of `7` bits. -/
def evenTile44Idx : ℕ :=
  0x992224078e

/-- The certified block outputs of tile 44, precomputed (`precomputed%`). -/
def evenTile44 : ℕ := precomputed% 26544 0x7dc27a49819ee244
  computed_nat% (tileCert 30 10 36672 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 6 evenTile44Idx))

/-- The stored even tile `44` equals `tileCert` for row group `4`. Its column list
`evenTile44Idx` has length `6` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `36672` bits. -/
theorem evenTile44_eq : evenTile44 = tileCert 30 10 36672 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 6 evenTile44Idx) := by
  cega [fast]

/-- The column group indices of tile 45, in slots of `7` bits. -/
def evenTile45Idx : ℕ :=
  0x68c982e58a94

/-- The certified block outputs of tile 45, precomputed (`precomputed%`). -/
def evenTile45 : ℕ := precomputed% 22728 0x56fd5cc5f3ac2121
  computed_nat% (tileCert 30 9 27072 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 7 evenTile45Idx))

/-- The stored even tile `45` equals `tileCert` for row group `4`. Its column list
`evenTile45Idx` has length `7` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `27072` bits. -/
theorem evenTile45_eq : evenTile45 = tileCert 30 9 27072 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 7 evenTile45Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
