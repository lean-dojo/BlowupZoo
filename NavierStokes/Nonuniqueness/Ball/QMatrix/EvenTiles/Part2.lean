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
# Tiles 23 to 33 of the even compensation pairing

The blocks of row groups 2 to 3 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 23, in slots of `7` bits. -/
def evenTile23Idx : ℕ :=
  0xa1220386

/-- The certified block outputs of tile 23, precomputed (`precomputed%`). -/
def evenTile23 : ℕ := precomputed% 31368 0x89e50cc23f113b67
  computed_nat% (tileCert 31 10 51776 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 5 evenTile23Idx))

/-- The stored even tile `23` equals `tileCert` for row group `2`. Its column list
`evenTile23Idx` has length `5` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `51776` bits. -/
theorem evenTile23_eq : evenTile23 = tileCert 31 10 51776 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 5 evenTile23Idx) := by
  cega [fast]

/-- The column group indices of tile 24, in slots of `7` bits. -/
def evenTile24Idx : ℕ :=
  0xf1c3460b

/-- The certified block outputs of tile 24, precomputed (`precomputed%`). -/
def evenTile24 : ℕ := precomputed% 25416 0x6c9c151de1e24a4c
  computed_nat% (tileCert 31 10 41856 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 5 evenTile24Idx))

/-- The stored even tile `24` equals `tileCert` for row group `2`. Its column list
`evenTile24Idx` has length `5` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `41856` bits. -/
theorem evenTile24_eq : evenTile24 = tileCert 31 10 41856 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 5 evenTile24Idx) := by
  cega [fast]

/-- The column group indices of tile 25, in slots of `7` bits. -/
def evenTile25Idx : ℕ :=
  0xa942648890

/-- The certified block outputs of tile 25, precomputed (`precomputed%`). -/
def evenTile25 : ℕ := precomputed% 24696 0x6509cd1995d8ff69
  computed_nat% (tileCert 31 10 33920 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 6 evenTile25Idx))

/-- The stored even tile `25` equals `tileCert` for row group `2`. Its column list
`evenTile25Idx` has length `6` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `33920` bits. -/
theorem evenTile25_eq : evenTile25 = tileCert 31 10 33920 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 6 evenTile25Idx) := by
  cega [fast]

/-- The column group indices of tile 26, in slots of `7` bits. -/
def evenTile26Idx : ℕ :=
  0x3a70d9a3260b96

/-- The certified block outputs of tile 26, precomputed (`precomputed%`). -/
def evenTile26 : ℕ := precomputed% 24744 0x408447a9bb82627e
  computed_nat% (tileCert 31 9 25984 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 8 evenTile26Idx))

/-- The stored even tile `26` equals `tileCert` for row group `2`. Its column list
`evenTile26Idx` has length `8` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `25984` bits. -/
theorem evenTile26_eq : evenTile26 = tileCert 31 9 25984 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 8 evenTile26Idx) := by
  cega [fast]

/-- The column group indices of tile 27, in slots of `7` bits. -/
def evenTile27Idx : ℕ :=
  0x13a64a911a24280f9e

/-- The certified block outputs of tile 27, precomputed (`precomputed%`). -/
def evenTile27 : ℕ := precomputed% 18840 0x7562d296eb7a6f5f
  computed_nat% (tileCert 31 8 16064 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 10 evenTile27Idx))

/-- The stored even tile `27` equals `tileCert` for row group `2`. Its column list
`evenTile27Idx` has length `10` in `7`-bit slots; the stride is `31`, the halving
depth `8` and the block width `16064` bits. -/
theorem evenTile27_eq : evenTile27 = tileCert 31 8 16064 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 10 evenTile27Idx) := by
  cega [fast]

/-- The column group indices of tile 28, in slots of `7` bits. -/
def evenTile28Idx : ℕ :=
  0xd19b25eb96ac56a94a8

/-- The certified block outputs of tile 28, precomputed (`precomputed%`). -/
def evenTile28 : ℕ := precomputed% 78880 0x180c6cb931fc7235
  computed_nat% (tileCert 31 10 57728 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 11 evenTile28Idx))

/-- The stored even tile `28` equals `tileCert` for row group `2`. Its column list
`evenTile28Idx` has length `11` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `57728` bits. -/
theorem evenTile28_eq : evenTile28 = tileCert 31 10 57728 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 11 evenTile28Idx) := by
  cega [fast]

/-- The column group indices of tile 29, in slots of `7` bits. -/
def evenTile29Idx : ℕ :=
  0x1f3d78edd3970ddb35

/-- The certified block outputs of tile 29, precomputed (`precomputed%`). -/
def evenTile29 : ℕ := precomputed% 65216 0x02c137b74d6963ec
  computed_nat% (tileCert 31 10 53760 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 10 evenTile29Idx))

/-- The stored even tile `29` equals `tileCert` for row group `2`. Its column list
`evenTile29Idx` has length `10` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `53760` bits. -/
theorem evenTile29_eq : evenTile29 = tileCert 31 10 53760 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 10 evenTile29Idx) := by
  cega [fast]

/-- The column group indices of tile 30, in slots of `7` bits. -/
def evenTile30Idx : ℕ :=
  0x264b95264478d16243850603f

/-- The certified block outputs of tile 30, precomputed (`precomputed%`). -/
def evenTile30 : ℕ := precomputed% 60600 0xd242e08598bc4097
  computed_nat% (tileCert 31 10 35904 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 14 evenTile30Idx))

/-- The stored even tile `30` equals `tileCert` for row group `2`. Its column list
`evenTile30Idx` has length `14` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `35904` bits. -/
theorem evenTile30_eq : evenTile30 = tileCert 31 10 35904 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 14 evenTile30Idx) := by
  cega [fast]

/-- The column group indices of tile 31, in slots of `7` bits. -/
def evenTile31Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d

/-- The certified block outputs of tile 31, precomputed (`precomputed%`). -/
def evenTile31 : ℕ := precomputed% 36416 0xdf0f3f72f642a6b7
  computed_nat% (tileCert 31 8 16064 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 19 evenTile31Idx))

/-- The stored even tile `31` equals `tileCert` for row group `2`. Its column list
`evenTile31Idx` has length `19` in `7`-bit slots; the stride is `31`, the halving
depth `8` and the block width `16064` bits. -/
theorem evenTile31_eq : evenTile31 = tileCert 31 8 16064 evenNodeRowE (evenGroup 2)
    (tileInput evenGroup 2 19 evenTile31Idx) := by
  cega [fast]

/-- The column group indices of tile 32, in slots of `7` bits. -/
def evenTile32Idx : ℕ :=
  0xc14203

/-- The certified block outputs of tile 32, precomputed (`precomputed%`). -/
def evenTile32 : ℕ := precomputed% 26496 0xb5b2958443fd3132
  computed_nat% (tileCert 30 10 53952 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 4 evenTile32Idx))

/-- The stored even tile `32` equals `tileCert` for row group `3`. Its column list
`evenTile32Idx` has length `4` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem evenTile32_eq : evenTile32 = tileCert 30 10 53952 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 4 evenTile32Idx) := by
  cega [fast]

/-- The column group indices of tile 33, in slots of `7` bits. -/
def evenTile33Idx : ℕ :=
  0xb1424407

/-- The certified block outputs of tile 33, precomputed (`precomputed%`). -/
def evenTile33 : ℕ := precomputed% 29160 0x668bae6d636c18c8
  computed_nat% (tileCert 30 10 48192 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 5 evenTile33Idx))

/-- The stored even tile `33` equals `tileCert` for row group `3`. Its column list
`evenTile33Idx` has length `5` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `48192` bits. -/
theorem evenTile33_eq : evenTile33 = tileCert 30 10 48192 evenNodeRowE (evenGroup 3)
    (tileInput evenGroup 3 5 evenTile33Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
