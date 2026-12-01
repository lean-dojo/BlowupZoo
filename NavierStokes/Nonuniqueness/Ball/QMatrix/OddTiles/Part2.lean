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
# Tiles 22 to 33 of the odd compensation pairing

The blocks of row groups 2 to 3 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 22, in slots of `7` bits. -/
def oddTile22Idx : ℕ :=
  0xa10182

/-- The certified block outputs of tile 22, precomputed (`precomputed%`). -/
def oddTile22 : ℕ := precomputed% 30048 0x3b3df652b0f39b99
  computed_nat% (tileCert 32 10 61632 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 4 oddTile22Idx))

/-- The stored odd tile `22` equals `tileCert` for row group `2`. Its column list
`oddTile22Idx` has length `4` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `61632` bits. -/
theorem oddTile22_eq : oddTile22 = tileCert 32 10 61632 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 4 oddTile22Idx) := by
  cega [fast]

/-- The column group indices of tile 23, in slots of `7` bits. -/
def oddTile23Idx : ℕ :=
  0xa1220386

/-- The certified block outputs of tile 23, precomputed (`precomputed%`). -/
def oddTile23 : ℕ := precomputed% 32632 0x941582a5a4c5a0db
  computed_nat% (tileCert 32 10 53440 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 5 oddTile23Idx))

/-- The stored odd tile `23` equals `tileCert` for row group `2`. Its column list
`oddTile23Idx` has length `5` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `53440` bits. -/
theorem oddTile23_eq : oddTile23 = tileCert 32 10 53440 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 5 oddTile23Idx) := by
  cega [fast]

/-- The column group indices of tile 24, in slots of `7` bits. -/
def oddTile24Idx : ℕ :=
  0xf1c3460b

/-- The certified block outputs of tile 24, precomputed (`precomputed%`). -/
def oddTile24 : ℕ := precomputed% 27256 0x26bd7e88dc1afc31
  computed_nat% (tileCert 32 10 45248 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 5 oddTile24Idx))

/-- The stored odd tile `24` equals `tileCert` for row group `2`. Its column list
`oddTile24Idx` has length `5` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `45248` bits. -/
theorem oddTile24_eq : oddTile24 = tileCert 32 10 45248 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 5 oddTile24Idx) := by
  cega [fast]

/-- The column group indices of tile 25, in slots of `7` bits. -/
def oddTile25Idx : ℕ :=
  0xa942648890

/-- The certified block outputs of tile 25, precomputed (`precomputed%`). -/
def oddTile25 : ℕ := precomputed% 26768 0xdd083d0a7398f528
  computed_nat% (tileCert 32 10 37056 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 6 oddTile25Idx))

/-- The stored odd tile `25` equals `tileCert` for row group `2`. Its column list
`oddTile25Idx` has length `6` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `37056` bits. -/
theorem oddTile25_eq : oddTile25 = tileCert 32 10 37056 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 6 oddTile25Idx) := by
  cega [fast]

/-- The column group indices of tile 26, in slots of `7` bits. -/
def oddTile26Idx : ℕ :=
  0x70d9a3260b96

/-- The certified block outputs of tile 26, precomputed (`precomputed%`). -/
def oddTile26 : ℕ := precomputed% 22440 0xeab689f3e9c6a7fb
  computed_nat% (tileCert 32 9 26816 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 7 oddTile26Idx))

/-- The stored odd tile `26` equals `tileCert` for row group `2`. Its column list
`oddTile26Idx` has length `7` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `26816` bits. -/
theorem oddTile26_eq : oddTile26 = tileCert 32 9 26816 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 7 oddTile26Idx) := by
  cega [fast]

/-- The column group indices of tile 27, in slots of `7` bits. -/
def oddTile27Idx : ℕ :=
  0x25488d121407cf1d

/-- The certified block outputs of tile 27, precomputed (`precomputed%`). -/
def oddTile27 : ℕ := precomputed% 19672 0xa5583229ea1f80b1
  computed_nat% (tileCert 32 9 18624 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 9 oddTile27Idx))

/-- The stored odd tile `27` equals `tileCert` for row group `2`. Its column list
`oddTile27Idx` has length `9` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `18624` bits. -/
theorem oddTile27_eq : oddTile27 = tileCert 32 9 18624 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 9 oddTile27Idx) := by
  cega [fast]

/-- The column group indices of tile 28, in slots of `7` bits. -/
def oddTile28Idx : ℕ :=
  0xc57ae5ab15aa52a13a6

/-- The certified block outputs of tile 28, precomputed (`precomputed%`). -/
def oddTile28 : ℕ := precomputed% 84744 0xf556af9f54420399
  computed_nat% (tileCert 32 10 61632 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 11 oddTile28Idx))

/-- The stored odd tile `28` equals `tileCert` for row group `2`. Its column list
`oddTile28Idx` has length `11` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `61632` bits. -/
theorem oddTile28_eq : oddTile28 = tileCert 32 10 61632 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 11 oddTile28Idx) := by
  cega [fast]

/-- The column group indices of tile 29, in slots of `7` bits. -/
def oddTile29Idx : ℕ :=
  0x3a72e1bb66ad19b2

/-- The certified block outputs of tile 29, precomputed (`precomputed%`). -/
def oddTile29 : ℕ := precomputed% 65240 0x6a74833d9a23344f
  computed_nat% (tileCert 32 10 59584 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 9 oddTile29Idx))

/-- The stored odd tile `29` equals `tileCert` for row group `2`. Its column list
`oddTile29Idx` has length `9` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `59584` bits. -/
theorem oddTile29_eq : oddTile29 = tileCert 32 10 59584 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 9 oddTile29Idx) := by
  cega [fast]

/-- The column group indices of tile 30, in slots of `7` bits. -/
def oddTile30Idx : ℕ :=
  0x8d16243850603f7cf5e3b

/-- The certified block outputs of tile 30, precomputed (`precomputed%`). -/
def oddTile30 : ℕ := precomputed% 62496 0xb71ec99cd4921136
  computed_nat% (tileCert 32 10 43200 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 12 oddTile30Idx))

/-- The stored odd tile `30` equals `tileCert` for row group `2`. Its column list
`oddTile30Idx` has length `12` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `43200` bits. -/
theorem oddTile30_eq : oddTile30 = tileCert 32 10 43200 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 12 oddTile30Idx) := by
  cega [fast]

/-- The column group indices of tile 31, in slots of `7` bits. -/
def oddTile31Idx : ℕ :=
  0x166c57ad56a53a54684f9d3664b9526447

/-- The certified block outputs of tile 31, precomputed (`precomputed%`). -/
def oddTile31 : ℕ := precomputed% 56264 0x37c51e394fca9f0a
  computed_nat% (tileCert 32 9 24768 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 19 oddTile31Idx))

/-- The stored odd tile `31` equals `tileCert` for row group `2`. Its column list
`oddTile31Idx` has length `19` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `24768` bits. -/
theorem oddTile31_eq : oddTile31 = tileCert 32 9 24768 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 19 oddTile31Idx) := by
  cega [fast]

/-- The column group indices of tile 32, in slots of `7` bits. -/
def oddTile32Idx : ℕ :=
  0x5ebb72dda

/-- The certified block outputs of tile 32, precomputed (`precomputed%`). -/
def oddTile32 : ℕ := precomputed% 2424 0xf2d06fa87ab1fffc
  computed_nat% (tileCert 32 6 4288 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 5 oddTile32Idx))

/-- The stored odd tile `32` equals `tileCert` for row group `2`. Its column list
`oddTile32Idx` has length `5` in `7`-bit slots; the stride is `32`, the halving
depth `6` and the block width `4288` bits. -/
theorem oddTile32_eq : oddTile32 = tileCert 32 6 4288 oddNodeRowE (oddGroup 2)
    (tileInput oddGroup 2 5 oddTile32Idx) := by
  cega [fast]

/-- The column group indices of tile 33, in slots of `7` bits. -/
def oddTile33Idx : ℕ :=
  0xc14203

/-- The certified block outputs of tile 33, precomputed (`precomputed%`). -/
def oddTile33 : ℕ := precomputed% 28120 0x2596999bb8e946be
  computed_nat% (tileCert 31 10 57728 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 4 oddTile33Idx))

/-- The stored odd tile `33` equals `tileCert` for row group `3`. Its column list
`oddTile33Idx` has length `4` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `57728` bits. -/
theorem oddTile33_eq : oddTile33 = tileCert 31 10 57728 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 4 oddTile33Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
