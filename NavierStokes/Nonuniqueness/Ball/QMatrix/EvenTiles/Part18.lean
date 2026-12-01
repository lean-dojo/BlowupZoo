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
# Tiles 218 to 224 of the even compensation pairing

The blocks of row groups 49 to 51 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 218, in slots of `7` bits. -/
def evenTile218Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f

/-- The certified block outputs of tile 218, precomputed (`precomputed%`). -/
def evenTile218 : ℕ := precomputed% 148504 0x511000d6183803da
  computed_nat% (tileCert 32 10 37056 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 33 evenTile218Idx))

/-- The stored even tile `218` equals `tileCert` for row group `49`. Its column list
`evenTile218Idx` has length `33` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `37056` bits. -/
theorem evenTile218_eq : evenTile218 = tileCert 32 10 37056 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 33 evenTile218Idx) := by
  cega [fast]

/-- The column group indices of tile 219, in slots of `7` bits. -/
def evenTile219Idx : ℕ :=
  0x60b14244070c14203

/-- The certified block outputs of tile 219, precomputed (`precomputed%`). -/
def evenTile219 : ℕ := precomputed% 67696 0x189675e0c82a95bb
  computed_nat% (tileCert 31 10 55744 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 10 evenTile219Idx))

/-- The stored even tile `219` equals `tileCert` for row group `50`. Its column list
`evenTile219Idx` has length `10` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `55744` bits. -/
theorem evenTile219_eq : evenTile219 = tileCert 31 10 55744 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 10 evenTile219Idx) := by
  cega [fast]

/-- The column group indices of tile 220, in slots of `7` bits. -/
def evenTile220Idx : ℕ :=
  0x19305cb15284c911203c70d

/-- The certified block outputs of tile 220, precomputed (`precomputed%`). -/
def evenTile220 : ℕ := precomputed% 62560 0xe995b475861ecc62
  computed_nat% (tileCert 31 10 39872 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 13 evenTile220Idx))

/-- The stored even tile `220` equals `tileCert` for row group `50`. Its column list
`evenTile220Idx` has length `13` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `39872` bits. -/
theorem evenTile220_eq : evenTile220 = tileCert 31 10 39872 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 13 evenTile220Idx) := by
  cega [fast]

/-- The column group indices of tile 221, in slots of `7` bits. -/
def evenTile221Idx : ℕ :=
  0x2e5ab15aa52a13a64a911a24280f9e3a70d9a

/-- The certified block outputs of tile 221, precomputed (`precomputed%`). -/
def evenTile221 : ℕ := precomputed% 50352 0x1c128dd28f5bb45f
  computed_nat% (tileCert 31 9 20032 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 21 evenTile221Idx))

/-- The stored even tile `221` equals `tileCert` for row group `50`. Its column list
`evenTile221Idx` has length `21` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `20032` bits. -/
theorem evenTile221_eq : evenTile221 = tileCert 31 9 20032 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 21 evenTile221Idx) := by
  cega [fast]

/-- The column group indices of tile 222, in slots of `7` bits. -/
def evenTile222Idx : ℕ :=
  0x11e345890e14180fdf3d78edd3970ddb3568cd92f

/-- The certified block outputs of tile 222, precomputed (`precomputed%`). -/
def evenTile222 : ℕ := precomputed% 161752 0x8bfb4965e3099781
  computed_nat% (tileCert 31 10 57728 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 23 evenTile222Idx))

/-- The stored even tile `222` equals `tileCert` for row group `50`. Its column list
`evenTile222Idx` has length `23` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `57728` bits. -/
theorem evenTile222_eq : evenTile222 = tileCert 31 10 57728 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 23 evenTile222Idx) := by
  cega [fast]

/-- The column group indices of tile 223, in slots of `7` bits. -/
def evenTile223Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8

/-- The certified block outputs of tile 223, precomputed (`precomputed%`). -/
def evenTile223 : ℕ := precomputed% 63568 0xc14daeb73898e254
  computed_nat% (tileCert 31 9 22016 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 24 evenTile223Idx))

/-- The stored even tile `223` equals `tileCert` for row group `50`. Its column list
`evenTile223Idx` has length `24` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `22016` bits. -/
theorem evenTile223_eq : evenTile223 = tileCert 31 9 22016 evenNodeRowE (evenGroup 50)
    (tileInput evenGroup 50 24 evenTile223Idx) := by
  cega [fast]

/-- The column group indices of tile 224, in slots of `7` bits. -/
def evenTile224Idx : ℕ :=
  0x3c70d182c509101c305

/-- The certified block outputs of tile 224, precomputed (`precomputed%`). -/
def evenTile224 : ℕ := precomputed% 69384 0x32f10bd5f96dbcf9
  computed_nat% (tileCert 30 10 52032 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 11 evenTile224Idx))

/-- The stored even tile `224` equals `tileCert` for row group `51`. Its column list
`evenTile224Idx` has length `11` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `52032` bits. -/
theorem evenTile224_eq : evenTile224 = tileCert 30 10 52032 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 11 evenTile224Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
