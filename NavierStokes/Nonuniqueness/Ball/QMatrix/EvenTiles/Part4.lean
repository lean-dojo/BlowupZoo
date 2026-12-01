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
# Tiles 46 to 56 of the even compensation pairing

The blocks of row groups 4 to 5 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 46, in slots of `7` bits. -/
def evenTile46Idx : ℕ :=
  0x23448501f3c74e1b

/-- The certified block outputs of tile 46, precomputed (`precomputed%`). -/
def evenTile46 : ℕ := precomputed% 18696 0xfccf8e73c14a6ad5
  computed_nat% (tileCert 30 9 17472 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 9 evenTile46Idx))

/-- The stored even tile `46` equals `tileCert` for row group `4`. Its column list
`evenTile46Idx` has length `9` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `17472` bits. -/
theorem evenTile46_eq : evenTile46 = tileCert 30 9 17472 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 9 evenTile46Idx) := by
  cega [fast]

/-- The column group indices of tile 47, in slots of `7` bits. -/
def evenTile47Idx : ℕ :=
  0x5eb96ac56a94a84e992a4

/-- The certified block outputs of tile 47, precomputed (`precomputed%`). -/
def evenTile47 : ℕ := precomputed% 11088 0x3181f318d70e4192
  computed_nat% (tileCert 30 7 7872 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 12 evenTile47Idx))

/-- The stored even tile `47` equals `tileCert` for row group `4`. Its column list
`evenTile47Idx` has length `12` in `7`-bit slots; the stride is `30`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile47_eq : evenTile47 = tileCert 30 7 7872 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 12 evenTile47Idx) := by
  cega [fast]

/-- The column group indices of tile 48, in slots of `7` bits. -/
def evenTile48Idx : ℕ :=
  0x1e3b74e5c376cd5a33

/-- The certified block outputs of tile 48, precomputed (`precomputed%`). -/
def evenTile48 : ℕ := precomputed% 65520 0x996c41ee3e5684be
  computed_nat% (tileCert 30 10 53952 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 10 evenTile48Idx))

/-- The stored even tile `48` equals `tileCert` for row group `4`. Its column list
`evenTile48Idx` has length `10` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem evenTile48_eq : evenTile48 = tileCert 30 10 53952 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 10 evenTile48Idx) := by
  cega [fast]

/-- The column group indices of tile 49, in slots of `7` bits. -/
def evenTile49Idx : ℕ :=
  0x2549911e345890e14180fdf3d

/-- The certified block outputs of tile 49, precomputed (`precomputed%`). -/
def evenTile49 : ℕ := precomputed% 65136 0x8ece921acc5b568e
  computed_nat% (tileCert 30 10 38592 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 14 evenTile49Idx))

/-- The stored even tile `49` equals `tileCert` for row group `4`. Its column list
`evenTile49Idx` has length `14` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `38592` bits. -/
theorem evenTile49_eq : evenTile49 = tileCert 30 10 38592 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 14 evenTile49Idx) := by
  cega [fast]

/-- The column group indices of tile 50, in slots of `7` bits. -/
def evenTile50Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f9d3664b

/-- The certified block outputs of tile 50, precomputed (`precomputed%`). -/
def evenTile50 : ℕ := precomputed% 43944 0xd3249de1890d67f6
  computed_nat% (tileCert 30 9 17472 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 21 evenTile50Idx))

/-- The stored even tile `50` equals `tileCert` for row group `4`. Its column list
`evenTile50Idx` has length `21` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `17472` bits. -/
theorem evenTile50_eq : evenTile50 = tileCert 30 9 17472 evenNodeRowE (evenGroup 4)
    (tileInput evenGroup 4 21 evenTile50Idx) := by
  cega [fast]

/-- The column group indices of tile 51, in slots of `7` bits. -/
def evenTile51Idx : ℕ :=
  0x9101c305

/-- The certified block outputs of tile 51, precomputed (`precomputed%`). -/
def evenTile51 : ℕ := precomputed% 30512 0xe9d2f04ea2be1af2
  computed_nat% (tileCert 29 10 50304 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 5 evenTile51Idx))

/-- The stored even tile `51` equals `tileCert` for row group `5`. Its column list
`evenTile51Idx` has length `5` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem evenTile51_eq : evenTile51 = tileCert 29 10 50304 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 5 evenTile51Idx) := by
  cega [fast]

/-- The column group indices of tile 52, in slots of `7` bits. -/
def evenTile52Idx : ℕ :=
  0x78e1a3058a

/-- The certified block outputs of tile 52, precomputed (`precomputed%`). -/
def evenTile52 : ℕ := precomputed% 29840 0xd74ebda062d00c21
  computed_nat% (tileCert 29 10 41024 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 6 evenTile52Idx))

/-- The stored even tile `52` equals `tileCert` for row group `5`. Its column list
`evenTile52Idx` has length `6` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `41024` bits. -/
theorem evenTile52_eq : evenTile52 = tileCert 29 10 41024 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 6 evenTile52Idx) := by
  cega [fast]

/-- The column group indices of tile 53, in slots of `7` bits. -/
def evenTile53Idx : ℕ :=
  0x58a942648890

/-- The certified block outputs of tile 53, precomputed (`precomputed%`). -/
def evenTile53 : ℕ := precomputed% 26848 0xed162fe0e320de0c
  computed_nat% (tileCert 29 9 31744 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 7 evenTile53Idx))

/-- The stored even tile `53` equals `tileCert` for row group `5`. Its column list
`evenTile53Idx` has length `7` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `31744` bits. -/
theorem evenTile53_eq : evenTile53 = tileCert 29 9 31744 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 7 evenTile53Idx) := by
  cega [fast]

/-- The column group indices of tile 54, in slots of `7` bits. -/
def evenTile54Idx : ℕ :=
  0x3c74e1b3464c17

/-- The certified block outputs of tile 54, precomputed (`precomputed%`). -/
def evenTile54 : ℕ := precomputed% 21536 0xce11748f14a74830
  computed_nat% (tileCert 29 9 22464 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 8 evenTile54Idx))

/-- The stored even tile `54` equals `tileCert` for row group `5`. Its column list
`evenTile54Idx` has length `8` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `22464` bits. -/
theorem evenTile54_eq : evenTile54 = tileCert 29 9 22464 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 8 evenTile54Idx) := by
  cega [fast]

/-- The column group indices of tile 55, in slots of `7` bits. -/
def evenTile55Idx : ℕ :=
  0x14274c95223448501f

/-- The certified block outputs of tile 55, precomputed (`precomputed%`). -/
def evenTile55 : ℕ := precomputed% 15552 0x0503356185f33896
  computed_nat% (tileCert 29 8 13184 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 10 evenTile55Idx))

/-- The stored even tile `55` equals `tileCert` for row group `5`. Its column list
`evenTile55Idx` has length `10` in `7`-bit slots; the stride is `29`, the halving
depth `8` and the block width `13184` bits. -/
theorem evenTile55_eq : evenTile55 = tileCert 29 8 13184 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 10 evenTile55Idx) := by
  cega [fast]

/-- The column group indices of tile 56, in slots of `7` bits. -/
def evenTile56Idx : ℕ :=
  0xddb3568bd72d58ad529

/-- The certified block outputs of tile 56, precomputed (`precomputed%`). -/
def evenTile56 : ℕ := precomputed% 68704 0x6751fc2682184dd7
  computed_nat% (tileCert 29 10 50304 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 11 evenTile56Idx))

/-- The stored even tile `56` equals `tileCert` for row group `5`. Its column list
`evenTile56Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem evenTile56_eq : evenTile56 = tileCert 29 10 50304 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 11 evenTile56Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
