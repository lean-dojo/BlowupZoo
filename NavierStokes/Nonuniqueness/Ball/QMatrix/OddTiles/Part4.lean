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
# Tiles 45 to 55 of the odd compensation pairing

The blocks of row groups 4 to 5 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 45, in slots of `7` bits. -/
def oddTile45Idx : ℕ :=
  0x992224078e

/-- The certified block outputs of tile 45, precomputed (`precomputed%`). -/
def oddTile45 : ℕ := precomputed% 26544 0x3a3831c37da12b49
  computed_nat% (tileCert 30 10 36672 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 6 oddTile45Idx))

/-- The stored odd tile `45` equals `tileCert` for row group `4`. Its column list
`oddTile45Idx` has length `6` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `36672` bits. -/
theorem oddTile45_eq : oddTile45 = tileCert 30 10 36672 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 6 oddTile45Idx) := by
  cega [fast]

/-- The column group indices of tile 46, in slots of `7` bits. -/
def oddTile46Idx : ℕ :=
  0x68c982e58a94

/-- The certified block outputs of tile 46, precomputed (`precomputed%`). -/
def oddTile46 : ℕ := precomputed% 24168 0x660aebeb89f111ab
  computed_nat% (tileCert 30 9 28992 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 7 oddTile46Idx))

/-- The stored odd tile `46` equals `tileCert` for row group `4`. Its column list
`oddTile46Idx` has length `7` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `28992` bits. -/
theorem oddTile46_eq : oddTile46 = tileCert 30 9 28992 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 7 oddTile46Idx) := by
  cega [fast]

/-- The column group indices of tile 47, in slots of `7` bits. -/
def oddTile47Idx : ℕ :=
  0x23448501f3c74e1b

/-- The certified block outputs of tile 47, precomputed (`precomputed%`). -/
def oddTile47 : ℕ := precomputed% 20616 0xff30d95c1f7c8e9b
  computed_nat% (tileCert 30 9 19392 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 9 oddTile47Idx))

/-- The stored odd tile `47` equals `tileCert` for row group `4`. Its column list
`oddTile47Idx` has length `9` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `19392` bits. -/
theorem oddTile47_eq : oddTile47 = tileCert 30 9 19392 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 9 oddTile47Idx) := by
  cega [fast]

/-- The column group indices of tile 48, in slots of `7` bits. -/
def oddTile48Idx : ℕ :=
  0x5eb96ac56a94a84e992a4

/-- The certified block outputs of tile 48, precomputed (`precomputed%`). -/
def oddTile48 : ℕ := precomputed% 13728 0xa5a544fdc880b827
  computed_nat% (tileCert 30 8 9792 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 12 oddTile48Idx))

/-- The stored odd tile `48` equals `tileCert` for row group `4`. Its column list
`oddTile48Idx` has length `12` in `7`-bit slots; the stride is `30`, the halving
depth `8` and the block width `9792` bits. -/
theorem oddTile48_eq : oddTile48 = tileCert 30 8 9792 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 12 oddTile48Idx) := by
  cega [fast]

/-- The column group indices of tile 49, in slots of `7` bits. -/
def oddTile49Idx : ℕ :=
  0x1e3b74e5c376cd5a33

/-- The certified block outputs of tile 49, precomputed (`precomputed%`). -/
def oddTile49 : ℕ := precomputed% 65520 0x68b5a813308268e1
  computed_nat% (tileCert 30 10 53952 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 10 oddTile49Idx))

/-- The stored odd tile `49` equals `tileCert` for row group `4`. Its column list
`oddTile49Idx` has length `10` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem oddTile49_eq : oddTile49 = tileCert 30 10 53952 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 10 oddTile49Idx) := by
  cega [fast]

/-- The column group indices of tile 50, in slots of `7` bits. -/
def oddTile50Idx : ℕ :=
  0x2549911e345890e14180fdf3d

/-- The certified block outputs of tile 50, precomputed (`precomputed%`). -/
def oddTile50 : ℕ := precomputed% 62016 0xa8daff49592818a0
  computed_nat% (tileCert 30 10 36672 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 14 oddTile50Idx))

/-- The stored odd tile `50` equals `tileCert` for row group `4`. Its column list
`oddTile50Idx` has length `14` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `36672` bits. -/
theorem oddTile50_eq : oddTile50 = tileCert 30 10 36672 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 14 oddTile50Idx) := by
  cega [fast]

/-- The column group indices of tile 51, in slots of `7` bits. -/
def oddTile51Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f9d3664b

/-- The certified block outputs of tile 51, precomputed (`precomputed%`). -/
def oddTile51 : ℕ := precomputed% 41760 0x0ec140a7507e6739
  computed_nat% (tileCert 30 9 17472 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 20 oddTile51Idx))

/-- The stored odd tile `51` equals `tileCert` for row group `4`. Its column list
`oddTile51Idx` has length `20` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `17472` bits. -/
theorem oddTile51_eq : oddTile51 = tileCert 30 9 17472 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 20 oddTile51Idx) := by
  cega [fast]

/-- The column group indices of tile 52, in slots of `7` bits. -/
def oddTile52Idx : ℕ :=
  0x9101c305

/-- The certified block outputs of tile 52, precomputed (`precomputed%`). -/
def oddTile52 : ℕ := precomputed% 30512 0x283c1370782cdf0d
  computed_nat% (tileCert 29 10 50304 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 5 oddTile52Idx))

/-- The stored odd tile `52` equals `tileCert` for row group `5`. Its column list
`oddTile52Idx` has length `5` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem oddTile52_eq : oddTile52 = tileCert 29 10 50304 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 5 oddTile52Idx) := by
  cega [fast]

/-- The column group indices of tile 53, in slots of `7` bits. -/
def oddTile53Idx : ℕ :=
  0xe1a3058a

/-- The certified block outputs of tile 53, precomputed (`precomputed%`). -/
def oddTile53 : ℕ := precomputed% 25872 0xde803144aab55d5e
  computed_nat% (tileCert 29 10 42880 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 5 oddTile53Idx))

/-- The stored odd tile `53` equals `tileCert` for row group `5`. Its column list
`oddTile53Idx` has length `5` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `42880` bits. -/
theorem oddTile53_eq : oddTile53 = tileCert 29 10 42880 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 5 oddTile53Idx) := by
  cega [fast]

/-- The column group indices of tile 54, in slots of `7` bits. -/
def oddTile54Idx : ℕ :=
  0xa13244480f

/-- The certified block outputs of tile 54, precomputed (`precomputed%`). -/
def oddTile54 : ℕ := precomputed% 24504 0x116b4697fe3d651c
  computed_nat% (tileCert 29 10 33600 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 6 oddTile54Idx))

/-- The stored odd tile `54` equals `tileCert` for row group `5`. Its column list
`oddTile54Idx` has length `6` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `33600` bits. -/
theorem oddTile54_eq : oddTile54 = tileCert 29 10 33600 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 6 oddTile54Idx) := by
  cega [fast]

/-- The column group indices of tile 55, in slots of `7` bits. -/
def oddTile55Idx : ℕ :=
  0x386cd19305cb15

/-- The certified block outputs of tile 55, precomputed (`precomputed%`). -/
def oddTile55 : ℕ := precomputed% 25016 0xd84eb0bfa9c69f4e
  computed_nat% (tileCert 29 9 26176 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 8 oddTile55Idx))

/-- The stored odd tile `55` equals `tileCert` for row group `5`. Its column list
`oddTile55Idx` has length `8` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `26176` bits. -/
theorem oddTile55_eq : oddTile55 = tileCert 29 9 26176 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 8 oddTile55Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
