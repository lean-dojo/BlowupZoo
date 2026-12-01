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
# Tiles 127 to 137 of the odd compensation pairing

The blocks of row groups 15 to 17 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 127, in slots of `7` bits. -/
def oddTile127Idx : ℕ :=
  0x56a94a84e992a446890a0

/-- The certified block outputs of tile 127, precomputed (`precomputed%`). -/
def oddTile127 : ℕ := precomputed% 12928 0x2c1496749907bb94
  computed_nat% (tileCert 20 8 9152 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 12 oddTile127Idx))

/-- The stored odd tile `127` equals `tileCert` for row group `15`. Its column list
`oddTile127Idx` has length `12` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `9152` bits. -/
theorem oddTile127_eq : oddTile127 = tileCert 20 8 9152 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 12 oddTile127Idx) := by
  cega [fast]

/-- The column group indices of tile 128, in slots of `7` bits. -/
def oddTile128Idx : ℕ :=
  0x93223c68b121c28301fbe5eb96ac

/-- The certified block outputs of tile 128, precomputed (`precomputed%`). -/
def oddTile128 : ℕ := precomputed% 45184 0x4b88a8f5899c8924
  computed_nat% (tileCert 20 9 23232 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 16 oddTile128Idx))

/-- The stored odd tile `128` equals `tileCert` for row group `15`. Its column list
`oddTile128Idx` has length `16` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem oddTile128_eq : oddTile128 = tileCert 20 9 23232 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 16 oddTile128Idx) := by
  cega [fast]

/-- The column group indices of tile 129, in slots of `7` bits. -/
def oddTile129Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce9b325ca

/-- The certified block outputs of tile 129, precomputed (`precomputed%`). -/
def oddTile129 : ℕ := precomputed% 32664 0x8b5d43a625eaaf2d
  computed_nat% (tileCert 20 8 12992 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 21 oddTile129Idx))

/-- The stored odd tile `129` equals `tileCert` for row group `15`. Its column list
`oddTile129Idx` has length `21` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `12992` bits. -/
theorem oddTile129_eq : oddTile129 = tileCert 20 8 12992 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 21 oddTile129Idx) := by
  cega [fast]

/-- The column group indices of tile 130, in slots of `7` bits. -/
def oddTile130Idx : ℕ :=
  0x2e58a942648890

/-- The certified block outputs of tile 130, precomputed (`precomputed%`). -/
def oddTile130 : ℕ := precomputed% 22272 0xac7440f07075e34d
  computed_nat% (tileCert 20 9 23232 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 8 oddTile130Idx))

/-- The stored odd tile `130` equals `tileCert` for row group `16`. Its column list
`oddTile130Idx` has length `8` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem oddTile130_eq : oddTile130 = tileCert 20 9 23232 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 8 oddTile130Idx) := by
  cega [fast]

/-- The column group indices of tile 131, in slots of `7` bits. -/
def oddTile131Idx : ℕ :=
  0x10a03e78e9c3668c98

/-- The certified block outputs of tile 131, precomputed (`precomputed%`). -/
def oddTile131 : ℕ := precomputed% 18480 0xb98d5d62485cddc1
  computed_nat% (tileCert 20 8 15552 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 10 oddTile131Idx))

/-- The stored odd tile `131` equals `tileCert` for row group `16`. Its column list
`oddTile131Idx` has length `10` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `15552` bits. -/
theorem oddTile131_eq : oddTile131 = tileCert 20 8 15552 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 10 oddTile131Idx) := by
  cega [fast]

/-- The column group indices of tile 132, in slots of `7` bits. -/
def oddTile132Idx : ℕ :=
  0x5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 132, precomputed (`precomputed%`). -/
def oddTile132 : ℕ := precomputed% 11008 0x35c028f9aef99031
  computed_nat% (tileCert 20 7 7872 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 12 oddTile132Idx))

/-- The stored odd tile `132` equals `tileCert` for row group `16`. Its column list
`oddTile132Idx` has length `12` in `7`-bit slots; the stride is `20`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile132_eq : oddTile132 = tileCert 20 7 7872 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 12 oddTile132Idx) := by
  cega [fast]

/-- The column group indices of tile 133, in slots of `7` bits. -/
def oddTile133Idx : ℕ :=
  0x4c972a4c88f1a2c4870a0c07ef97ae

/-- The certified block outputs of tile 133, precomputed (`precomputed%`). -/
def oddTile133 : ℕ := precomputed% 47768 0xa7a770adbe8fc7b8
  computed_nat% (tileCert 20 9 23232 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 17 oddTile133Idx))

/-- The stored odd tile `133` equals `tileCert` for row group `16`. Its column list
`oddTile133Idx` has length `17` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem oddTile133_eq : oddTile133 = tileCert 20 9 23232 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 17 oddTile133Idx) := by
  cega [fast]

/-- The column group indices of tile 134, in slots of `7` bits. -/
def oddTile134Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d

/-- The certified block outputs of tile 134, precomputed (`precomputed%`). -/
def oddTile134 : ℕ := precomputed% 22352 0x437bc68e89b6cb24
  computed_nat% (tileCert 20 8 10432 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 18 oddTile134Idx))

/-- The stored odd tile `134` equals `tileCert` for row group `16`. Its column list
`oddTile134Idx` has length `18` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `10432` bits. -/
theorem oddTile134_eq : oddTile134 = tileCert 20 8 10432 oddNodeRowE (oddGroup 16)
    (tileInput oddGroup 16 18 oddTile134Idx) := by
  cega [fast]

/-- The column group indices of tile 135, in slots of `7` bits. -/
def oddTile135Idx : ℕ :=
  0x305cb15284c911

/-- The certified block outputs of tile 135, precomputed (`precomputed%`). -/
def oddTile135 : ℕ := precomputed% 20104 0xf68da045fbd54509
  computed_nat% (tileCert 19 9 20864 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 8 oddTile135Idx))

/-- The stored odd tile `135` equals `tileCert` for row group `17`. Its column list
`oddTile135Idx` has length `8` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `20864` bits. -/
theorem oddTile135_eq : oddTile135 = tileCert 19 9 20864 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 8 oddTile135Idx) := by
  cega [fast]

/-- The column group indices of tile 136, in slots of `7` bits. -/
def oddTile136Idx : ℕ :=
  0x1121407cf1d386cd19

/-- The certified block outputs of tile 136, precomputed (`precomputed%`). -/
def oddTile136 : ℕ := precomputed% 16200 0x39bc902771539558
  computed_nat% (tileCert 19 8 13568 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 10 oddTile136Idx))

/-- The stored odd tile `136` equals `tileCert` for row group `17`. Its column list
`oddTile136Idx` has length `10` in `7`-bit slots; the stride is `19`, the halving
depth `8` and the block width `13568` bits. -/
theorem oddTile136_eq : oddTile136 = tileCert 19 8 13568 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 10 oddTile136Idx) := by
  cega [fast]

/-- The column group indices of tile 137, in slots of `7` bits. -/
def oddTile137Idx : ℕ :=
  0x5cb562b54a54274c95223

/-- The certified block outputs of tile 137, precomputed (`precomputed%`). -/
def oddTile137 : ℕ := precomputed% 8800 0x6627361315dc786b
  computed_nat% (tileCert 19 7 6272 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 12 oddTile137Idx))

/-- The stored odd tile `137` equals `tileCert` for row group `17`. Its column list
`oddTile137Idx` has length `12` in `7`-bit slots; the stride is `19`, the halving
depth `7` and the block width `6272` bits. -/
theorem oddTile137_eq : oddTile137 = tileCert 19 7 6272 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 12 oddTile137Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
