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
# Tiles 219 to 225 of the odd compensation pairing

The blocks of row groups 49 to 50 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 219, in slots of `7` bits. -/
def oddTile219Idx : ℕ :=
  0xa94a84e992a446890a03e78e9c3668c98

/-- The certified block outputs of tile 219, precomputed (`precomputed%`). -/
def oddTile219 : ℕ := precomputed% 56264 0xf7fd482ae633717e
  computed_nat% (tileCert 32 9 24768 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 19 oddTile219Idx))

/-- The stored odd tile `219` equals `tileCert` for row group `49`. Its column list
`oddTile219Idx` has length `19` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `24768` bits. -/
theorem oddTile219_eq : oddTile219 = tileCert 32 9 24768 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 19 oddTile219Idx) := by
  cega [fast]

/-- The column group indices of tile 220, in slots of `7` bits. -/
def oddTile220Idx : ℕ :=
  0x407ef9ebc76e9cb86ed9ab466c98af5cb562b

/-- The certified block outputs of tile 220, precomputed (`precomputed%`). -/
def oddTile220 : ℕ := precomputed% 158456 0x62d37a96cb6ce31c
  computed_nat% (tileCert 32 10 61632 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 21 oddTile220Idx))

/-- The stored odd tile `220` equals `tileCert` for row group `49`. Its column list
`oddTile220Idx` has length `21` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `61632` bits. -/
theorem oddTile220_eq : oddTile220 = tileCert 32 10 61632 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 21 oddTile220Idx) := by
  cega [fast]

/-- The column group indices of tile 221, in slots of `7` bits. -/
def oddTile221Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549911e345890e141

/-- The certified block outputs of tile 221, precomputed (`precomputed%`). -/
def oddTile221 : ℕ := precomputed% 119760 0xa03a19a73e64e0c4
  computed_nat% (tileCert 32 9 32960 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 30 oddTile221Idx))

/-- The stored odd tile `221` equals `tileCert` for row group `49`. Its column list
`oddTile221Idx` has length `30` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `32960` bits. -/
theorem oddTile221_eq : oddTile221 = tileCert 32 9 32960 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 30 oddTile221Idx) := by
  cega [fast]

/-- The column group indices of tile 222, in slots of `7` bits. -/
def oddTile222Idx : ℕ :=
  0x68c16284880e18284

/-- The certified block outputs of tile 222, precomputed (`precomputed%`). -/
def oddTile222 : ℕ := precomputed% 67696 0xa73eaa0affe8fb39
  computed_nat% (tileCert 31 10 55744 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 10 oddTile222Idx))

/-- The stored odd tile `222` equals `tileCert` for row group `50`. Its column list
`oddTile222Idx` has length `10` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `55744` bits. -/
theorem oddTile222_eq : oddTile222 = tileCert 31 10 55744 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 10 oddTile222Idx) := by
  cega [fast]

/-- The column group indices of tile 223, in slots of `7` bits. -/
def oddTile223Idx : ℕ :=
  0x1a3260b962a50992224078e

/-- The certified block outputs of tile 223, precomputed (`precomputed%`). -/
def oddTile223 : ℕ := precomputed% 59336 0x2e709bff108afab0
  computed_nat% (tileCert 31 10 37888 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 13 oddTile223Idx))

/-- The stored odd tile `223` equals `tileCert` for row group `50`. Its column list
`oddTile223Idx` has length `13` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `37888` bits. -/
theorem oddTile223_eq : oddTile223 = tileCert 31 10 37888 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 13 oddTile223Idx) := by
  cega [fast]

/-- The column group indices of tile 224, in slots of `7` bits. -/
def oddTile224Idx : ℕ :=
  0x2f5cb562b54a54274c95223448501f3c74e1b

/-- The certified block outputs of tile 224, precomputed (`precomputed%`). -/
def oddTile224 : ℕ := precomputed% 50352 0x99922dfb90eafb48
  computed_nat% (tileCert 31 9 20032 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 21 oddTile224Idx))

/-- The stored odd tile `224` equals `tileCert` for row group `50`. Its column list
`oddTile224Idx` has length `21` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `20032` bits. -/
theorem oddTile224_eq : oddTile224 = tileCert 31 9 20032 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 21 oddTile224Idx) := by
  cega [fast]

/-- The column group indices of tile 225, in slots of `7` bits. -/
def oddTile225Idx : ℕ :=
  0x1223c68b121c28301fbe7af1dba72e1bb66ad19b2

/-- The certified block outputs of tile 225, precomputed (`precomputed%`). -/
def oddTile225 : ℕ := precomputed% 161504 0x2a1829addf778687
  computed_nat% (tileCert 31 10 57728 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 23 oddTile225Idx))

/-- The stored odd tile `225` equals `tileCert` for row group `50`. Its column list
`oddTile225Idx` has length `23` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `57728` bits. -/
theorem oddTile225_eq : oddTile225 = tileCert 31 10 57728 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 23 oddTile225Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
