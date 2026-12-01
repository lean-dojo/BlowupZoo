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
# Tiles 57 to 67 of the even compensation pairing

The blocks of row groups 5 to 6 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 57, in slots of `7` bits. -/
def evenTile57Idx : ℕ :=
  0x870a0c07ef9ebc76e9cb8

/-- The certified block outputs of tile 57, precomputed (`precomputed%`). -/
def evenTile57 : ℕ := precomputed% 65016 0xc0076ac882980126
  computed_nat% (tileCert 29 10 44736 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 12 evenTile57Idx))

/-- The stored even tile `57` equals `tileCert` for row group `5`. Its column list
`evenTile57Idx` has length `12` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `44736` bits. -/
theorem evenTile57_eq : evenTile57 = tileCert 29 10 44736 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 12 evenTile57Idx) := by
  cega [fast]

/-- The column group indices of tile 58, in slots of `7` bits. -/
def evenTile58Idx : ℕ :=
  0x54a74a8d09f3a6cc972a4c88f1a2c4

/-- The certified block outputs of tile 58, precomputed (`precomputed%`). -/
def evenTile58 : ℕ := precomputed% 53304 0x6f70532d3e675afb
  computed_nat% (tileCert 29 9 26176 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 17 evenTile58Idx))

/-- The stored even tile `58` equals `tileCert` for row group `5`. Its column list
`evenTile58Idx` has length `17` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `26176` bits. -/
theorem evenTile58_eq : evenTile58 = tileCert 29 9 26176 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 17 evenTile58Idx) := by
  cega [fast]

/-- The column group indices of tile 59, in slots of `7` bits. -/
def evenTile59Idx : ℕ :=
  0x17ef5db96ed59b15eb55

/-- The certified block outputs of tile 59, precomputed (`precomputed%`). -/
def evenTile59 : ℕ := precomputed% 9776 0x88476da111480287
  computed_nat% (tileCert 29 7 7616 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 11 evenTile59Idx))

/-- The stored even tile `59` equals `tileCert` for row group `5`. Its column list
`evenTile59Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `7` and the block width `7616` bits. -/
theorem evenTile59_eq : evenTile59 = tileCert 29 7 7616 evenNodeRowE (evenGroup 5)
    (tileInput evenGroup 5 11 evenTile59Idx) := by
  cega [fast]

/-- The column group indices of tile 60, in slots of `7` bits. -/
def evenTile60Idx : ℕ :=
  0xa1220386

/-- The certified block outputs of tile 60, precomputed (`precomputed%`). -/
def evenTile60 : ℕ := precomputed% 28344 0x6045b59ab4db3e9d
  computed_nat% (tileCert 28 10 46784 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 5 evenTile60Idx))

/-- The stored even tile `60` equals `tileCert` for row group `6`. Its column list
`evenTile60Idx` has length `5` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `46784` bits. -/
theorem evenTile60_eq : evenTile60 = tileCert 28 10 46784 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 5 evenTile60Idx) := by
  cega [fast]

/-- The column group indices of tile 61, in slots of `7` bits. -/
def evenTile61Idx : ℕ :=
  0x80f1c3460b

/-- The certified block outputs of tile 61, precomputed (`precomputed%`). -/
def evenTile61 : ℕ := precomputed% 27472 0xe0d2eff6361b6f40
  computed_nat% (tileCert 28 10 37824 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 6 evenTile61Idx))

/-- The stored even tile `61` equals `tileCert` for row group `6`. Its column list
`evenTile61Idx` has length `6` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `37824` bits. -/
theorem evenTile61_eq : evenTile61 = tileCert 28 10 37824 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 6 evenTile61Idx) := by
  cega [fast]

/-- The column group indices of tile 62, in slots of `7` bits. -/
def evenTile62Idx : ℕ :=
  0x5cb15284c911

/-- The certified block outputs of tile 62, precomputed (`precomputed%`). -/
def evenTile62 : ℕ := precomputed% 24360 0x4e18fd694819f745
  computed_nat% (tileCert 28 9 28864 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 7 evenTile62Idx))

/-- The stored even tile `62` equals `tileCert` for row group `6`. Its column list
`evenTile62Idx` has length `7` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `28864` bits. -/
theorem evenTile62_eq : evenTile62 = tileCert 28 9 28864 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 7 evenTile62Idx) := by
  cega [fast]

/-- The column group indices of tile 63, in slots of `7` bits. -/
def evenTile63Idx : ℕ :=
  0x203e78e9c3668c98

/-- The certified block outputs of tile 63, precomputed (`precomputed%`). -/
def evenTile63 : ℕ := precomputed% 21272 0xd1dc2f70407f57d6
  computed_nat% (tileCert 28 9 19904 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 9 evenTile63Idx))

/-- The stored even tile `63` equals `tileCert` for row group `6`. Its column list
`evenTile63Idx` has length `9` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `19904` bits. -/
theorem evenTile63_eq : evenTile63 = tileCert 28 9 19904 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 9 evenTile63Idx) := by
  cega [fast]

/-- The column group indices of tile 64, in slots of `7` bits. -/
def evenTile64Idx : ℕ :=
  0xad529509d325488d121

/-- The certified block outputs of tile 64, precomputed (`precomputed%`). -/
def evenTile64 : ℕ := precomputed% 13928 0x366ec3ebb3d6007c
  computed_nat% (tileCert 28 8 10944 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 11 evenTile64Idx))

/-- The stored even tile `64` equals `tileCert` for row group `6`. Its column list
`evenTile64Idx` has length `11` in `7`-bit slots; the stride is `28`, the halving
depth `8` and the block width `10944` bits. -/
theorem evenTile64_eq : evenTile64 = tileCert 28 8 10944 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 11 evenTile64Idx) := by
  cega [fast]

/-- The column group indices of tile 65, in slots of `7` bits. -/
def evenTile65Idx : ℕ :=
  0x7af1dba72e1bb65eb96ac

/-- The certified block outputs of tile 65, precomputed (`precomputed%`). -/
def evenTile65 : ℕ := precomputed% 68832 0x40f613aea0243658
  computed_nat% (tileCert 28 10 46784 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 12 evenTile65Idx))

/-- The stored even tile `65` equals `tileCert` for row group `6`. Its column list
`evenTile65Idx` has length `12` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `46784` bits. -/
theorem evenTile65_eq : evenTile65 = tileCert 28 10 46784 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 12 evenTile65Idx) := by
  cega [fast]

/-- The column group indices of tile 66, in slots of `7` bits. -/
def evenTile66Idx : ℕ :=
  0x1325ca93223c68b121c28301fbe

/-- The certified block outputs of tile 66, precomputed (`precomputed%`). -/
def evenTile66 : ℕ := precomputed% 61960 0x53a9645e87314746
  computed_nat% (tileCert 28 10 34240 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 15 evenTile66Idx))

/-- The stored even tile `66` equals `tileCert` for row group `6`. Its column list
`evenTile66Idx` has length `15` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `34240` bits. -/
theorem evenTile66_eq : evenTile66 = tileCert 28 10 34240 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 15 evenTile66Idx) := by
  cega [fast]

/-- The column group indices of tile 67, in slots of `7` bits. -/
def evenTile67Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d

/-- The certified block outputs of tile 67, precomputed (`precomputed%`). -/
def evenTile67 : ℕ := precomputed% 32936 0x80a7c75a44afe46d
  computed_nat% (tileCert 28 8 14528 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 19 evenTile67Idx))

/-- The stored even tile `67` equals `tileCert` for row group `6`. Its column list
`evenTile67Idx` has length `19` in `7`-bit slots; the stride is `28`, the halving
depth `8` and the block width `14528` bits. -/
theorem evenTile67_eq : evenTile67 = tileCert 28 8 14528 evenNodeRowE (evenGroup 6)
    (tileInput evenGroup 6 19 evenTile67Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
