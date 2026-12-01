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
# Tiles 56 to 66 of the odd compensation pairing

The blocks of row groups 5 to 6 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 56, in slots of `7` bits. -/
def oddTile56Idx : ℕ :=
  0x1325488d121407cf1d

/-- The certified block outputs of tile 56, precomputed (`precomputed%`). -/
def oddTile56 : ℕ := precomputed% 19960 0x94e1a44b310db582
  computed_nat% (tileCert 29 9 16896 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 10 oddTile56Idx))

/-- The stored odd tile `56` equals `tileCert` for row group `5`. Its column list
`oddTile56Idx` has length `10` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `16896` bits. -/
theorem oddTile56_eq : oddTile56 = tileCert 29 9 16896 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 10 oddTile56Idx) := by
  cega [fast]

/-- The column group indices of tile 57, in slots of `7` bits. -/
def oddTile57Idx : ℕ :=
  0xd5a2f5cb562b54a5427

/-- The certified block outputs of tile 57, precomputed (`precomputed%`). -/
def oddTile57 : ℕ := precomputed% 68936 0xe61b2cf04d710058
  computed_nat% (tileCert 29 10 50304 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 11 oddTile57Idx))

/-- The stored odd tile `57` equals `tileCert` for row group `5`. Its column list
`oddTile57Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem oddTile57_eq : oddTile57 = tileCert 29 10 50304 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 11 oddTile57Idx) := by
  cega [fast]

/-- The column group indices of tile 58, in slots of `7` bits. -/
def oddTile58Idx : ℕ :=
  0x101fbe7af1dba72e1bb6

/-- The certified block outputs of tile 58, precomputed (`precomputed%`). -/
def oddTile58 : ℕ := precomputed% 62208 0xf1911c23e44b214f
  computed_nat% (tileCert 29 10 46592 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 11 oddTile58Idx))

/-- The stored odd tile `58` equals `tileCert` for row group `5`. Its column list
`oddTile58Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `46592` bits. -/
theorem oddTile58_eq : oddTile58 = tileCert 29 10 46592 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 11 oddTile58Idx) := by
  cega [fast]

/-- The column group indices of tile 59, in slots of `7` bits. -/
def oddTile59Idx : ℕ :=
  0xa13e74d992e549911e345890e141

/-- The certified block outputs of tile 59, precomputed (`precomputed%`). -/
def oddTile59 : ℕ := precomputed% 57456 0x33c11e483e699603
  computed_nat% (tileCert 29 9 29888 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 16 oddTile59Idx))

/-- The stored odd tile `59` equals `tileCert` for row group `5`. Its column list
`oddTile59Idx` has length `16` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `29888` bits. -/
theorem oddTile59_eq : oddTile59 = tileCert 29 9 29888 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 16 oddTile59Idx) := by
  cega [fast]

/-- The column group indices of tile 60, in slots of `7` bits. -/
def oddTile60Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 60, precomputed (`precomputed%`). -/
def oddTile60 : ℕ := precomputed% 18664 0xaae5be6a3642fad0
  computed_nat% (tileCert 29 8 11328 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 14 oddTile60Idx))

/-- The stored odd tile `60` equals `tileCert` for row group `5`. Its column list
`oddTile60Idx` has length `14` in `7`-bit slots; the stride is `29`, the halving
depth `8` and the block width `11328` bits. -/
theorem oddTile60_eq : oddTile60 = tileCert 29 8 11328 oddNodeRowE (oddGroup 5)
    (tileInput oddGroup 5 14 oddTile60Idx) := by
  cega [fast]

/-- The column group indices of tile 61, in slots of `7` bits. -/
def oddTile61Idx : ℕ :=
  0xa1220386

/-- The certified block outputs of tile 61, precomputed (`precomputed%`). -/
def oddTile61 : ℕ := precomputed% 28568 0x5d771e4ab400a73d
  computed_nat% (tileCert 28 10 46784 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 5 oddTile61Idx))

/-- The stored odd tile `61` equals `tileCert` for row group `6`. Its column list
`oddTile61Idx` has length `5` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `46784` bits. -/
theorem oddTile61_eq : oddTile61 = tileCert 28 10 46784 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 5 oddTile61Idx) := by
  cega [fast]

/-- The column group indices of tile 62, in slots of `7` bits. -/
def oddTile62Idx : ℕ :=
  0x80f1c3460b

/-- The certified block outputs of tile 62, precomputed (`precomputed%`). -/
def oddTile62 : ℕ := precomputed% 28816 0x3695d22d7620c408
  computed_nat% (tileCert 28 10 39616 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 6 oddTile62Idx))

/-- The stored odd tile `62` equals `tileCert` for row group `6`. Its column list
`oddTile62Idx` has length `6` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `39616` bits. -/
theorem oddTile62_eq : oddTile62 = tileCert 28 10 39616 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 6 oddTile62Idx) := by
  cega [fast]

/-- The column group indices of tile 63, in slots of `7` bits. -/
def oddTile63Idx : ℕ :=
  0x5cb15284c911

/-- The certified block outputs of tile 63, precomputed (`precomputed%`). -/
def oddTile63 : ℕ := precomputed% 25704 0xecf39c7610949329
  computed_nat% (tileCert 28 9 30656 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 7 oddTile63Idx))

/-- The stored odd tile `63` equals `tileCert` for row group `6`. Its column list
`oddTile63Idx` has length `7` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `30656` bits. -/
theorem oddTile63_eq : oddTile63 = tileCert 28 9 30656 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 7 oddTile63Idx) := by
  cega [fast]

/-- The column group indices of tile 64, in slots of `7` bits. -/
def oddTile64Idx : ℕ :=
  0x3e78e9c3668c98

/-- The certified block outputs of tile 64, precomputed (`precomputed%`). -/
def oddTile64 : ℕ := precomputed% 20576 0x7fd0e566ab75b75b
  computed_nat% (tileCert 28 9 21696 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 8 oddTile64Idx))

/-- The stored odd tile `64` equals `tileCert` for row group `6`. Its column list
`oddTile64Idx` has length `8` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `21696` bits. -/
theorem oddTile64_eq : oddTile64 = tileCert 28 9 21696 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 8 oddTile64Idx) := by
  cega [fast]

/-- The column group indices of tile 65, in slots of `7` bits. -/
def oddTile65Idx : ℕ :=
  0xa94a84e992a446890a0

/-- The certified block outputs of tile 65, precomputed (`precomputed%`). -/
def oddTile65 : ℕ := precomputed% 16392 0x83f729a1f5f2a80a
  computed_nat% (tileCert 28 8 12736 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 11 oddTile65Idx))

/-- The stored odd tile `65` equals `tileCert` for row group `6`. Its column list
`oddTile65Idx` has length `11` in `7`-bit slots; the stride is `28`, the halving
depth `8` and the block width `12736` bits. -/
theorem oddTile65_eq : oddTile65 = tileCert 28 8 12736 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 11 oddTile65Idx) := by
  cega [fast]

/-- The column group indices of tile 66, in slots of `7` bits. -/
def oddTile66Idx : ℕ :=
  0xe9cb86ed9aaf5cb562b

/-- The certified block outputs of tile 66, precomputed (`precomputed%`). -/
def oddTile66 : ℕ := precomputed% 63432 0x1afe323d0dc77a60
  computed_nat% (tileCert 28 10 46784 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 11 oddTile66Idx))

/-- The stored odd tile `66` equals `tileCert` for row group `6`. Its column list
`oddTile66Idx` has length `11` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `46784` bits. -/
theorem oddTile66_eq : oddTile66 = tileCert 28 10 46784 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 11 oddTile66Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
