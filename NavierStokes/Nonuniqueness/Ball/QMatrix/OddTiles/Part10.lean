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
# Tiles 115 to 126 of the odd compensation pairing

The blocks of row groups 13 to 15 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 115, in slots of `7` bits. -/
def oddTile115Idx : ℕ :=
  0x12a446890a03e78e9c

/-- The certified block outputs of tile 115, precomputed (`precomputed%`). -/
def oddTile115 : ℕ := precomputed% 15200 0x238576cabec6d879
  computed_nat% (tileCert 22 8 12864 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 10 oddTile115Idx))

/-- The stored odd tile `115` equals `tileCert` for row group `13`. Its column list
`oddTile115Idx` has length `10` in `7`-bit slots; the stride is `22`, the halving
depth `8` and the block width `12864` bits. -/
theorem oddTile115_eq : oddTile115 = tileCert 22 8 12864 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 10 oddTile115Idx) := by
  cega [fast]

/-- The column group indices of tile 116, in slots of `7` bits. -/
def oddTile116Idx : ℕ :=
  0x3e7af17ae5ab15aa52a13a6

/-- The certified block outputs of tile 116, precomputed (`precomputed%`). -/
def oddTile116 : ℕ := precomputed% 45720 0x2e005736b89720c0
  computed_nat% (tileCert 22 9 28352 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 13 oddTile116Idx))

/-- The stored odd tile `116` equals `tileCert` for row group `13`. Its column list
`oddTile116Idx` has length `13` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem oddTile116_eq : oddTile116 = tileCert 22 9 28352 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 13 oddTile116Idx) := by
  cega [fast]

/-- The column group indices of tile 117, in slots of `7` bits. -/
def oddTile117Idx : ℕ :=
  0x284f9d3664b95264478d16243850603f

/-- The certified block outputs of tile 117, precomputed (`precomputed%`). -/
def oddTile117 : ℕ := precomputed% 55344 0x8809b77ccc728350
  computed_nat% (tileCert 22 9 25536 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 18 oddTile117Idx))

/-- The stored odd tile `117` equals `tileCert` for row group `13`. Its column list
`oddTile117Idx` has length `18` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `25536` bits. -/
theorem oddTile117_eq : oddTile117 = tileCert 22 9 25536 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 18 oddTile117Idx) := by
  cega [fast]

/-- The column group indices of tile 118, in slots of `7` bits. -/
def oddTile118Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 118, precomputed (`precomputed%`). -/
def oddTile118 : ℕ := precomputed% 14240 0xe9e9036fbde62a6f
  computed_nat% (tileCert 22 8 8640 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 14 oddTile118Idx))

/-- The stored odd tile `118` equals `tileCert` for row group `13`. Its column list
`oddTile118Idx` has length `14` in `7`-bit slots; the stride is `22`, the halving
depth `8` and the block width `8640` bits. -/
theorem oddTile118_eq : oddTile118 = tileCert 22 8 8640 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 14 oddTile118Idx) := by
  cega [fast]

/-- The column group indices of tile 119, in slots of `7` bits. -/
def oddTile119Idx : ℕ :=
  0x50992224078e

/-- The certified block outputs of tile 119, precomputed (`precomputed%`). -/
def oddTile119 : ℕ := precomputed% 21840 0x469ca64e2218c991
  computed_nat% (tileCert 21 9 25728 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 7 oddTile119Idx))

/-- The stored odd tile `119` equals `tileCert` for row group `14`. Its column list
`oddTile119Idx` has length `7` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `25728` bits. -/
theorem oddTile119_eq : oddTile119 = tileCert 21 9 25728 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 7 oddTile119Idx) := by
  cega [fast]

/-- The column group indices of tile 120, in slots of `7` bits. -/
def oddTile120Idx : ℕ :=
  0x1d386cd19305cb15

/-- The certified block outputs of tile 120, precomputed (`precomputed%`). -/
def oddTile120 : ℕ := precomputed% 20544 0xf1857dc129428ed9
  computed_nat% (tileCert 21 9 19008 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 9 oddTile120Idx))

/-- The stored odd tile `120` equals `tileCert` for row group `14`. Its column list
`oddTile120Idx` has length `9` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `19008` bits. -/
theorem oddTile120_eq : oddTile120 = tileCert 21 9 19008 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 9 oddTile120Idx) := by
  cega [fast]

/-- The column group indices of tile 121, in slots of `7` bits. -/
def oddTile121Idx : ℕ :=
  0xa13a64a911a24280f9e

/-- The certified block outputs of tile 121, precomputed (`precomputed%`). -/
def oddTile121 : ℕ := precomputed% 14208 0x89efd56a1034d1ae
  computed_nat% (tileCert 21 8 10944 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 11 oddTile121Idx))

/-- The stored odd tile `121` equals `tileCert` for row group `14`. Its column list
`oddTile121Idx` has length `11` in `7`-bit slots; the stride is `21`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile121_eq : oddTile121 = tileCert 21 8 10944 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 11 oddTile121Idx) := by
  cega [fast]

/-- The column group indices of tile 122, in slots of `7` bits. -/
def oddTile122Idx : ℕ :=
  0x21c28301fbe7abd72d58ad529

/-- The certified block outputs of tile 122, precomputed (`precomputed%`). -/
def oddTile122 : ℕ := precomputed% 44184 0x56e195a3ace23626
  computed_nat% (tileCert 21 9 25728 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 14 oddTile122Idx))

/-- The stored odd tile `122` equals `tileCert` for row group `14`. Its column list
`oddTile122Idx` has length `14` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `25728` bits. -/
theorem oddTile122_eq : oddTile122 = tileCert 21 9 25728 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 14 oddTile122Idx) := by
  cega [fast]

/-- The column group indices of tile 123, in slots of `7` bits. -/
def oddTile123Idx : ℕ :=
  0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4

/-- The certified block outputs of tile 123, precomputed (`precomputed%`). -/
def oddTile123 : ℕ := precomputed% 45672 0xe5952aa5299cc3fb
  computed_nat% (tileCert 21 9 19008 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 20 oddTile123Idx))

/-- The stored odd tile `123` equals `tileCert` for row group `14`. Its column list
`oddTile123Idx` has length `20` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `19008` bits. -/
theorem oddTile123_eq : oddTile123 = tileCert 21 9 19008 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 20 oddTile123Idx) := by
  cega [fast]

/-- The column group indices of tile 124, in slots of `7` bits. -/
def oddTile124Idx : ℕ :=
  0x17aedcb76acd8

/-- The certified block outputs of tile 124, precomputed (`precomputed%`). -/
def oddTile124 : ℕ := precomputed% 2352 0xa97643b54c20bd3c
  computed_nat% (tileCert 21 6 2880 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 7 oddTile124Idx))

/-- The stored odd tile `124` equals `tileCert` for row group `14`. Its column list
`oddTile124Idx` has length `7` in `7`-bit slots; the stride is `21`, the halving
depth `6` and the block width `2880` bits. -/
theorem oddTile124_eq : oddTile124 = tileCert 21 6 2880 oddNodeRowE (oddGroup 14)
    (tileInput oddGroup 14 7 oddTile124Idx) := by
  cega [fast]

/-- The column group indices of tile 125, in slots of `7` bits. -/
def oddTile125Idx : ℕ :=
  0x2c54a13244480f

/-- The certified block outputs of tile 125, precomputed (`precomputed%`). -/
def oddTile125 : ℕ := precomputed% 22432 0x81dc7acd36c5b35e
  computed_nat% (tileCert 20 9 23232 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 8 oddTile125Idx))

/-- The stored odd tile `125` equals `tileCert` for row group `15`. Its column list
`oddTile125Idx` has length `8` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem oddTile125_eq : oddTile125 = tileCert 20 9 23232 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 8 oddTile125Idx) := by
  cega [fast]

/-- The column group indices of tile 126, in slots of `7` bits. -/
def oddTile126Idx : ℕ :=
  0x1f3c74e1b3464c17

/-- The certified block outputs of tile 126, precomputed (`precomputed%`). -/
def oddTile126 : ℕ := precomputed% 16696 0xfd77423479afceaf
  computed_nat% (tileCert 20 8 15552 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 9 oddTile126Idx))

/-- The stored odd tile `126` equals `tileCert` for row group `15`. Its column list
`oddTile126Idx` has length `9` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `15552` bits. -/
theorem oddTile126_eq : oddTile126 = tileCert 20 8 15552 oddNodeRowE (oddGroup 15)
    (tileInput oddGroup 15 9 oddTile126Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
