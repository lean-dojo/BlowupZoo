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
# Tiles 116 to 127 of the even compensation pairing

The blocks of row groups 14 to 16 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 116, in slots of `7` bits. -/
def evenTile116Idx : ℕ :=
  0x2a50992224078e

/-- The certified block outputs of tile 116, precomputed (`precomputed%`). -/
def evenTile116 : ℕ := precomputed% 24888 0xf0c2b56b495ebbff
  computed_nat% (tileCert 21 9 25728 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 8 evenTile116Idx))

/-- The stored even tile `116` equals `tileCert` for row group `14`. Its column list
`evenTile116Idx` has length `8` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `25728` bits. -/
theorem evenTile116_eq : evenTile116 = tileCert 21 9 25728 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 8 evenTile116Idx) := by
  cega [fast]

/-- The column group indices of tile 117, in slots of `7` bits. -/
def evenTile117Idx : ℕ :=
  0x1e3a70d9a3260b96

/-- The certified block outputs of tile 117, precomputed (`precomputed%`). -/
def evenTile117 : ℕ := precomputed% 19032 0xa15a475e048e8e52
  computed_nat% (tileCert 21 9 17664 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 9 evenTile117Idx))

/-- The stored even tile `117` equals `tileCert` for row group `14`. Its column list
`evenTile117Idx` has length `9` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `17664` bits. -/
theorem evenTile117_eq : evenTile117 = tileCert 21 9 17664 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 9 evenTile117Idx) := by
  cega [fast]

/-- The column group indices of tile 118, in slots of `7` bits. -/
def evenTile118Idx : ℕ :=
  0xa54274c95223448501f

/-- The certified block outputs of tile 118, precomputed (`precomputed%`). -/
def evenTile118 : ℕ := precomputed% 12360 0xc392b7f07b83c74e
  computed_nat% (tileCert 21 8 9600 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 11 evenTile118Idx))

/-- The stored even tile `118` equals `tileCert` for row group `14`. Its column list
`evenTile118Idx` has length `11` in `7`-bit slots; the stride is `21`, the halving
depth `8` and the block width `9600` bits. -/
theorem evenTile118_eq : evenTile118 = tileCert 21 8 9600 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 11 evenTile118Idx) := by
  cega [fast]

/-- The column group indices of tile 119, in slots of `7` bits. -/
def evenTile119Idx : ℕ :=
  0x11a2c4870a0c07ef97ae5ab15aa

/-- The certified block outputs of tile 119, precomputed (`precomputed%`). -/
def evenTile119 : ℕ := precomputed% 47232 0x76942fc6848783c5
  computed_nat% (tileCert 21 9 25728 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 15 evenTile119Idx))

/-- The stored even tile `119` equals `tileCert` for row group `14`. Its column list
`evenTile119Idx` has length `15` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `25728` bits. -/
theorem evenTile119_eq : evenTile119 = tileCert 21 9 25728 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 15 evenTile119Idx) := by
  cega [fast]

/-- The column group indices of tile 120, in slots of `7` bits. -/
def evenTile120Idx : ℕ :=
  0x2e5bb566c57ad56a53a54684f9d3664b9526447

/-- The certified block outputs of tile 120, precomputed (`precomputed%`). -/
def evenTile120 : ℕ := precomputed% 43032 0x5a49676e9a3d1aa0
  computed_nat% (tileCert 21 8 16320 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 22 evenTile120Idx))

/-- The stored even tile `120` equals `tileCert` for row group `14`. Its column list
`evenTile120Idx` has length `22` in `7`-bit slots; the stride is `21`, the halving
depth `8` and the block width `16320` bits. -/
theorem evenTile120_eq : evenTile120 = tileCert 21 8 16320 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 22 evenTile120Idx) := by
  cega [fast]

/-- The column group indices of tile 121, in slots of `7` bits. -/
def evenTile121Idx : ℕ :=
  0x17ef5d

/-- The certified block outputs of tile 121, precomputed (`precomputed%`). -/
def evenTile121 : ℕ := precomputed% 576 0x47c2512c54696e5c
  computed_nat% (tileCert 21 5 1536 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 3 evenTile121Idx))

/-- The stored even tile `121` equals `tileCert` for row group `14`. Its column list
`evenTile121Idx` has length `3` in `7`-bit slots; the stride is `21`, the halving
depth `5` and the block width `1536` bits. -/
theorem evenTile121_eq : evenTile121 = tileCert 21 5 1536 evenNodeRowE (evenGroup 14)
    (tileInput evenGroup 14 3 evenTile121Idx) := by
  cega [fast]

/-- The column group indices of tile 122, in slots of `7` bits. -/
def evenTile122Idx : ℕ :=
  0x2c54a13244480f

/-- The certified block outputs of tile 122, precomputed (`precomputed%`). -/
def evenTile122 : ℕ := precomputed% 22432 0x67db5aed7df1f1c5
  computed_nat% (tileCert 20 9 23232 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 8 evenTile122Idx))

/-- The stored even tile `122` equals `tileCert` for row group `15`. Its column list
`evenTile122Idx` has length `8` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem evenTile122_eq : evenTile122 = tileCert 20 9 23232 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 8 evenTile122Idx) := by
  cega [fast]

/-- The column group indices of tile 123, in slots of `7` bits. -/
def evenTile123Idx : ℕ :=
  0x101f3c74e1b3464c17

/-- The certified block outputs of tile 123, precomputed (`precomputed%`). -/
def evenTile123 : ℕ := precomputed% 18480 0x9a05b8ace049b51a
  computed_nat% (tileCert 20 8 15552 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 10 evenTile123Idx))

/-- The stored even tile `123` equals `tileCert` for row group `15`. Its column list
`evenTile123Idx` has length `10` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `15552` bits. -/
theorem evenTile123_eq : evenTile123 = tileCert 20 8 15552 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 10 evenTile123Idx) := by
  cega [fast]

/-- The column group indices of tile 124, in slots of `7` bits. -/
def evenTile124Idx : ℕ :=
  0x58ad529509d325488d121

/-- The certified block outputs of tile 124, precomputed (`precomputed%`). -/
def evenTile124 : ℕ := precomputed% 11008 0x85386fc47b3d451e
  computed_nat% (tileCert 20 7 7872 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 12 evenTile124Idx))

/-- The stored even tile `124` equals `tileCert` for row group `15`. Its column list
`evenTile124Idx` has length `12` in `7`-bit slots; the stride is `20`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile124_eq : evenTile124 = tileCert 20 7 7872 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 12 evenTile124Idx) := by
  cega [fast]

/-- The column group indices of tile 125, in slots of `7` bits. -/
def evenTile125Idx : ℕ :=
  0x972a4c88f1a2c4870a0c07ebd72d

/-- The certified block outputs of tile 125, precomputed (`precomputed%`). -/
def evenTile125 : ℕ := precomputed% 45024 0x16bb6c42f8faa376
  computed_nat% (tileCert 20 9 23232 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 16 evenTile125Idx))

/-- The stored even tile `125` equals `tileCert` for row group `15`. Its column list
`evenTile125Idx` has length `16` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem evenTile125_eq : evenTile125 = tileCert 20 9 23232 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 16 evenTile125Idx) := by
  cega [fast]

/-- The column group indices of tile 126, in slots of `7` bits. -/
def evenTile126Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc

/-- The certified block outputs of tile 126, precomputed (`precomputed%`). -/
def evenTile126 : ℕ := precomputed% 28000 0x94d5c0e92ff06b57
  computed_nat% (tileCert 20 8 11712 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 20 evenTile126Idx))

/-- The stored even tile `126` equals `tileCert` for row group `15`. Its column list
`evenTile126Idx` has length `20` in `7`-bit slots; the stride is `20`, the halving
depth `8` and the block width `11712` bits. -/
theorem evenTile126_eq : evenTile126 = tileCert 20 8 11712 evenNodeRowE (evenGroup 15)
    (tileInput evenGroup 15 20 evenTile126Idx) := by
  cega [fast]

/-- The column group indices of tile 127, in slots of `7` bits. -/
def evenTile127Idx : ℕ :=
  0x2e58a942648890

/-- The certified block outputs of tile 127, precomputed (`precomputed%`). -/
def evenTile127 : ℕ := precomputed% 20104 0xdb065ca96cd69704
  computed_nat% (tileCert 19 9 20864 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 8 evenTile127Idx))

/-- The stored even tile `127` equals `tileCert` for row group `16`. Its column list
`evenTile127Idx` has length `8` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `20864` bits. -/
theorem evenTile127_eq : evenTile127 = tileCert 19 9 20864 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 8 evenTile127Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
