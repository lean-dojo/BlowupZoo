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
# Tiles 104 to 115 of the even compensation pairing

The blocks of row groups 12 to 13 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 104, in slots of `7` bits. -/
def evenTile104Idx : ℕ :=
  0x488901e3868c

/-- The certified block outputs of tile 104, precomputed (`precomputed%`). -/
def evenTile104 : ℕ := precomputed% 24104 0xf238c50d1aee58a2
  computed_nat% (tileCert 22 9 28352 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 7 evenTile104Idx))

/-- The stored even tile `104` equals `tileCert` for row group `12`. Its column list
`evenTile104Idx` has length `7` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem evenTile104_eq : evenTile104 = tileCert 22 9 28352 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 7 evenTile104Idx) := by
  cega [fast]

/-- The column group indices of tile 105, in slots of `7` bits. -/
def evenTile105Idx : ℕ :=
  0x3464c172c54a13

/-- The certified block outputs of tile 105, precomputed (`precomputed%`). -/
def evenTile105 : ℕ := precomputed% 20432 0x7caa7216d4d40207
  computed_nat% (tileCert 22 9 21312 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 8 evenTile105Idx))

/-- The stored even tile `105` equals `tileCert` for row group `12`. Its column list
`evenTile105Idx` has length `8` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `21312` bits. -/
theorem evenTile105_eq : evenTile105 = tileCert 22 9 21312 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 8 evenTile105Idx) := by
  cega [fast]

/-- The column group indices of tile 106, in slots of `7` bits. -/
def evenTile106Idx : ℕ :=
  0x1223448501f3c74e1b

/-- The certified block outputs of tile 106, precomputed (`precomputed%`). -/
def evenTile106 : ℕ := precomputed% 15200 0xddb415c539b39257
  computed_nat% (tileCert 22 8 12864 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 10 evenTile106Idx))

/-- The stored even tile `106` equals `tileCert` for row group `12`. Its column list
`evenTile106Idx` has length `10` in `7`-bit slots; the stride is `22`, the halving
depth `8` and the block width `12864` bits. -/
theorem evenTile106_eq : evenTile106 = tileCert 22 8 12864 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 10 evenTile106Idx) := by
  cega [fast]

/-- The column group indices of tile 107, in slots of `7` bits. -/
def evenTile107Idx : ℕ :=
  0x3d78bd72d58ad529509d325

/-- The certified block outputs of tile 107, precomputed (`precomputed%`). -/
def evenTile107 : ℕ := precomputed% 46072 0x35cd63f79271e68b
  computed_nat% (tileCert 22 9 28352 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 13 evenTile107Idx))

/-- The stored even tile `107` equals `tileCert` for row group `12`. Its column list
`evenTile107Idx` has length `13` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem evenTile107_eq : evenTile107 = tileCert 22 9 28352 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 13 evenTile107Idx) := by
  cega [fast]

/-- The column group indices of tile 108, in slots of `7` bits. -/
def evenTile108Idx : ℕ :=
  0x4e9b325ca93223c68b121c28301fbe

/-- The certified block outputs of tile 108, precomputed (`precomputed%`). -/
def evenTile108 : ℕ := precomputed% 55320 0x1329720755a13139
  computed_nat% (tileCert 22 9 26944 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 17 evenTile108Idx))

/-- The stored even tile `108` equals `tileCert` for row group `12`. Its column list
`evenTile108Idx` has length `17` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `26944` bits. -/
theorem evenTile108_eq : evenTile108 = tileCert 22 9 26944 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 17 evenTile108Idx) := by
  cega [fast]

/-- The column group indices of tile 109, in slots of `7` bits. -/
def evenTile109Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f

/-- The certified block outputs of tile 109, precomputed (`precomputed%`). -/
def evenTile109 : ℕ := precomputed% 20296 0x4f9776c3aedaf740
  computed_nat% (tileCert 22 8 10048 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 17 evenTile109Idx))

/-- The stored even tile `109` equals `tileCert` for row group `12`. Its column list
`evenTile109Idx` has length `17` in `7`-bit slots; the stride is `22`, the halving
depth `8` and the block width `10048` bits. -/
theorem evenTile109_eq : evenTile109 = tileCert 22 8 10048 evenNodeRowE (evenGroup 12)
    (tileInput evenGroup 12 17 evenTile109Idx) := by
  cega [fast]

/-- The column group indices of tile 110, in slots of `7` bits. -/
def evenTile110Idx : ℕ :=
  0x4c911203c70d

/-- The certified block outputs of tile 110, precomputed (`precomputed%`). -/
def evenTile110 : ℕ := precomputed% 23928 0x63faaaa9a5bb800d
  computed_nat% (tileCert 22 9 28352 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 7 evenTile110Idx))

/-- The stored even tile `110` equals `tileCert` for row group `13`. Its column list
`evenTile110Idx` has length `7` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem evenTile110_eq : evenTile110 = tileCert 22 9 28352 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 7 evenTile110Idx) := by
  cega [fast]

/-- The column group indices of tile 111, in slots of `7` bits. -/
def evenTile111Idx : ℕ :=
  0x1c3668c982e58a94

/-- The certified block outputs of tile 111, precomputed (`precomputed%`). -/
def evenTile111 : ℕ := precomputed% 21512 0x75a09da3d7c0dfa3
  computed_nat% (tileCert 22 9 19904 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 9 evenTile111Idx))

/-- The stored even tile `111` equals `tileCert` for row group `13`. Its column list
`evenTile111Idx` has length `9` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `19904` bits. -/
theorem evenTile111_eq : evenTile111 = tileCert 22 9 19904 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 9 evenTile111Idx) := by
  cega [fast]

/-- The column group indices of tile 112, in slots of `7` bits. -/
def evenTile112Idx : ℕ :=
  0x9d325488d121407cf1d

/-- The certified block outputs of tile 112, precomputed (`precomputed%`). -/
def evenTile112 : ℕ := precomputed% 14872 0x6e5c48321e32914e
  computed_nat% (tileCert 22 8 11456 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 11 evenTile112Idx))

/-- The stored even tile `112` equals `tileCert` for row group `13`. Its column list
`evenTile112Idx` has length `11` in `7`-bit slots; the stride is `22`, the halving
depth `8` and the block width `11456` bits. -/
theorem evenTile112_eq : evenTile112 = tileCert 22 8 11456 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 11 evenTile112Idx) := by
  cega [fast]

/-- The column group indices of tile 113, in slots of `7` bits. -/
def evenTile113Idx : ℕ :=
  0x407ef9ebc5eb96ac56a94a8

/-- The certified block outputs of tile 113, precomputed (`precomputed%`). -/
def evenTile113 : ℕ := precomputed% 45544 0x4bce2f2560cc6e06
  computed_nat% (tileCert 22 9 28352 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 13 evenTile113Idx))

/-- The stored even tile `113` equals `tileCert` for row group `13`. Its column list
`evenTile113Idx` has length `13` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem evenTile113_eq : evenTile113 = tileCert 22 9 28352 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 13 evenTile113Idx) := by
  cega [fast]

/-- The column group indices of tile 114, in slots of `7` bits. -/
def evenTile114Idx : ℕ :=
  0x2951a13e74d992e549911e345890e141

/-- The certified block outputs of tile 114, precomputed (`precomputed%`). -/
def evenTile114 : ℕ := precomputed% 49184 0xc7e812e01afd4f8d
  computed_nat% (tileCert 22 9 22720 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 18 evenTile114Idx))

/-- The stored even tile `114` equals `tileCert` for row group `13`. Its column list
`evenTile114Idx` has length `18` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `22720` bits. -/
theorem evenTile114_eq : evenTile114 = tileCert 22 9 22720 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 18 evenTile114Idx) := by
  cega [fast]

/-- The column group indices of tile 115, in slots of `7` bits. -/
def evenTile115Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53

/-- The certified block outputs of tile 115, precomputed (`precomputed%`). -/
def evenTile115 : ℕ := precomputed% 11048 0x8b3fff40252299ee
  computed_nat% (tileCert 22 7 7232 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 13 evenTile115Idx))

/-- The stored even tile `115` equals `tileCert` for row group `13`. Its column list
`evenTile115Idx` has length `13` in `7`-bit slots; the stride is `22`, the halving
depth `7` and the block width `7232` bits. -/
theorem evenTile115_eq : evenTile115 = tileCert 22 7 7232 evenNodeRowE (evenGroup 13)
    (tileInput evenGroup 13 13 evenTile115Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
