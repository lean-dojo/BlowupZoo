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
# Tiles 103 to 114 of the odd compensation pairing

The blocks of row groups 11 to 13 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 103, in slots of `7` bits. -/
def oddTile103Idx : ℕ :=
  0xad529509d325488d121

/-- The certified block outputs of tile 103, precomputed (`precomputed%`). -/
def oddTile103 : ℕ := precomputed% 12168 0x62585c6809dbcd03
  computed_nat% (tileCert 24 8 9408 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 11 oddTile103Idx))

/-- The stored odd tile `103` equals `tileCert` for row group `11`. Its column list
`oddTile103Idx` has length `11` in `7`-bit slots; the stride is `24`, the halving
depth `8` and the block width `9408` bits. -/
theorem oddTile103_eq : oddTile103 = tileCert 24 8 9408 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 11 oddTile103Idx) := by
  cega [fast]

/-- The column group indices of tile 104, in slots of `7` bits. -/
def oddTile104Idx : ℕ :=
  0x21c28301fbe7af1dba5eb96ac

/-- The certified block outputs of tile 104, precomputed (`precomputed%`). -/
def oddTile104 : ℕ := precomputed% 57936 0x93f653855e0332cb
  computed_nat% (tileCert 24 10 33984 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 14 oddTile104Idx))

/-- The stored odd tile `104` equals `tileCert` for row group `11`. Its column list
`oddTile104Idx` has length `14` in `7`-bit slots; the stride is `24`, the halving
depth `10` and the block width `33984` bits. -/
theorem oddTile104_eq : oddTile104 = tileCert 24 10 33984 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 14 oddTile104Idx) := by
  cega [fast]

/-- The column group indices of tile 105, in slots of `7` bits. -/
def oddTile105Idx : ℕ :=
  0x15aad4a74a8d09f3a6cc972a4c88f1a2c4

/-- The certified block outputs of tile 105, precomputed (`precomputed%`). -/
def oddTile105 : ℕ := precomputed% 49416 0xf2c9ff1c2d0e1aa1
  computed_nat% (tileCert 24 9 21696 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 19 oddTile105Idx))

/-- The stored odd tile `105` equals `tileCert` for row group `11`. Its column list
`oddTile105Idx` has length `19` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `21696` bits. -/
theorem oddTile105_eq : oddTile105 = tileCert 24 9 21696 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 19 oddTile105Idx) := by
  cega [fast]

/-- The column group indices of tile 106, in slots of `7` bits. -/
def oddTile106Idx : ℕ :=
  0xbd76e5bb566c57

/-- The certified block outputs of tile 106, precomputed (`precomputed%`). -/
def oddTile106 : ℕ := precomputed% 4416 0x7cc3450e3c01e821
  computed_nat% (tileCert 24 7 4800 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 8 oddTile106Idx))

/-- The stored odd tile `106` equals `tileCert` for row group `11`. Its column list
`oddTile106Idx` has length `8` in `7`-bit slots; the stride is `24`, the halving
depth `7` and the block width `4800` bits. -/
theorem oddTile106_eq : oddTile106 = tileCert 24 7 4800 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 8 oddTile106Idx) := by
  cega [fast]

/-- The column group indices of tile 107, in slots of `7` bits. -/
def oddTile107Idx : ℕ :=
  0x488901e3868c

/-- The certified block outputs of tile 107, precomputed (`precomputed%`). -/
def oddTile107 : ℕ := precomputed% 26296 0x10bf89b61fc1b70a
  computed_nat% (tileCert 23 9 31104 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 7 oddTile107Idx))

/-- The stored odd tile `107` equals `tileCert` for row group `12`. Its column list
`oddTile107Idx` has length `7` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `31104` bits. -/
theorem oddTile107_eq : oddTile107 = tileCert 23 9 31104 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 7 oddTile107Idx) := by
  cega [fast]

/-- The column group indices of tile 108, in slots of `7` bits. -/
def oddTile108Idx : ℕ :=
  0x3464c172c54a13

/-- The certified block outputs of tile 108, precomputed (`precomputed%`). -/
def oddTile108 : ℕ := precomputed% 21352 0xc84a8bbbc08c775d
  computed_nat% (tileCert 23 9 22272 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 8 oddTile108Idx))

/-- The stored odd tile `108` equals `tileCert` for row group `12`. Its column list
`oddTile108Idx` has length `8` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `22272` bits. -/
theorem oddTile108_eq : oddTile108 = tileCert 23 9 22272 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 8 oddTile108Idx) := by
  cega [fast]

/-- The column group indices of tile 109, in slots of `7` bits. -/
def oddTile109Idx : ℕ :=
  0x1223448501f3c74e1b

/-- The certified block outputs of tile 109, precomputed (`precomputed%`). -/
def oddTile109 : ℕ := precomputed% 17720 0x07476d0a54bcdbfb
  computed_nat% (tileCert 23 8 14912 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 10 oddTile109Idx))

/-- The stored odd tile `109` equals `tileCert` for row group `12`. Its column list
`oddTile109Idx` has length `10` in `7`-bit slots; the stride is `23`, the halving
depth `8` and the block width `14912` bits. -/
theorem oddTile109_eq : oddTile109 = tileCert 23 8 14912 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 10 oddTile109Idx) := by
  cega [fast]

/-- The column group indices of tile 110, in slots of `7` bits. -/
def oddTile110Idx : ℕ :=
  0x76bd72d58ad529509d325

/-- The certified block outputs of tile 110, precomputed (`precomputed%`). -/
def oddTile110 : ℕ := precomputed% 46656 0x8edcf498c3da3d06
  computed_nat% (tileCert 23 9 31104 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 12 oddTile110Idx))

/-- The stored odd tile `110` equals `tileCert` for row group `12`. Its column list
`oddTile110Idx` has length `12` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `31104` bits. -/
theorem oddTile110_eq : oddTile110 = tileCert 23 9 31104 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 12 oddTile110Idx) := by
  cega [fast]

/-- The column group indices of tile 111, in slots of `7` bits. -/
def oddTile111Idx : ℕ :=
  0x972a4c88f1a2c4870a0c07ef9ebc

/-- The certified block outputs of tile 111, precomputed (`precomputed%`). -/
def oddTile111 : ℕ := precomputed% 57240 0x247c7a471ea137ff
  computed_nat% (tileCert 23 9 29632 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 16 oddTile111Idx))

/-- The stored odd tile `111` equals `tileCert` for row group `12`. Its column list
`oddTile111Idx` has length `16` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `29632` bits. -/
theorem oddTile111_eq : oddTile111 = tileCert 23 9 29632 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 16 oddTile111Idx) := by
  cega [fast]

/-- The column group indices of tile 112, in slots of `7` bits. -/
def oddTile112Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc

/-- The certified block outputs of tile 112, precomputed (`precomputed%`). -/
def oddTile112 : ℕ := precomputed% 27136 0x52a8b3e76c44d34d
  computed_nat% (tileCert 23 8 11968 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 19 oddTile112Idx))

/-- The stored odd tile `112` equals `tileCert` for row group `12`. Its column list
`oddTile112Idx` has length `19` in `7`-bit slots; the stride is `23`, the halving
depth `8` and the block width `11968` bits. -/
theorem oddTile112_eq : oddTile112 = tileCert 23 8 11968 oddNodeRowE (oddGroup 12)
    (tileInput oddGroup 12 19 oddTile112Idx) := by
  cega [fast]

/-- The column group indices of tile 113, in slots of `7` bits. -/
def oddTile113Idx : ℕ :=
  0x4c911203c70d

/-- The certified block outputs of tile 113, precomputed (`precomputed%`). -/
def oddTile113 : ℕ := precomputed% 23928 0xf5c75863b084a307
  computed_nat% (tileCert 22 9 28352 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 7 oddTile113Idx))

/-- The stored odd tile `113` equals `tileCert` for row group `13`. Its column list
`oddTile113Idx` has length `7` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem oddTile113_eq : oddTile113 = tileCert 22 9 28352 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 7 oddTile113Idx) := by
  cega [fast]

/-- The column group indices of tile 114, in slots of `7` bits. -/
def oddTile114Idx : ℕ :=
  0x3668c982e58a94

/-- The certified block outputs of tile 114, precomputed (`precomputed%`). -/
def oddTile114 : ℕ := precomputed% 20432 0x91b644c7704305b0
  computed_nat% (tileCert 22 9 21312 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 8 oddTile114Idx))

/-- The stored odd tile `114` equals `tileCert` for row group `13`. Its column list
`oddTile114Idx` has length `8` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `21312` bits. -/
theorem oddTile114_eq : oddTile114 = tileCert 22 9 21312 oddNodeRowE (oddGroup 13)
    (tileInput oddGroup 13 8 oddTile114Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
