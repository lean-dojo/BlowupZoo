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
# Tiles 140 to 152 of the even compensation pairing

The blocks of row groups 18 to 21 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 140, in slots of `7` bits. -/
def evenTile140Idx : ℕ :=
  0x2d59b15eb55a94e951a13e74d992e549911e345

/-- The certified block outputs of tile 140, precomputed (`precomputed%`). -/
def evenTile140 : ℕ := precomputed% 40128 0xae24fd2060bd18c6
  computed_nat% (tileCert 18 8 15168 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 22 evenTile140Idx))

/-- The stored even tile `140` equals `tileCert` for row group `18`. Its column list
`evenTile140Idx` has length `22` in `7`-bit slots; the stride is `18`, the halving
depth `8` and the block width `15168` bits. -/
theorem evenTile140_eq : evenTile140 = tileCert 18 8 15168 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 22 evenTile140Idx) := by
  cega [fast]

/-- The column group indices of tile 141, in slots of `7` bits. -/
def evenTile141Idx : ℕ :=
  0x5fbd76e5b

/-- The certified block outputs of tile 141, precomputed (`precomputed%`). -/
def evenTile141 : ℕ := precomputed% 1416 0x2f8f03a85dd4c63a
  computed_nat% (tileCert 18 6 2496 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 5 evenTile141Idx))

/-- The stored even tile `141` equals `tileCert` for row group `18`. Its column list
`evenTile141Idx` has length `5` in `7`-bit slots; the stride is `18`, the halving
depth `6` and the block width `2496` bits. -/
theorem evenTile141_eq : evenTile141 = tileCert 18 6 2496 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 5 evenTile141Idx) := by
  cega [fast]

/-- The column group indices of tile 142, in slots of `7` bits. -/
def evenTile142Idx : ℕ :=
  0x1b3464c172c54a13

/-- The certified block outputs of tile 142, precomputed (`precomputed%`). -/
def evenTile142 : ℕ := precomputed% 17760 0xa9846d15a6decf22
  computed_nat% (tileCert 17 8 16512 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 9 evenTile142Idx))

/-- The stored even tile `142` equals `tileCert` for row group `19`. Its column list
`evenTile142Idx` has length `9` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem evenTile142_eq : evenTile142 = tileCert 17 8 16512 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 9 evenTile142Idx) := by
  cega [fast]

/-- The column group indices of tile 143, in slots of `7` bits. -/
def evenTile143Idx : ℕ :=
  0x992a446890a03e78e9c

/-- The certified block outputs of tile 143, precomputed (`precomputed%`). -/
def evenTile143 : ℕ := precomputed% 12912 0x50108920ca0563da
  computed_nat% (tileCert 17 8 9984 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 11 evenTile143Idx))

/-- The stored even tile `143` equals `tileCert` for row group `19`. Its column list
`evenTile143Idx` has length `11` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `9984` bits. -/
theorem evenTile143_eq : evenTile143 = tileCert 17 8 9984 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 11 evenTile143Idx) := by
  cega [fast]

/-- The column group indices of tile 144, in slots of `7` bits. -/
def evenTile144Idx : ℕ :=
  0x1223c68b121af5cb562b54a5427

/-- The certified block outputs of tile 144, precomputed (`precomputed%`). -/
def evenTile144 : ℕ := precomputed% 30416 0xef65abec06b14191
  computed_nat% (tileCert 17 8 16512 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 15 evenTile144Idx))

/-- The stored even tile `144` equals `tileCert` for row group `19`. Its column list
`evenTile144Idx` has length `15` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem evenTile144_eq : evenTile144 = tileCert 17 8 16512 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 15 evenTile144Idx) := by
  cega [fast]

/-- The column group indices of tile 145, in slots of `7` bits. -/
def evenTile145Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 145, precomputed (`precomputed%`). -/
def evenTile145 : ℕ := precomputed% 33600 0xf1ec3dad57f4f2be
  computed_nat% (tileCert 17 8 12160 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 23 evenTile145Idx))

/-- The stored even tile `145` equals `tileCert` for row group `19`. Its column list
`evenTile145Idx` has length `23` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `12160` bits. -/
theorem evenTile145_eq : evenTile145 = tileCert 17 8 12160 evenNodeRowE (evenGroup 19)
    (tileInput evenGroup 19 23 evenTile145Idx) := by
  cega [fast]

/-- The column group indices of tile 146, in slots of `7` bits. -/
def evenTile146Idx : ℕ :=
  0xe9c3668c982e58a94

/-- The certified block outputs of tile 146, precomputed (`precomputed%`). -/
def evenTile146 : ℕ := precomputed% 17392 0x7767fef3aba5da91
  computed_nat% (tileCert 16 8 14528 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 10 evenTile146Idx))

/-- The stored even tile `146` equals `tileCert` for row group `20`. Its column list
`evenTile146Idx` has length `10` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem evenTile146_eq : evenTile146 = tileCert 16 8 14528 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 10 evenTile146Idx) := by
  cega [fast]

/-- The column group indices of tile 147, in slots of `7` bits. -/
def evenTile147Idx : ℕ :=
  0x52a13a64a911a24280f9e

/-- The certified block outputs of tile 147, precomputed (`precomputed%`). -/
def evenTile147 : ℕ := precomputed% 11808 0xf9024e3d66fe2266
  computed_nat% (tileCert 16 7 8384 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 12 evenTile147Idx))

/-- The stored even tile `147` equals `tileCert` for row group `20`. Its column list
`evenTile147Idx` has length `12` in `7`-bit slots; the stride is `16`, the halving
depth `7` and the block width `8384` bits. -/
theorem evenTile147_eq : evenTile147 = tileCert 16 7 8384 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 12 evenTile147Idx) := by
  cega [fast]

/-- The column group indices of tile 148, in slots of `7` bits. -/
def evenTile148Idx : ℕ :=
  0x4e9b325ca93223c68b117ae5ab15aa

/-- The certified block outputs of tile 148, precomputed (`precomputed%`). -/
def evenTile148 : ℕ := precomputed% 30104 0xbd11617892c6aa47
  computed_nat% (tileCert 16 8 14528 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 17 evenTile148Idx))

/-- The stored even tile `148` equals `tileCert` for row group `20`. Its column list
`evenTile148Idx` has length `17` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem evenTile148_eq : evenTile148 = tileCert 16 8 14528 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 17 evenTile148Idx) := by
  cega [fast]

/-- The column group indices of tile 149, in slots of `7` bits. -/
def evenTile149Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f

/-- The certified block outputs of tile 149, precomputed (`precomputed%`). -/
def evenTile149 : ℕ := precomputed% 14872 0x852a9e299ff8a9f5
  computed_nat% (tileCert 16 7 7360 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 17 evenTile149Idx))

/-- The stored even tile `149` equals `tileCert` for row group `20`. Its column list
`evenTile149Idx` has length `17` in `7`-bit slots; the stride is `16`, the halving
depth `7` and the block width `7360` bits. -/
theorem evenTile149_eq : evenTile149 = tileCert 16 7 7360 evenNodeRowE (evenGroup 20)
    (tileInput evenGroup 20 17 evenTile149Idx) := by
  cega [fast]

/-- The column group indices of tile 150, in slots of `7` bits. -/
def evenTile150Idx : ℕ :=
  0xf1d386cd19305cb15

/-- The certified block outputs of tile 150, precomputed (`precomputed%`). -/
def evenTile150 : ℕ := precomputed% 17392 0xac577582534a7aa4
  computed_nat% (tileCert 16 8 14528 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 10 evenTile150Idx))

/-- The stored even tile `150` equals `tileCert` for row group `21`. Its column list
`evenTile150Idx` has length `10` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem evenTile150_eq : evenTile150 = tileCert 16 8 14528 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 10 evenTile150Idx) := by
  cega [fast]

/-- The column group indices of tile 151, in slots of `7` bits. -/
def evenTile151Idx : ℕ :=
  0x54a54274c95223448501f

/-- The certified block outputs of tile 151, precomputed (`precomputed%`). -/
def evenTile151 : ℕ := precomputed% 10400 0xd49f4e5032a18821
  computed_nat% (tileCert 16 7 7360 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 12 evenTile151Idx))

/-- The stored even tile `151` equals `tileCert` for row group `21`. Its column list
`evenTile151Idx` has length `12` in `7`-bit slots; the stride is `16`, the halving
depth `7` and the block width `7360` bits. -/
theorem evenTile151_eq : evenTile151 = tileCert 16 7 7360 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 12 evenTile151Idx) := by
  cega [fast]

/-- The column group indices of tile 152, in slots of `7` bits. -/
def evenTile152Idx : ℕ :=
  0x284f9d3664b95264478d1622f5cb562b

/-- The certified block outputs of tile 152, precomputed (`precomputed%`). -/
def evenTile152 : ℕ := precomputed% 31664 0x1795f7c671b4dd41
  computed_nat% (tileCert 16 8 14528 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 18 evenTile152Idx))

/-- The stored even tile `152` equals `tileCert` for row group `21`. Its column list
`evenTile152Idx` has length `18` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem evenTile152_eq : evenTile152 = tileCert 16 8 14528 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 18 evenTile152Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
