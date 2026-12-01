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
# Tiles 138 to 150 of the odd compensation pairing

The blocks of row groups 17 to 20 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 138, in slots of `7` bits. -/
def oddTile138Idx : ℕ :=
  0x14684f9d3664b95264478d16243850602f

/-- The certified block outputs of tile 138, precomputed (`precomputed%`). -/
def oddTile138 : ℕ := precomputed% 47880 0x7864398204c99e22
  computed_nat% (tileCert 19 9 20864 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 19 oddTile138Idx))

/-- The stored odd tile `138` equals `tileCert` for row group `17`. Its column list
`oddTile138Idx` has length `19` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `20864` bits. -/
theorem oddTile138_eq : oddTile138 = tileCert 19 9 20864 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 19 oddTile138Idx) := by
  cega [fast]

/-- The column group indices of tile 139, in slots of `7` bits. -/
def oddTile139Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2

/-- The certified block outputs of tile 139, precomputed (`precomputed%`). -/
def oddTile139 : ℕ := precomputed% 9584 0xedca66ea85ca351e
  computed_nat% (tileCert 19 7 6272 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 13 oddTile139Idx))

/-- The stored odd tile `139` equals `tileCert` for row group `17`. Its column list
`oddTile139Idx` has length `13` in `7`-bit slots; the stride is `19`, the halving
depth `7` and the block width `6272` bits. -/
theorem oddTile139_eq : oddTile139 = tileCert 19 7 6272 oddNodeRowE (oddGroup 17)
    (tileInput oddGroup 17 13 oddTile139Idx) := by
  cega [fast]

/-- The column group indices of tile 140, in slots of `7` bits. -/
def oddTile140Idx : ℕ :=
  0x1a3260b962a50992

/-- The certified block outputs of tile 140, precomputed (`precomputed%`). -/
def oddTile140 : ℕ := precomputed% 20088 0x6dad4efaac720b0b
  computed_nat% (tileCert 18 9 18624 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 9 oddTile140Idx))

/-- The stored odd tile `140` equals `tileCert` for row group `18`. Its column list
`oddTile140Idx` has length `9` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem oddTile140_eq : oddTile140 = tileCert 18 9 18624 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 9 oddTile140Idx) := by
  cega [fast]

/-- The column group indices of tile 141, in slots of `7` bits. -/
def oddTile141Idx : ℕ :=
  0x95223448501f3c74e1b

/-- The certified block outputs of tile 141, precomputed (`precomputed%`). -/
def oddTile141 : ℕ := precomputed% 15240 0xfa18f87945df7a83
  computed_nat% (tileCert 18 8 11712 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 11 oddTile141Idx))

/-- The stored odd tile `141` equals `tileCert` for row group `18`. Its column list
`oddTile141Idx` has length `11` in `7`-bit slots; the stride is `18`, the halving
depth `8` and the block width `11712` bits. -/
theorem oddTile141_eq : oddTile141 = tileCert 18 8 11712 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 11 oddTile141Idx) := by
  cega [fast]

/-- The column group indices of tile 142, in slots of `7` bits. -/
def oddTile142Idx : ℕ :=
  0x224385057ae5ab15aa52a13a6

/-- The certified block outputs of tile 142, precomputed (`precomputed%`). -/
def oddTile142 : ℕ := precomputed% 32304 0x2a80af725adbe529
  computed_nat% (tileCert 18 9 18624 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 14 oddTile142Idx))

/-- The stored odd tile `142` equals `tileCert` for row group `18`. Its column list
`oddTile142Idx` has length `14` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem oddTile142_eq : oddTile142 = tileCert 18 9 18624 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 14 oddTile142Idx) := by
  cega [fast]

/-- The column group indices of tile 143, in slots of `7` bits. -/
def oddTile143Idx : ℕ :=
  0x2d59b15eb55a94e951a13e74d992e549911e345

/-- The certified block outputs of tile 143, precomputed (`precomputed%`). -/
def oddTile143 : ℕ := precomputed% 40128 0x49ffb871dee7a4f7
  computed_nat% (tileCert 18 8 15168 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 22 oddTile143Idx))

/-- The stored odd tile `143` equals `tileCert` for row group `18`. Its column list
`oddTile143Idx` has length `22` in `7`-bit slots; the stride is `18`, the halving
depth `8` and the block width `15168` bits. -/
theorem oddTile143_eq : oddTile143 = tileCert 18 8 15168 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 22 oddTile143Idx) := by
  cega [fast]

/-- The column group indices of tile 144, in slots of `7` bits. -/
def oddTile144Idx : ℕ :=
  0xbd76e5b

/-- The certified block outputs of tile 144, precomputed (`precomputed%`). -/
def oddTile144 : ℕ := precomputed% 672 0xb4d057cbdf055c68
  computed_nat% (tileCert 18 5 1344 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 4 oddTile144Idx))

/-- The stored odd tile `144` equals `tileCert` for row group `18`. Its column list
`oddTile144Idx` has length `4` in `7`-bit slots; the stride is `18`, the halving
depth `5` and the block width `1344` bits. -/
theorem oddTile144_eq : oddTile144 = tileCert 18 5 1344 oddNodeRowE (oddGroup 18)
    (tileInput oddGroup 18 4 oddTile144Idx) := by
  cega [fast]

/-- The column group indices of tile 145, in slots of `7` bits. -/
def oddTile145Idx : ℕ :=
  0x1b3464c172c54a13

/-- The certified block outputs of tile 145, precomputed (`precomputed%`). -/
def oddTile145 : ℕ := precomputed% 17896 0xb0d7aba33e83379f
  computed_nat% (tileCert 17 8 16512 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 9 oddTile145Idx))

/-- The stored odd tile `145` equals `tileCert` for row group `19`. Its column list
`oddTile145Idx` has length `9` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem oddTile145_eq : oddTile145 = tileCert 17 8 16512 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 9 oddTile145Idx) := by
  cega [fast]

/-- The column group indices of tile 146, in slots of `7` bits. -/
def oddTile146Idx : ℕ :=
  0x992a446890a03e78e9c

/-- The certified block outputs of tile 146, precomputed (`precomputed%`). -/
def oddTile146 : ℕ := precomputed% 13048 0x728913328107e694
  computed_nat% (tileCert 17 8 9984 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 11 oddTile146Idx))

/-- The stored odd tile `146` equals `tileCert` for row group `19`. Its column list
`oddTile146Idx` has length `11` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `9984` bits. -/
theorem oddTile146_eq : oddTile146 = tileCert 17 8 9984 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 11 oddTile146Idx) := by
  cega [fast]

/-- The column group indices of tile 147, in slots of `7` bits. -/
def oddTile147Idx : ℕ :=
  0x11e345890e12f5cb562b54a5427

/-- The certified block outputs of tile 147, precomputed (`precomputed%`). -/
def oddTile147 : ℕ := precomputed% 30552 0xca77d7c967d7ce74
  computed_nat% (tileCert 17 8 16512 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 15 oddTile147Idx))

/-- The stored odd tile `147` equals `tileCert` for row group `19`. Its column list
`oddTile147Idx` has length `15` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem oddTile147_eq : oddTile147 = tileCert 17 8 16512 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 15 oddTile147Idx) := by
  cega [fast]

/-- The column group indices of tile 148, in slots of `7` bits. -/
def oddTile148Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8

/-- The certified block outputs of tile 148, precomputed (`precomputed%`). -/
def oddTile148 : ℕ := precomputed% 33600 0xa1b690d919528541
  computed_nat% (tileCert 17 8 12160 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 23 oddTile148Idx))

/-- The stored odd tile `148` equals `tileCert` for row group `19`. Its column list
`oddTile148Idx` has length `23` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `12160` bits. -/
theorem oddTile148_eq : oddTile148 = tileCert 17 8 12160 oddNodeRowE (oddGroup 19)
    (tileInput oddGroup 19 23 oddTile148Idx) := by
  cega [fast]

/-- The column group indices of tile 149, in slots of `7` bits. -/
def oddTile149Idx : ℕ :=
  0x1c3668c982e58a94

/-- The certified block outputs of tile 149, precomputed (`precomputed%`). -/
def oddTile149 : ℕ := precomputed% 17760 0x5dc0b5806ff6b65d
  computed_nat% (tileCert 17 8 16512 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 9 oddTile149Idx))

/-- The stored odd tile `149` equals `tileCert` for row group `20`. Its column list
`oddTile149Idx` has length `9` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem oddTile149_eq : oddTile149 = tileCert 17 8 16512 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 9 oddTile149Idx) := by
  cega [fast]

/-- The column group indices of tile 150, in slots of `7` bits. -/
def oddTile150Idx : ℕ :=
  0x9d325488d121407cf1d

/-- The certified block outputs of tile 150, precomputed (`precomputed%`). -/
def oddTile150 : ℕ := precomputed% 12912 0xe419bf8ae69bcd82
  computed_nat% (tileCert 17 8 9984 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 11 oddTile150Idx))

/-- The stored odd tile `150` equals `tileCert` for row group `20`. Its column list
`oddTile150Idx` has length `11` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `9984` bits. -/
theorem oddTile150_eq : oddTile150 = tileCert 17 8 9984 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 11 oddTile150Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
