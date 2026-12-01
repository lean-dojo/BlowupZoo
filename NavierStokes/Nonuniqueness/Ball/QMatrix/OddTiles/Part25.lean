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
# Tiles 280 to 291 of the odd compensation pairing

The blocks of row groups 66 to 71 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 280, in slots of `7` bits. -/
def oddTile280Idx : ℕ :=
  0x1529509d325488d121407cf1d386cd19305cb15

/-- The certified block outputs of tile 280, precomputed (`precomputed%`). -/
def oddTile280 : ℕ := precomputed% 40784 0x51259d3594ec0dc4
  computed_nat% (tileCert 17 8 15424 oddNodeRowE (oddGroup 66)
    (tileInput oddGroup 66 22 oddTile280Idx))

/-- The stored odd tile `280` equals `tileCert` for row group `66`. Its column list
`oddTile280Idx` has length `22` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `15424` bits. -/
theorem oddTile280_eq : oddTile280 = tileCert 17 8 15424 oddNodeRowE (oddGroup 66)
    (tileInput oddGroup 66 22 oddTile280Idx) := by
  cega [fast]

/-- The column group indices of tile 281, in slots of `7` bits. -/
def oddTile281Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549911e345890e12f5cb562b

/-- The certified block outputs of tile 281, precomputed (`precomputed%`). -/
def oddTile281 : ℕ := precomputed% 68272 0x0c171f3581f7473b
  computed_nat% (tileCert 17 8 16512 oddNodeRowE (oddGroup 66)
    (tileInput oddGroup 66 34 oddTile281Idx))

/-- The stored odd tile `281` equals `tileCert` for row group `66`. Its column list
`oddTile281Idx` has length `34` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem oddTile281_eq : oddTile281 = tileCert 17 8 16512 oddNodeRowE (oddGroup 66)
    (tileInput oddGroup 66 34 oddTile281Idx) := by
  cega [fast]

/-- The column group indices of tile 282, in slots of `7` bits. -/
def oddTile282Idx : ℕ :=
  0xb15aa52a13a64a911a24280f9e3a70d9a3260b96

/-- The certified block outputs of tile 282, precomputed (`precomputed%`). -/
def oddTile282 : ℕ := precomputed% 37288 0x05ce900a51c30cbb
  computed_nat% (tileCert 16 8 13504 oddNodeRowE (oddGroup 67)
    (tileInput oddGroup 67 23 oddTile282Idx))

/-- The stored odd tile `282` equals `tileCert` for row group `67`. Its column list
`oddTile282Idx` has length `23` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `13504` bits. -/
theorem oddTile282_eq : oddTile282 = tileCert 16 8 13504 oddNodeRowE (oddGroup 67)
    (tileInput oddGroup 67 23 oddTile282Idx) := by
  cega [fast]

/-- The column group indices of tile 283, in slots of `7` bits. -/
def oddTile283Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c486bd72d

/-- The certified block outputs of tile 283, precomputed (`precomputed%`). -/
def oddTile283 : ℕ := precomputed% 54632 0xd12f2347e557f068
  computed_nat% (tileCert 16 8 14528 oddNodeRowE (oddGroup 67)
    (tileInput oddGroup 67 31 oddTile283Idx))

/-- The stored odd tile `283` equals `tileCert` for row group `67`. Its column list
`oddTile283Idx` has length `31` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem oddTile283_eq : oddTile283 = tileCert 16 8 14528 oddNodeRowE (oddGroup 67)
    (tileInput oddGroup 67 31 oddTile283Idx) := by
  cega [fast]

/-- The column group indices of tile 284, in slots of `7` bits. -/
def oddTile284Idx : ℕ :=
  0xb15aa52a13a64a911a24280f9e3a70d9a3260b96

/-- The certified block outputs of tile 284, precomputed (`precomputed%`). -/
def oddTile284 : ℕ := precomputed% 37288 0x492bd2ec998ed312
  computed_nat% (tileCert 16 8 13504 oddNodeRowE (oddGroup 68)
    (tileInput oddGroup 68 23 oddTile284Idx))

/-- The stored odd tile `284` equals `tileCert` for row group `68`. Its column list
`oddTile284Idx` has length `23` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `13504` bits. -/
theorem oddTile284_eq : oddTile284 = tileCert 16 8 13504 oddNodeRowE (oddGroup 68)
    (tileInput oddGroup 68 23 oddTile284Idx) := by
  cega [fast]

/-- The column group indices of tile 285, in slots of `7` bits. -/
def oddTile285Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549911e34588bd72d

/-- The certified block outputs of tile 285, precomputed (`precomputed%`). -/
def oddTile285 : ℕ := precomputed% 52816 0xfe547c166a5e64a4
  computed_nat% (tileCert 16 8 14528 oddNodeRowE (oddGroup 68)
    (tileInput oddGroup 68 30 oddTile285Idx))

/-- The stored odd tile `285` equals `tileCert` for row group `68`. Its column list
`oddTile285Idx` has length `30` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem oddTile285_eq : oddTile285 = tileCert 16 8 14528 oddNodeRowE (oddGroup 68)
    (tileInput oddGroup 68 30 oddTile285Idx) := by
  cega [fast]

/-- The column group indices of tile 286, in slots of `7` bits. -/
def oddTile286Idx : ℕ :=
  0x5cb562b54a54274c95223448501f3c74e1b3464c17

/-- The certified block outputs of tile 286, precomputed (`precomputed%`). -/
def oddTile286 : ℕ := precomputed% 33816 0x31fa024647f5042a
  computed_nat% (tileCert 15 8 11712 oddNodeRowE (oddGroup 69)
    (tileInput oddGroup 69 24 oddTile286Idx))

/-- The stored odd tile `286` equals `tileCert` for row group `69`. Its column list
`oddTile286Idx` has length `24` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `11712` bits. -/
theorem oddTile286_eq : oddTile286 = tileCert 15 8 11712 oddNodeRowE (oddGroup 69)
    (tileInput oddGroup 69 24 oddTile286Idx) := by
  cega [fast]

/-- The column group indices of tile 287, in slots of `7` bits. -/
def oddTile287Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2af

/-- The certified block outputs of tile 287, precomputed (`precomputed%`). -/
def oddTile287 : ℕ := precomputed% 41328 0xd55fa23fdfd3ed9c
  computed_nat% (tileCert 15 8 12672 oddNodeRowE (oddGroup 69)
    (tileInput oddGroup 69 27 oddTile287Idx))

/-- The stored odd tile `287` equals `tileCert` for row group `69`. Its column list
`oddTile287Idx` has length `27` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem oddTile287_eq : oddTile287 = tileCert 15 8 12672 oddNodeRowE (oddGroup 69)
    (tileInput oddGroup 69 27 oddTile287Idx) := by
  cega [fast]

/-- The column group indices of tile 288, in slots of `7` bits. -/
def oddTile288Idx : ℕ :=
  0x24478cbd72d58ad529509d325488d121407cf1d386cd19

/-- The certified block outputs of tile 288, precomputed (`precomputed%`). -/
def oddTile288 : ℕ := precomputed% 35456 0x2ed019ed652fc0b7
  computed_nat% (tileCert 14 8 10944 oddNodeRowE (oddGroup 70)
    (tileInput oddGroup 70 26 oddTile288Idx))

/-- The stored odd tile `288` equals `tileCert` for row group `70`. Its column list
`oddTile288Idx` has length `26` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile288_eq : oddTile288 = tileCert 14 8 10944 oddNodeRowE (oddGroup 70)
    (tileInput oddGroup 70 26 oddTile288Idx) := by
  cega [fast]

/-- The column group indices of tile 289, in slots of `7` bits. -/
def oddTile289Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 289, precomputed (`precomputed%`). -/
def oddTile289 : ℕ := precomputed% 24160 0x3998d27d1df460fd
  computed_nat% (tileCert 14 8 9152 oddNodeRowE (oddGroup 70)
    (tileInput oddGroup 70 22 oddTile289Idx))

/-- The stored odd tile `289` equals `tileCert` for row group `70`. Its column list
`oddTile289Idx` has length `22` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `9152` bits. -/
theorem oddTile289_eq : oddTile289 = tileCert 14 8 9152 oddNodeRowE (oddGroup 70)
    (tileInput oddGroup 70 22 oddTile289Idx) := by
  cega [fast]

/-- The column group indices of tile 290, in slots of `7` bits. -/
def oddTile290Idx : ℕ :=
  0x24c88ebd72d58ad529509d325488d121407cf1d386cd19

/-- The certified block outputs of tile 290, precomputed (`precomputed%`). -/
def oddTile290 : ℕ := precomputed% 35344 0x1337ebcf1e881392
  computed_nat% (tileCert 14 8 10944 oddNodeRowE (oddGroup 71)
    (tileInput oddGroup 71 26 oddTile290Idx))

/-- The stored odd tile `290` equals `tileCert` for row group `71`. Its column list
`oddTile290Idx` has length `26` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile290_eq : oddTile290 = tileCert 14 8 10944 oddNodeRowE (oddGroup 71)
    (tileInput oddGroup 71 26 oddTile290Idx) := by
  cega [fast]

/-- The column group indices of tile 291, in slots of `7` bits. -/
def oddTile291Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce9b325ca

/-- The certified block outputs of tile 291, precomputed (`precomputed%`). -/
def oddTile291 : ℕ := precomputed% 23016 0x5f548c75ce224bad
  computed_nat% (tileCert 14 8 9152 oddNodeRowE (oddGroup 71)
    (tileInput oddGroup 71 21 oddTile291Idx))

/-- The stored odd tile `291` equals `tileCert` for row group `71`. Its column list
`oddTile291Idx` has length `21` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `9152` bits. -/
theorem oddTile291_eq : oddTile291 = tileCert 14 8 9152 oddNodeRowE (oddGroup 71)
    (tileInput oddGroup 71 21 oddTile291Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
