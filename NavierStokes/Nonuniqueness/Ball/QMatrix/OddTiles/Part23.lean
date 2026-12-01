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
# Tiles 260 to 268 of the odd compensation pairing

The blocks of row groups 59 to 61 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 260, in slots of `7` bits. -/
def oddTile260Idx : ℕ :=
  0x386cd19305cb15284c911203c70d

/-- The certified block outputs of tile 260, precomputed (`precomputed%`). -/
def oddTile260 : ℕ := precomputed% 57240 0xb00a94568180403c
  computed_nat% (tileCert 23 9 29632 oddNodeRowE (oddGroup 59)
    (tileInput oddGroup 59 16 oddTile260Idx))

/-- The stored odd tile `260` equals `tileCert` for row group `59`. Its column list
`oddTile260Idx` has length `16` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `29632` bits. -/
theorem oddTile260_eq : oddTile260 = tileCert 23 9 29632 oddNodeRowE (oddGroup 59)
    (tileInput oddGroup 59 16 oddTile260Idx) := by
  cega [fast]

/-- The column group indices of tile 261, in slots of `7` bits. -/
def oddTile261Idx : ℕ :=
  0x7ef9ebc76bd72d58ad529509d325488d121407cf1d

/-- The certified block outputs of tile 261, precomputed (`precomputed%`). -/
def oddTile261 : ℕ := precomputed% 92760 0xa02fab27b79eac76
  computed_nat% (tileCert 23 9 31104 oddNodeRowE (oddGroup 59)
    (tileInput oddGroup 59 24 oddTile261Idx))

/-- The stored odd tile `261` equals `tileCert` for row group `59`. Its column list
`oddTile261Idx` has length `24` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `31104` bits. -/
theorem oddTile261_eq : oddTile261 = tileCert 23 9 31104 oddNodeRowE (oddGroup 59)
    (tileInput oddGroup 59 24 oddTile261Idx) := by
  cega [fast]

/-- The column group indices of tile 262, in slots of `7` bits. -/
def oddTile262Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c0

/-- The certified block outputs of tile 262, precomputed (`precomputed%`). -/
def oddTile262 : ℕ := precomputed% 94768 0x4bd96fb927eedab2
  computed_nat% (tileCert 23 9 25216 oddNodeRowE (oddGroup 59)
    (tileInput oddGroup 59 31 oddTile262Idx))

/-- The stored odd tile `262` equals `tileCert` for row group `59`. Its column list
`oddTile262Idx` has length `31` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `25216` bits. -/
theorem oddTile262_eq : oddTile262 = tileCert 23 9 25216 oddNodeRowE (oddGroup 59)
    (tileInput oddGroup 59 31 oddTile262Idx) := by
  cega [fast]

/-- The column group indices of tile 263, in slots of `7` bits. -/
def oddTile263Idx : ℕ :=
  0x1e3a70d9a3260b962a50992224078e

/-- The certified block outputs of tile 263, precomputed (`precomputed%`). -/
def oddTile263 : ℕ := precomputed% 55320 0xdab63494cf08f45e
  computed_nat% (tileCert 22 9 26944 oddNodeRowE (oddGroup 60)
    (tileInput oddGroup 60 17 oddTile263Idx))

/-- The stored odd tile `263` equals `tileCert` for row group `60`. Its column list
`oddTile263Idx` has length `17` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `26944` bits. -/
theorem oddTile263_eq : oddTile263 = tileCert 22 9 26944 oddNodeRowE (oddGroup 60)
    (tileInput oddGroup 60 17 oddTile263Idx) := by
  cega [fast]

/-- The column group indices of tile 264, in slots of `7` bits. -/
def oddTile264Idx : ℕ :=
  0x2243850603f7cf5e2f5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 264, precomputed (`precomputed%`). -/
def oddTile264 : ℕ := precomputed% 91088 0x0f4c3769d3bab942
  computed_nat% (tileCert 22 9 28352 oddNodeRowE (oddGroup 60)
    (tileInput oddGroup 60 26 oddTile264Idx))

/-- The stored odd tile `264` equals `tileCert` for row group `60`. Its column list
`oddTile264Idx` has length `26` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem oddTile264_eq : oddTile264 = tileCert 22 9 28352 oddNodeRowE (oddGroup 60)
    (tileInput oddGroup 60 26 oddTile264Idx) := by
  cega [fast]

/-- The column group indices of tile 265, in slots of `7` bits. -/
def oddTile265Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549911e345

/-- The certified block outputs of tile 265, precomputed (`precomputed%`). -/
def oddTile265 : ℕ := precomputed% 58000 0x274efbdf8d4a11a3
  computed_nat% (tileCert 22 9 18496 oddNodeRowE (oddGroup 60)
    (tileInput oddGroup 60 26 oddTile265Idx))

/-- The stored odd tile `265` equals `tileCert` for row group `60`. Its column list
`oddTile265Idx` has length `26` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `18496` bits. -/
theorem oddTile265_eq : oddTile265 = tileCert 22 9 18496 oddNodeRowE (oddGroup 60)
    (tileInput oddGroup 60 26 oddTile265Idx) := by
  cega [fast]

/-- The column group indices of tile 266, in slots of `7` bits. -/
def oddTile266Idx : ℕ :=
  0x1f3c74e1b3464c172c54a13244480f

/-- The certified block outputs of tile 266, precomputed (`precomputed%`). -/
def oddTile266 : ℕ := precomputed% 49968 0xd1effad59f5a35b9
  computed_nat% (tileCert 21 9 24384 oddNodeRowE (oddGroup 61)
    (tileInput oddGroup 61 17 oddTile266Idx))

/-- The stored odd tile `266` equals `tileCert` for row group `61`. Its column list
`oddTile266Idx` has length `17` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `24384` bits. -/
theorem oddTile266_eq : oddTile266 = tileCert 21 9 24384 oddNodeRowE (oddGroup 61)
    (tileInput oddGroup 61 17 oddTile266Idx) := by
  cega [fast]

/-- The column group indices of tile 267, in slots of `7` bits. -/
def oddTile267Idx : ℕ :=
  0x11e345890e14180fdf3d5eb96ac56a94a84e992a446890a0

/-- The certified block outputs of tile 267, precomputed (`precomputed%`). -/
def oddTile267 : ℕ := precomputed% 85656 0xeeb0e63b05041597
  computed_nat% (tileCert 21 9 25728 oddNodeRowE (oddGroup 61)
    (tileInput oddGroup 61 27 oddTile267Idx))

/-- The stored odd tile `267` equals `tileCert` for row group `61`. Its column list
`oddTile267Idx` has length `27` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `25728` bits. -/
theorem oddTile267_eq : oddTile267 = tileCert 21 9 25728 oddNodeRowE (oddGroup 61)
    (tileInput oddGroup 61 27 oddTile267Idx) := by
  cega [fast]

/-- The column group indices of tile 268, in slots of `7` bits. -/
def oddTile268Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c8

/-- The certified block outputs of tile 268, precomputed (`precomputed%`). -/
def oddTile268 : ℕ := precomputed% 41376 0xfe3597f13e6965c2
  computed_nat% (tileCert 21 8 14976 oddNodeRowE (oddGroup 61)
    (tileInput oddGroup 61 23 oddTile268Idx))

/-- The stored odd tile `268` equals `tileCert` for row group `61`. Its column list
`oddTile268Idx` has length `23` in `7`-bit slots; the stride is `21`, the halving
depth `8` and the block width `14976` bits. -/
theorem oddTile268_eq : oddTile268 = tileCert 21 8 14976 oddNodeRowE (oddGroup 61)
    (tileInput oddGroup 61 23 oddTile268Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
