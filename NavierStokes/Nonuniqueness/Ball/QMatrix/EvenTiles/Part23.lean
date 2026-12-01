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
# Tiles 260 to 268 of the even compensation pairing

The blocks of row groups 59 to 62 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 260, in slots of `7` bits. -/
def evenTile260Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549911e345890e14180fdf3d

/-- The certified block outputs of tile 260, precomputed (`precomputed%`). -/
def evenTile260 : ℕ := precomputed% 126144 0xc274b69adbea712a
  computed_nat% (tileCert 23 9 29632 evenNodeRowE (evenGroup 59)
    (tileInput evenGroup 59 35 evenTile260Idx))

/-- The stored even tile `260` equals `tileCert` for row group `59`. Its column list
`evenTile260Idx` has length `35` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `29632` bits. -/
theorem evenTile260_eq : evenTile260 = tileCert 23 9 29632 evenNodeRowE (evenGroup 59)
    (tileInput evenGroup 59 35 evenTile260Idx) := by
  cega [fast]

/-- The column group indices of tile 261, in slots of `7` bits. -/
def evenTile261Idx : ℕ :=
  0x1e3a70d9a3260b962a50992224078e

/-- The certified block outputs of tile 261, precomputed (`precomputed%`). -/
def evenTile261 : ℕ := precomputed% 55320 0x86ff0a1316960c45
  computed_nat% (tileCert 22 9 26944 evenNodeRowE (evenGroup 60)
    (tileInput evenGroup 60 17 evenTile261Idx))

/-- The stored even tile `261` equals `tileCert` for row group `60`. Its column list
`evenTile261Idx` has length `17` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `26944` bits. -/
theorem evenTile261_eq : evenTile261 = tileCert 22 9 26944 evenNodeRowE (evenGroup 60)
    (tileInput evenGroup 60 17 evenTile261Idx) := by
  cega [fast]

/-- The column group indices of tile 262, in slots of `7` bits. -/
def evenTile262Idx : ℕ :=
  0x2243850603f7cf5e2f5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 262, precomputed (`precomputed%`). -/
def evenTile262 : ℕ := precomputed% 91088 0x012f75b43a71af87
  computed_nat% (tileCert 22 9 28352 evenNodeRowE (evenGroup 60)
    (tileInput evenGroup 60 26 evenTile262Idx))

/-- The stored even tile `262` equals `tileCert` for row group `60`. Its column list
`evenTile262Idx` has length `26` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem evenTile262_eq : evenTile262 = tileCert 22 9 28352 evenNodeRowE (evenGroup 60)
    (tileInput evenGroup 60 26 evenTile262Idx) := by
  cega [fast]

/-- The column group indices of tile 263, in slots of `7` bits. -/
def evenTile263Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549911e345

/-- The certified block outputs of tile 263, precomputed (`precomputed%`). -/
def evenTile263 : ℕ := precomputed% 60312 0x01e7ae8b846aeef2
  computed_nat% (tileCert 22 9 18496 evenNodeRowE (evenGroup 60)
    (tileInput evenGroup 60 27 evenTile263Idx))

/-- The stored even tile `263` equals `tileCert` for row group `60`. Its column list
`evenTile263Idx` has length `27` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `18496` bits. -/
theorem evenTile263_eq : evenTile263 = tileCert 22 9 18496 evenNodeRowE (evenGroup 60)
    (tileInput evenGroup 60 27 evenTile263Idx) := by
  cega [fast]

/-- The column group indices of tile 264, in slots of `7` bits. -/
def evenTile264Idx : ℕ :=
  0x1e3a70d9a3260b962a50992224078e

/-- The certified block outputs of tile 264, precomputed (`precomputed%`). -/
def evenTile264 : ℕ := precomputed% 55320 0xfcb3147afd4efa7c
  computed_nat% (tileCert 22 9 26944 evenNodeRowE (evenGroup 61)
    (tileInput evenGroup 61 17 evenTile264Idx))

/-- The stored even tile `264` equals `tileCert` for row group `61`. Its column list
`evenTile264Idx` has length `17` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `26944` bits. -/
theorem evenTile264_eq : evenTile264 = tileCert 22 9 26944 evenNodeRowE (evenGroup 61)
    (tileInput evenGroup 61 17 evenTile264Idx) := by
  cega [fast]

/-- The column group indices of tile 265, in slots of `7` bits. -/
def evenTile265Idx : ℕ :=
  0x22c4870a0c07ef9eaf5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 265, precomputed (`precomputed%`). -/
def evenTile265 : ℕ := precomputed% 90912 0xfc880dc4c9ddebb1
  computed_nat% (tileCert 22 9 28352 evenNodeRowE (evenGroup 61)
    (tileInput evenGroup 61 26 evenTile265Idx))

/-- The stored even tile `265` equals `tileCert` for row group `61`. Its column list
`evenTile265Idx` has length `26` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `28352` bits. -/
theorem evenTile265_eq : evenTile265 = tileCert 22 9 28352 evenNodeRowE (evenGroup 61)
    (tileInput evenGroup 61 26 evenTile265Idx) := by
  cega [fast]

/-- The column group indices of tile 266, in slots of `7` bits. -/
def evenTile266Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3427ce9b325ca93223c6

/-- The certified block outputs of tile 266, precomputed (`precomputed%`). -/
def evenTile266 : ℕ := precomputed% 58000 0x445e25c24ad88ad7
  computed_nat% (tileCert 22 9 18496 evenNodeRowE (evenGroup 61)
    (tileInput evenGroup 61 26 evenTile266Idx))

/-- The stored even tile `266` equals `tileCert` for row group `61`. Its column list
`evenTile266Idx` has length `26` in `7`-bit slots; the stride is `22`, the halving
depth `9` and the block width `18496` bits. -/
theorem evenTile266_eq : evenTile266 = tileCert 22 9 18496 evenNodeRowE (evenGroup 61)
    (tileInput evenGroup 61 26 evenTile266Idx) := by
  cega [fast]

/-- The column group indices of tile 267, in slots of `7` bits. -/
def evenTile267Idx : ℕ :=
  0x101f3c74e1b3464c172c54a13244480f

/-- The certified block outputs of tile 267, precomputed (`precomputed%`). -/
def evenTile267 : ℕ := precomputed% 52848 0xd9705d7f531ed8bf
  computed_nat% (tileCert 21 9 24384 evenNodeRowE (evenGroup 62)
    (tileInput evenGroup 62 18 evenTile267Idx))

/-- The stored even tile `267` equals `tileCert` for row group `62`. Its column list
`evenTile267Idx` has length `18` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `24384` bits. -/
theorem evenTile267_eq : evenTile267 = tileCert 21 9 24384 evenNodeRowE (evenGroup 62)
    (tileInput evenGroup 62 18 evenTile267Idx) := by
  cega [fast]

/-- The column group indices of tile 268, in slots of `7` bits. -/
def evenTile268Idx : ℕ :=
  0x95264478d16243850603f7cbd72d58ad529509d325488d121

/-- The certified block outputs of tile 268, precomputed (`precomputed%`). -/
def evenTile268 : ℕ := precomputed% 88536 0x8e35728baefe81b1
  computed_nat% (tileCert 21 9 25728 evenNodeRowE (evenGroup 62)
    (tileInput evenGroup 62 28 evenTile268Idx))

/-- The stored even tile `268` equals `tileCert` for row group `62`. Its column list
`evenTile268Idx` has length `28` in `7`-bit slots; the stride is `21`, the halving
depth `9` and the block width `25728` bits. -/
theorem evenTile268_eq : evenTile268 = tileCert 21 9 25728 evenNodeRowE (evenGroup 62)
    (tileInput evenGroup 62 28 evenTile268Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
