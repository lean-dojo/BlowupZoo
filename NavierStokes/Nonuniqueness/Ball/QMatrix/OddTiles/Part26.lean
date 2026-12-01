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
# Tiles 292 to 306 of the odd compensation pairing

The blocks of row groups 72 to 82 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 292, in slots of `7` bits. -/
def oddTile292Idx : ℕ :=
  0x9b325ca93217ae5ab15aa52a13a64a911a24280f9e3a70d9a

/-- The certified block outputs of tile 292, precomputed (`precomputed%`). -/
def oddTile292 : ℕ := precomputed% 32392 0x8d904a9443c60052
  computed_nat% (tileCert 13 8 9344 oddNodeRowE (oddGroup 72)
    (tileInput oddGroup 72 28 oddTile292Idx))

/-- The stored odd tile `292` equals `tileCert` for row group `72`. Its column list
`oddTile292Idx` has length `28` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem oddTile292_eq : oddTile292 = tileCert 13 8 9344 oddNodeRowE (oddGroup 72)
    (tileInput oddGroup 72 28 oddTile292Idx) := by
  cega [fast]

/-- The column group indices of tile 293, in slots of `7` bits. -/
def oddTile293Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce

/-- The certified block outputs of tile 293, precomputed (`precomputed%`). -/
def oddTile293 : ℕ := precomputed% 12160 0x9012495ed99f6ca6
  computed_nat% (tileCert 13 7 6016 oddNodeRowE (oddGroup 72)
    (tileInput oddGroup 72 17 oddTile293Idx))

/-- The stored odd tile `293` equals `tileCert` for row group `72`. Its column list
`oddTile293Idx` has length `17` in `7`-bit slots; the stride is `13`, the halving
depth `7` and the block width `6016` bits. -/
theorem oddTile293_eq : oddTile293 = tileCert 13 7 6016 oddNodeRowE (oddGroup 72)
    (tileInput oddGroup 72 17 oddTile293Idx) := by
  cega [fast]

/-- The column group indices of tile 294, in slots of `7` bits. -/
def oddTile294Idx : ℕ :=
  0x14e951a13e74d992e5495eb96ac56a94a84e992a446890a03e78e9c

/-- The certified block outputs of tile 294, precomputed (`precomputed%`). -/
def oddTile294 : ℕ := precomputed% 30024 0xfc2d15177fa4d046
  computed_nat% (tileCert 12 7 7872 oddNodeRowE (oddGroup 73)
    (tileInput oddGroup 73 31 oddTile294Idx))

/-- The stored odd tile `294` equals `tileCert` for row group `73`. Its column list
`oddTile294Idx` has length `31` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile294_eq : oddTile294 = tileCert 12 7 7872 oddNodeRowE (oddGroup 73)
    (tileInput oddGroup 73 31 oddTile294Idx) := by
  cega [fast]

/-- The column group indices of tile 295, in slots of `7` bits. -/
def oddTile295Idx : ℕ :=
  0x17aedcb76acd8af5aad4

/-- The certified block outputs of tile 295, precomputed (`precomputed%`). -/
def oddTile295 : ℕ := precomputed% 4200 0xf9aa074405842ee2
  computed_nat% (tileCert 12 6 3264 oddNodeRowE (oddGroup 73)
    (tileInput oddGroup 73 11 oddTile295Idx))

/-- The stored odd tile `295` equals `tileCert` for row group `73`. Its column list
`oddTile295Idx` has length `11` in `7`-bit slots; the stride is `12`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile295_eq : oddTile295 = tileCert 12 6 3264 oddNodeRowE (oddGroup 73)
    (tileInput oddGroup 73 11 oddTile295Idx) := by
  cega [fast]

/-- The column group indices of tile 296, in slots of `7` bits. -/
def oddTile296Idx : ℕ :=
  0x1529d2a3427ce9b325ca5eb96ac56a94a84e992a446890a03e78e9c

/-- The certified block outputs of tile 296, precomputed (`precomputed%`). -/
def oddTile296 : ℕ := precomputed% 29928 0x7eced71a6790b9bc
  computed_nat% (tileCert 12 7 7872 oddNodeRowE (oddGroup 74)
    (tileInput oddGroup 74 31 oddTile296Idx))

/-- The stored odd tile `296` equals `tileCert` for row group `74`. Its column list
`oddTile296Idx` has length `31` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile296_eq : oddTile296 = tileCert 12 7 7872 oddNodeRowE (oddGroup 74)
    (tileInput oddGroup 74 31 oddTile296Idx) := by
  cega [fast]

/-- The column group indices of tile 297, in slots of `7` bits. -/
def oddTile297Idx : ℕ :=
  0x2f5db96ed59b15eb55

/-- The certified block outputs of tile 297, precomputed (`precomputed%`). -/
def oddTile297 : ℕ := precomputed% 3792 0x2490add25666256c
  computed_nat% (tileCert 12 6 3264 oddNodeRowE (oddGroup 74)
    (tileInput oddGroup 74 10 oddTile297Idx))

/-- The stored odd tile `297` equals `tileCert` for row group `74`. Its column list
`oddTile297Idx` has length `10` in `7`-bit slots; the stride is `12`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile297_eq : oddTile297 = tileCert 12 6 3264 oddNodeRowE (oddGroup 74)
    (tileInput oddGroup 74 10 oddTile297Idx) := by
  cega [fast]

/-- The column group indices of tile 298, in slots of `7` bits. -/
def oddTile298Idx : ℕ :=
  0x16ed59b15eb55a94e951a13e74d992d7ae5ab15aa52a13a64a911a24280f9e

/-- The certified block outputs of tile 298, precomputed (`precomputed%`). -/
def oddTile298 : ℕ := precomputed% 27856 0x38607fea772e5bac
  computed_nat% (tileCert 11 7 6528 oddNodeRowE (oddGroup 75)
    (tileInput oddGroup 75 35 oddTile298Idx))

/-- The stored odd tile `298` equals `tileCert` for row group `75`. Its column list
`oddTile298Idx` has length `35` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem oddTile298_eq : oddTile298 = tileCert 11 7 6528 oddNodeRowE (oddGroup 75)
    (tileInput oddGroup 75 35 oddTile298Idx) := by
  cega [fast]

/-- The column group indices of tile 299, in slots of `7` bits. -/
def oddTile299Idx : ℕ :=
  0x17aedc

/-- The certified block outputs of tile 299, precomputed (`precomputed%`). -/
def oddTile299 : ℕ := precomputed% 336 0x0ed5950e5ff7afce
  computed_nat% (tileCert 11 4 896 oddNodeRowE (oddGroup 75)
    (tileInput oddGroup 75 3 oddTile299Idx))

/-- The stored odd tile `299` equals `tileCert` for row group `75`. Its column list
`oddTile299Idx` has length `3` in `7`-bit slots; the stride is `11`, the halving
depth `4` and the block width `896` bits. -/
theorem oddTile299_eq : oddTile299 = tileCert 11 4 896 oddNodeRowE (oddGroup 75)
    (tileInput oddGroup 75 3 oddTile299Idx) := by
  cega [fast]

/-- The column group indices of tile 300, in slots of `7` bits. -/
def oddTile300Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f9d3662f5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 300, precomputed (`precomputed%`). -/
def oddTile300 : ℕ := precomputed% 23344 0xe2a06120e866485b
  computed_nat% (tileCert 10 7 5312 oddNodeRowE (oddGroup 76)
    (tileInput oddGroup 76 36 oddTile300Idx))

/-- The stored odd tile `300` equals `tileCert` for row group `76`. Its column list
`oddTile300Idx` has length `36` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem oddTile300_eq : oddTile300 = tileCert 10 7 5312 oddNodeRowE (oddGroup 76)
    (tileInput oddGroup 76 36 oddTile300Idx) := by
  cega [fast]

/-- The column group indices of tile 301, in slots of `7` bits. -/
def oddTile301Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6af5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 301, precomputed (`precomputed%`). -/
def oddTile301 : ℕ := precomputed% 22680 0x368eb3e6e020677b
  computed_nat% (tileCert 10 7 5312 oddNodeRowE (oddGroup 77)
    (tileInput oddGroup 77 35 oddTile301Idx))

/-- The stored odd tile `301` equals `tileCert` for row group `77`. Its column list
`oddTile301Idx` has length `35` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem oddTile301_eq : oddTile301 = tileCert 10 7 5312 oddNodeRowE (oddGroup 77)
    (tileInput oddGroup 77 35 oddTile301Idx) := by
  cega [fast]

/-- The column group indices of tile 302, in slots of `7` bits. -/
def oddTile302Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f9cbd72d58ad529509d325488d121

/-- The certified block outputs of tile 302, precomputed (`precomputed%`). -/
def oddTile302 : ℕ := precomputed% 16464 0x085a9b1dcd29f2ba
  computed_nat% (tileCert 9 6 4224 oddNodeRowE (oddGroup 78)
    (tileInput oddGroup 78 32 oddTile302Idx))

/-- The stored odd tile `302` equals `tileCert` for row group `78`. Its column list
`oddTile302Idx` has length `32` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem oddTile302_eq : oddTile302 = tileCert 9 6 4224 oddNodeRowE (oddGroup 78)
    (tileInput oddGroup 78 32 oddTile302Idx) := by
  cega [fast]

/-- The column group indices of tile 303, in slots of `7` bits. -/
def oddTile303Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09ebd72d58ad529509d325488d121

/-- The certified block outputs of tile 303, precomputed (`precomputed%`). -/
def oddTile303 : ℕ := precomputed% 15936 0x11be2e8044c0da98
  computed_nat% (tileCert 9 6 4224 oddNodeRowE (oddGroup 79)
    (tileInput oddGroup 79 31 oddTile303Idx))

/-- The stored odd tile `303` equals `tileCert` for row group `79`. Its column list
`oddTile303Idx` has length `31` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem oddTile303_eq : oddTile303 = tileCert 9 6 4224 oddNodeRowE (oddGroup 79)
    (tileInput oddGroup 79 31 oddTile303Idx) := by
  cega [fast]

/-- The column group indices of tile 304, in slots of `7` bits. -/
def oddTile304Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54682f5cb562b54a54274c95223

/-- The certified block outputs of tile 304, precomputed (`precomputed%`). -/
def oddTile304 : ℕ := precomputed% 11104 0xe9d5000994c7edc7
  computed_nat% (tileCert 8 6 3264 oddNodeRowE (oddGroup 80)
    (tileInput oddGroup 80 28 oddTile304Idx))

/-- The stored odd tile `304` equals `tileCert` for row group `80`. Its column list
`oddTile304Idx` has length `28` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile304_eq : oddTile304 = tileCert 8 6 3264 oddNodeRowE (oddGroup 80)
    (tileInput oddGroup 80 28 oddTile304Idx) := by
  cega [fast]

/-- The column group indices of tile 305, in slots of `7` bits. -/
def oddTile305Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8af5cb562b54a54274c95223

/-- The certified block outputs of tile 305, precomputed (`precomputed%`). -/
def oddTile305 : ℕ := precomputed% 10696 0x61388287d0d21ce4
  computed_nat% (tileCert 8 6 3264 oddNodeRowE (oddGroup 81)
    (tileInput oddGroup 81 27 oddTile305Idx))

/-- The stored odd tile `305` equals `tileCert` for row group `81`. Its column list
`oddTile305Idx` has length `27` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile305_eq : oddTile305 = tileCert 8 6 3264 oddNodeRowE (oddGroup 81)
    (tileInput oddGroup 81 27 oddTile305Idx) := by
  cega [fast]

/-- The column group indices of tile 306, in slots of `7` bits. -/
def oddTile306Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a4bd72d58ad529509d325

/-- The certified block outputs of tile 306, precomputed (`precomputed%`). -/
def oddTile306 : ℕ := precomputed% 7072 0x9b81c08638e10a9b
  computed_nat% (tileCert 7 6 2432 oddNodeRowE (oddGroup 82)
    (tileInput oddGroup 82 24 oddTile306Idx))

/-- The stored odd tile `306` equals `tileCert` for row group `82`. Its column list
`oddTile306Idx` has length `24` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem oddTile306_eq : oddTile306 = tileCert 7 6 2432 oddNodeRowE (oddGroup 82)
    (tileInput oddGroup 82 24 oddTile306Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
