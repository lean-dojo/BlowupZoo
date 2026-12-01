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
# Tiles 292 to 306 of the even compensation pairing

The blocks of row groups 73 to 83 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 292, in slots of `7` bits. -/
def evenTile292Idx : ℕ :=
  0x9d3664b95257ae5ab15aa52a13a64a911a24280f9e3a70d9a

/-- The certified block outputs of tile 292, precomputed (`precomputed%`). -/
def evenTile292 : ℕ := precomputed% 32392 0x1e7c44abb0783e9e
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 73)
    (tileInput evenGroup 73 28 evenTile292Idx))

/-- The stored even tile `292` equals `tileCert` for row group `73`. Its column list
`evenTile292Idx` has length `28` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile292_eq : evenTile292 = tileCert 13 8 9344 evenNodeRowE (evenGroup 73)
    (tileInput evenGroup 73 28 evenTile292Idx) := by
  cega [fast]

/-- The column group indices of tile 293, in slots of `7` bits. -/
def evenTile293Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f

/-- The certified block outputs of tile 293, precomputed (`precomputed%`). -/
def evenTile293 : ℕ := precomputed% 12160 0xb22c53800de12778
  computed_nat% (tileCert 13 7 6016 evenNodeRowE (evenGroup 73)
    (tileInput evenGroup 73 17 evenTile293Idx))

/-- The stored even tile `293` equals `tileCert` for row group `73`. Its column list
`evenTile293Idx` has length `17` in `7`-bit slots; the stride is `13`, the halving
depth `7` and the block width `6016` bits. -/
theorem evenTile293_eq : evenTile293 = tileCert 13 7 6016 evenNodeRowE (evenGroup 73)
    (tileInput evenGroup 73 17 evenTile293Idx) := by
  cega [fast]

/-- The column group indices of tile 294, in slots of `7` bits. -/
def evenTile294Idx : ℕ :=
  0x2951a13e74d992e52f5cb562b54a54274c95223448501f3c74e1b

/-- The certified block outputs of tile 294, precomputed (`precomputed%`). -/
def evenTile294 : ℕ := precomputed% 29040 0x679357a250950441
  computed_nat% (tileCert 12 7 7872 evenNodeRowE (evenGroup 74)
    (tileInput evenGroup 74 30 evenTile294Idx))

/-- The stored even tile `294` equals `tileCert` for row group `74`. Its column list
`evenTile294Idx` has length `30` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile294_eq : evenTile294 = tileCert 12 7 7872 evenNodeRowE (evenGroup 74)
    (tileInput evenGroup 74 30 evenTile294Idx) := by
  cega [fast]

/-- The column group indices of tile 295, in slots of `7` bits. -/
def evenTile295Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53

/-- The certified block outputs of tile 295, precomputed (`precomputed%`). -/
def evenTile295 : ℕ := precomputed% 6168 0xa92bfa86ba3257e6
  computed_nat% (tileCert 12 6 4032 evenNodeRowE (evenGroup 74)
    (tileInput evenGroup 74 13 evenTile295Idx))

/-- The stored even tile `295` equals `tileCert` for row group `74`. Its column list
`evenTile295Idx` has length `13` in `7`-bit slots; the stride is `12`, the halving
depth `6` and the block width `4032` bits. -/
theorem evenTile295_eq : evenTile295 = tileCert 12 6 4032 evenNodeRowE (evenGroup 74)
    (tileInput evenGroup 74 13 evenTile295Idx) := by
  cega [fast]

/-- The column group indices of tile 296, in slots of `7` bits. -/
def evenTile296Idx : ℕ :=
  0x2cd8af5aad4a74a8d09f3a6cc96bd72d58ad529509d325488d121407cf1d

/-- The certified block outputs of tile 296, precomputed (`precomputed%`). -/
def evenTile296 : ℕ := precomputed% 27128 0x2e67feae6f81a41f
  computed_nat% (tileCert 11 7 6528 evenNodeRowE (evenGroup 75)
    (tileInput evenGroup 75 34 evenTile296Idx))

/-- The stored even tile `296` equals `tileCert` for row group `75`. Its column list
`evenTile296Idx` has length `34` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem evenTile296_eq : evenTile296 = tileCert 11 7 6528 evenNodeRowE (evenGroup 75)
    (tileInput evenGroup 75 34 evenTile296Idx) := by
  cega [fast]

/-- The column group indices of tile 297, in slots of `7` bits. -/
def evenTile297Idx : ℕ :=
  0x2fdebb72dda

/-- The certified block outputs of tile 297, precomputed (`precomputed%`). -/
def evenTile297 : ℕ := precomputed% 1112 0xf9105ff2536206c6
  computed_nat% (tileCert 11 5 1600 evenNodeRowE (evenGroup 75)
    (tileInput evenGroup 75 6 evenTile297Idx))

/-- The stored even tile `297` equals `tileCert` for row group `75`. Its column list
`evenTile297Idx` has length `6` in `7`-bit slots; the stride is `11`, the halving
depth `5` and the block width `1600` bits. -/
theorem evenTile297_eq : evenTile297 = tileCert 11 5 1600 evenNodeRowE (evenGroup 75)
    (tileInput evenGroup 75 6 evenTile297Idx) := by
  cega [fast]

/-- The column group indices of tile 298, in slots of `7` bits. -/
def evenTile298Idx : ℕ :=
  0x2d59b15eb55a94e951a13e74d98bd72d58ad529509d325488d121407cf1d

/-- The certified block outputs of tile 298, precomputed (`precomputed%`). -/
def evenTile298 : ℕ := precomputed% 27128 0xb353ca7d45700a14
  computed_nat% (tileCert 11 7 6528 evenNodeRowE (evenGroup 76)
    (tileInput evenGroup 76 34 evenTile298Idx))

/-- The stored even tile `298` equals `tileCert` for row group `76`. Its column list
`evenTile298Idx` has length `34` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem evenTile298_eq : evenTile298 = tileCert 11 7 6528 evenNodeRowE (evenGroup 76)
    (tileInput evenGroup 76 34 evenTile298Idx) := by
  cega [fast]

/-- The column group indices of tile 299, in slots of `7` bits. -/
def evenTile299Idx : ℕ :=
  0x5fbd76e5b

/-- The certified block outputs of tile 299, precomputed (`precomputed%`). -/
def evenTile299 : ℕ := precomputed% 912 0xb93c6b1c98a0488c
  computed_nat% (tileCert 11 5 1600 evenNodeRowE (evenGroup 76)
    (tileInput evenGroup 76 5 evenTile299Idx))

/-- The stored even tile `299` equals `tileCert` for row group `76`. Its column list
`evenTile299Idx` has length `5` in `7`-bit slots; the stride is `11`, the halving
depth `5` and the block width `1600` bits. -/
theorem evenTile299_eq : evenTile299 = tileCert 11 5 1600 evenNodeRowE (evenGroup 76)
    (tileInput evenGroup 76 5 evenTile299Idx) := by
  cega [fast]

/-- The column group indices of tile 300, in slots of `7` bits. -/
def evenTile300Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d09f3a6af5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 300, precomputed (`precomputed%`). -/
def evenTile300 : ℕ := precomputed% 23344 0x581b65268fa7e30b
  computed_nat% (tileCert 10 7 5312 evenNodeRowE (evenGroup 77)
    (tileInput evenGroup 77 36 evenTile300Idx))

/-- The stored even tile `300` equals `tileCert` for row group `77`. Its column list
`evenTile300Idx` has length `36` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem evenTile300_eq : evenTile300 = tileCert 10 7 5312 evenNodeRowE (evenGroup 77)
    (tileInput evenGroup 77 36 evenTile300Idx) := by
  cega [fast]

/-- The column group indices of tile 301, in slots of `7` bits. -/
def evenTile301Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e72f5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 301, precomputed (`precomputed%`). -/
def evenTile301 : ℕ := precomputed% 22680 0x44983d0f649be7c3
  computed_nat% (tileCert 10 7 5312 evenNodeRowE (evenGroup 78)
    (tileInput evenGroup 78 35 evenTile301Idx))

/-- The stored even tile `301` equals `tileCert` for row group `78`. Its column list
`evenTile301Idx` has length `35` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem evenTile301_eq : evenTile301 = tileCert 10 7 5312 evenNodeRowE (evenGroup 78)
    (tileInput evenGroup 78 35 evenTile301Idx) := by
  cega [fast]

/-- The column group indices of tile 302, in slots of `7` bits. -/
def evenTile302Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f5eb96ac56a94a84e992a446890a0

/-- The certified block outputs of tile 302, precomputed (`precomputed%`). -/
def evenTile302 : ℕ := precomputed% 16992 0x08c30ac7df5ab905
  computed_nat% (tileCert 9 6 4224 evenNodeRowE (evenGroup 79)
    (tileInput evenGroup 79 33 evenTile302Idx))

/-- The stored even tile `302` equals `tileCert` for row group `79`. Its column list
`evenTile302Idx` has length `33` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem evenTile302_eq : evenTile302 = tileCert 9 6 4224 evenNodeRowE (evenGroup 79)
    (tileInput evenGroup 79 33 evenTile302Idx) := by
  cega [fast]

/-- The column group indices of tile 303, in slots of `7` bits. -/
def evenTile303Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3417ae5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 303, precomputed (`precomputed%`). -/
def evenTile303 : ℕ := precomputed% 11920 0xd94e1437e482b9c6
  computed_nat% (tileCert 8 6 3264 evenNodeRowE (evenGroup 80)
    (tileInput evenGroup 80 30 evenTile303Idx))

/-- The stored even tile `303` equals `tileCert` for row group `80`. Its column list
`evenTile303Idx` has length `30` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem evenTile303_eq : evenTile303 = tileCert 8 6 3264 evenNodeRowE (evenGroup 80)
    (tileInput evenGroup 80 30 evenTile303Idx) := by
  cega [fast]

/-- The column group indices of tile 304, in slots of `7` bits. -/
def evenTile304Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a5457ae5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 304, precomputed (`precomputed%`). -/
def evenTile304 : ℕ := precomputed% 11512 0x003c3f53f4babda5
  computed_nat% (tileCert 8 6 3264 evenNodeRowE (evenGroup 81)
    (tileInput evenGroup 81 29 evenTile304Idx))

/-- The stored even tile `304` equals `tileCert` for row group `81`. Its column list
`evenTile304Idx` has length `29` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem evenTile304_eq : evenTile304 = tileCert 8 6 3264 evenNodeRowE (evenGroup 81)
    (tileInput evenGroup 81 29 evenTile304Idx) := by
  cega [fast]

/-- The column group indices of tile 305, in slots of `7` bits. -/
def evenTile305Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d25eb96ac56a94a84e992a4

/-- The certified block outputs of tile 305, precomputed (`precomputed%`). -/
def evenTile305 : ℕ := precomputed% 7680 0xac2b7f55f6bf6db9
  computed_nat% (tileCert 7 6 2432 evenNodeRowE (evenGroup 82)
    (tileInput evenGroup 82 26 evenTile305Idx))

/-- The stored even tile `305` equals `tileCert` for row group `82`. Its column list
`evenTile305Idx` has length `26` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem evenTile305_eq : evenTile305 = tileCert 7 6 2432 evenNodeRowE (evenGroup 82)
    (tileInput evenGroup 82 26 evenTile305Idx) := by
  cega [fast]

/-- The column group indices of tile 306, in slots of `7` bits. -/
def evenTile306Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a535eb96ac56a94a84e992a4

/-- The certified block outputs of tile 306, precomputed (`precomputed%`). -/
def evenTile306 : ℕ := precomputed% 7376 0xef3f98a0a75c3c40
  computed_nat% (tileCert 7 6 2432 evenNodeRowE (evenGroup 83)
    (tileInput evenGroup 83 25 evenTile306Idx))

/-- The stored even tile `306` equals `tileCert` for row group `83`. Its column list
`evenTile306Idx` has length `25` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem evenTile306_eq : evenTile306 = tileCert 7 6 2432 evenNodeRowE (evenGroup 83)
    (tileInput evenGroup 83 25 evenTile306Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
