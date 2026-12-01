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
# Tiles 197 to 210 of the even compensation pairing

The blocks of row groups 38 to 48 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 197, in slots of `7` bits. -/
def evenTile197Idx : ℕ :=
  0x17aedcb76acd8af597ae5ab15aa52a13a6

/-- The certified block outputs of tile 197, precomputed (`precomputed%`). -/
def evenTile197 : ℕ := precomputed% 2656 0x12b6194f0b384623
  computed_nat% (tileCert 5 4 1152 evenNodeRowE (evenGroup 38)
    (tileInput evenGroup 38 19 evenTile197Idx))

/-- The stored even tile `197` equals `tileCert` for row group `38`. Its column list
`evenTile197Idx` has length `19` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem evenTile197_eq : evenTile197 = tileCert 5 4 1152 evenNodeRowE (evenGroup 38)
    (tileInput evenGroup 38 19 evenTile197Idx) := by
  cega [fast]

/-- The column group indices of tile 198, in slots of `7` bits. -/
def evenTile198Idx : ℕ :=
  0x5f

/-- The certified block outputs of tile 198, precomputed (`precomputed%`). -/
def evenTile198 : ℕ := precomputed% 64 0x18ad6506bea7c34d
  computed_nat% (tileCert 5 3 512 evenNodeRowE (evenGroup 38)
    (tileInput evenGroup 38 1 evenTile198Idx))

/-- The stored even tile `198` equals `tileCert` for row group `38`. Its column list
`evenTile198Idx` has length `1` in `7`-bit slots; the stride is `5`, the halving
depth `3` and the block width `512` bits. -/
theorem evenTile198_eq : evenTile198 = tileCert 5 3 512 evenNodeRowE (evenGroup 38)
    (tileInput evenGroup 38 1 evenTile198Idx) := by
  cega [fast]

/-- The column group indices of tile 199, in slots of `7` bits. -/
def evenTile199Idx : ℕ :=
  0x17ef5db96ed59b15eb2f5cb562b54a5427

/-- The certified block outputs of tile 199, precomputed (`precomputed%`). -/
def evenTile199 : ℕ := precomputed% 2656 0xc694e86a44c6e79a
  computed_nat% (tileCert 5 4 1152 evenNodeRowE (evenGroup 39)
    (tileInput evenGroup 39 19 evenTile199Idx))

/-- The stored even tile `199` equals `tileCert` for row group `39`. Its column list
`evenTile199Idx` has length `19` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem evenTile199_eq : evenTile199 = tileCert 5 4 1152 evenNodeRowE (evenGroup 39)
    (tileInput evenGroup 39 19 evenTile199Idx) := by
  cega [fast]

/-- The column group indices of tile 200, in slots of `7` bits. -/
def evenTile200Idx : ℕ :=
  0x2fdebb72ddab362bd65eb96ac56a94a8

/-- The certified block outputs of tile 200, precomputed (`precomputed%`). -/
def evenTile200 : ℕ := precomputed% 2512 0xfbbcb13c432ddb7f
  computed_nat% (tileCert 5 4 1152 evenNodeRowE (evenGroup 40)
    (tileInput evenGroup 40 18 evenTile200Idx))

/-- The stored even tile `200` equals `tileCert` for row group `40`. Its column list
`evenTile200Idx` has length `18` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem evenTile200_eq : evenTile200 = tileCert 5 4 1152 evenNodeRowE (evenGroup 40)
    (tileInput evenGroup 40 18 evenTile200Idx) := by
  cega [fast]

/-- The column group indices of tile 201, in slots of `7` bits. -/
def evenTile201Idx : ℕ :=
  0x2fdebb72ddab2bd72d58ad529

/-- The certified block outputs of tile 201, precomputed (`precomputed%`). -/
def evenTile201 : ℕ := precomputed% 1200 0x7fe08f0f70a55a6e
  computed_nat% (tileCert 4 3 704 evenNodeRowE (evenGroup 41)
    (tileInput evenGroup 41 14 evenTile201Idx))

/-- The stored even tile `201` equals `tileCert` for row group `41`. Its column list
`evenTile201Idx` has length `14` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem evenTile201_eq : evenTile201 = tileCert 4 3 704 evenNodeRowE (evenGroup 41)
    (tileInput evenGroup 41 14 evenTile201Idx) := by
  cega [fast]

/-- The column group indices of tile 202, in slots of `7` bits. -/
def evenTile202Idx : ℕ :=
  0x5fbd76e5bb5657ae5ab15aa

/-- The certified block outputs of tile 202, precomputed (`precomputed%`). -/
def evenTile202 : ℕ := precomputed% 1112 0xa6c02fed9beb0cdb
  computed_nat% (tileCert 4 3 704 evenNodeRowE (evenGroup 42)
    (tileInput evenGroup 42 13 evenTile202Idx))

/-- The stored even tile `202` equals `tileCert` for row group `42`. Its column list
`evenTile202Idx` has length `13` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem evenTile202_eq : evenTile202 = tileCert 4 3 704 evenNodeRowE (evenGroup 42)
    (tileInput evenGroup 42 13 evenTile202Idx) := by
  cega [fast]

/-- The column group indices of tile 203, in slots of `7` bits. -/
def evenTile203Idx : ℕ :=
  0x5fbd76e2f5cb562b

/-- The certified block outputs of tile 203, precomputed (`precomputed%`). -/
def evenTile203 : ℕ := precomputed% 432 0x72ec72bb70dd380d
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 43)
    (tileInput evenGroup 43 9 evenTile203Idx))

/-- The stored even tile `203` equals `tileCert` for row group `43`. Its column list
`evenTile203Idx` has length `9` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile203_eq : evenTile203 = tileCert 3 2 384 evenNodeRowE (evenGroup 43)
    (tileInput evenGroup 43 9 evenTile203Idx) := by
  cega [fast]

/-- The column group indices of tile 204, in slots of `7` bits. -/
def evenTile204Idx : ℕ :=
  0xbf7aedc5eb96ac

/-- The certified block outputs of tile 204, precomputed (`precomputed%`). -/
def evenTile204 : ℕ := precomputed% 384 0xf5475fface23dee5
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 44)
    (tileInput evenGroup 44 8 evenTile204Idx))

/-- The stored even tile `204` equals `tileCert` for row group `44`. Its column list
`evenTile204Idx` has length `8` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile204_eq : evenTile204 = tileCert 3 2 384 evenNodeRowE (evenGroup 44)
    (tileInput evenGroup 44 8 evenTile204Idx) := by
  cega [fast]

/-- The column group indices of tile 205, in slots of `7` bits. -/
def evenTile205Idx : ℕ :=
  0x17ef5db8bd72d

/-- The certified block outputs of tile 205, precomputed (`precomputed%`). -/
def evenTile205 : ℕ := precomputed% 336 0x05a758c5190d6c03
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 45)
    (tileInput evenGroup 45 7 evenTile205Idx))

/-- The stored even tile `205` equals `tileCert` for row group `45`. Its column list
`evenTile205Idx` has length `7` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile205_eq : evenTile205 = tileCert 3 2 384 evenNodeRowE (evenGroup 45)
    (tileInput evenGroup 45 7 evenTile205Idx) := by
  cega [fast]

/-- The column group indices of tile 206, in slots of `7` bits. -/
def evenTile206Idx : ℕ :=
  0x2fdebb717ae

/-- The certified block outputs of tile 206, precomputed (`precomputed%`). -/
def evenTile206 : ℕ := precomputed% 288 0xc53ce0f9e17821b7
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 46)
    (tileInput evenGroup 46 6 evenTile206Idx))

/-- The stored even tile `206` equals `tileCert` for row group `46`. Its column list
`evenTile206Idx` has length `6` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile206_eq : evenTile206 = tileCert 3 2 384 evenNodeRowE (evenGroup 46)
    (tileInput evenGroup 46 6 evenTile206Idx) := by
  cega [fast]

/-- The column group indices of tile 207, in slots of `7` bits. -/
def evenTile207Idx : ℕ :=
  0x5fbd76e2f

/-- The certified block outputs of tile 207, precomputed (`precomputed%`). -/
def evenTile207 : ℕ := precomputed% 240 0xe952fbf656caf3bb
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 47)
    (tileInput evenGroup 47 5 evenTile207Idx))

/-- The stored even tile `207` equals `tileCert` for row group `47`. Its column list
`evenTile207Idx` has length `5` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile207_eq : evenTile207 = tileCert 3 2 384 evenNodeRowE (evenGroup 47)
    (tileInput evenGroup 47 5 evenTile207Idx) := by
  cega [fast]

/-- The column group indices of tile 208, in slots of `7` bits. -/
def evenTile208Idx : ℕ :=
  0x9101c305080c101

/-- The certified block outputs of tile 208, precomputed (`precomputed%`). -/
def evenTile208 : ℕ := precomputed% 69648 0x87f5bcb20f9466cd
  computed_nat% (tileCert 33 10 63552 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 9 evenTile208Idx))

/-- The stored even tile `208` equals `tileCert` for row group `48`. Its column list
`evenTile208Idx` has length `9` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `63552` bits. -/
theorem evenTile208_eq : evenTile208 = tileCert 33 10 63552 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 9 evenTile208Idx) := by
  cega [fast]

/-- The column group indices of tile 209, in slots of `7` bits. -/
def evenTile209Idx : ℕ :=
  0x50992224078e1a3058a

/-- The certified block outputs of tile 209, precomputed (`precomputed%`). -/
def evenTile209 : ℕ := precomputed% 62040 0xb8e8db9980be44c6
  computed_nat% (tileCert 33 10 46656 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 11 evenTile209Idx))

/-- The stored even tile `209` equals `tileCert` for row group `48`. Its column list
`evenTile209Idx` has length `11` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `46656` bits. -/
theorem evenTile209_eq : evenTile209 = tileCert 33 10 46656 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 11 evenTile209Idx) := by
  cega [fast]

/-- The column group indices of tile 210, in slots of `7` bits. -/
def evenTile210Idx : ℕ :=
  0x25488d121407cf1d386cd19305cb15

/-- The certified block outputs of tile 210, precomputed (`precomputed%`). -/
def evenTile210 : ℕ := precomputed% 60600 0x0976494a4edea810
  computed_nat% (tileCert 33 9 29760 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 17 evenTile210Idx))

/-- The stored even tile `210` equals `tileCert` for row group `48`. Its column list
`evenTile210Idx` has length `17` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `29760` bits. -/
theorem evenTile210_eq : evenTile210 = tileCert 33 9 29760 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 17 evenTile210Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
