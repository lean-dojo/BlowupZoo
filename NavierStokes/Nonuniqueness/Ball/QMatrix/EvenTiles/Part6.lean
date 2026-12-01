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
# Tiles 68 to 79 of the even compensation pairing

The blocks of row groups 7 to 8 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 68, in slots of `7` bits. -/
def evenTile68Idx : ℕ :=
  0xb1424407

/-- The certified block outputs of tile 68, precomputed (`precomputed%`). -/
def evenTile68 : ℕ := precomputed% 26256 0x9077f5bea84db985
  computed_nat% (tileCert 27 10 43392 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 5 evenTile68Idx))

/-- The stored even tile `68` equals `tileCert` for row group `7`. Its column list
`evenTile68Idx` has length `5` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `43392` bits. -/
theorem evenTile68_eq : evenTile68 = tileCert 27 10 43392 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 5 evenTile68Idx) := by
  cega [fast]

/-- The column group indices of tile 69, in slots of `7` bits. -/
def evenTile69Idx : ℕ :=
  0x8901e3868c

/-- The certified block outputs of tile 69, precomputed (`precomputed%`). -/
def evenTile69 : ℕ := precomputed% 25200 0xfbc0d46b8bc6a2b3
  computed_nat% (tileCert 27 10 34752 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 6 evenTile69Idx))

/-- The stored even tile `69` equals `tileCert` for row group `7`. Its column list
`evenTile69Idx` has length `6` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `34752` bits. -/
theorem evenTile69_eq : evenTile69 = tileCert 27 10 34752 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 6 evenTile69Idx) := by
  cega [fast]

/-- The column group indices of tile 70, in slots of `7` bits. -/
def evenTile70Idx : ℕ :=
  0x60b962a50992

/-- The certified block outputs of tile 70, precomputed (`precomputed%`). -/
def evenTile70 : ℕ := precomputed% 23280 0xd9d7cbd70dd697c7
  computed_nat% (tileCert 27 9 27840 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 7 evenTile70Idx))

/-- The stored even tile `70` equals `tileCert` for row group `7`. Its column list
`evenTile70Idx` has length `7` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `27840` bits. -/
theorem evenTile70_eq : evenTile70 = tileCert 27 9 27840 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 7 evenTile70Idx) := by
  cega [fast]

/-- The column group indices of tile 71, in slots of `7` bits. -/
def evenTile71Idx : ℕ :=
  0x21407cf1d386cd19

/-- The certified block outputs of tile 71, precomputed (`precomputed%`). -/
def evenTile71 : ℕ := precomputed% 20520 0xeabd12e9f2678bcf
  computed_nat% (tileCert 27 9 19200 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 9 evenTile71Idx))

/-- The stored even tile `71` equals `tileCert` for row group `7`. Its column list
`evenTile71Idx` has length `9` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `19200` bits. -/
theorem evenTile71_eq : evenTile71 = tileCert 27 9 19200 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 9 evenTile71Idx) := by
  cega [fast]

/-- The column group indices of tile 72, in slots of `7` bits. -/
def evenTile72Idx : ℕ :=
  0x5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 72, precomputed (`precomputed%`). -/
def evenTile72 : ℕ := precomputed% 12384 0xbfcb7477346f7d7c
  computed_nat% (tileCert 27 8 8832 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 12 evenTile72Idx))

/-- The stored even tile `72` equals `tileCert` for row group `7`. Its column list
`evenTile72Idx` has length `12` in `7`-bit slots; the stride is `27`, the halving
depth `8` and the block width `8832` bits. -/
theorem evenTile72_eq : evenTile72 = tileCert 27 8 8832 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 12 evenTile72Idx) := by
  cega [fast]

/-- The column group indices of tile 73, in slots of `7` bits. -/
def evenTile73Idx : ℕ :=
  0x80fdf3d78edd3970dd7ae

/-- The certified block outputs of tile 73, precomputed (`precomputed%`). -/
def evenTile73 : ℕ := precomputed% 63360 0x60c12577739578cf
  computed_nat% (tileCert 27 10 43392 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 12 evenTile73Idx))

/-- The stored even tile `73` equals `tileCert` for row group `7`. Its column list
`evenTile73Idx` has length `12` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `43392` bits. -/
theorem evenTile73_eq : evenTile73 = tileCert 27 10 43392 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 12 evenTile73Idx) := by
  cega [fast]

/-- The column group indices of tile 74, in slots of `7` bits. -/
def evenTile74Idx : ℕ :=
  0xa13e74d992e549911e345890e141

/-- The certified block outputs of tile 74, precomputed (`precomputed%`). -/
def evenTile74 : ℕ := precomputed% 53520 0xbd5dc9d2db985da1
  computed_nat% (tileCert 27 9 27840 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 16 evenTile74Idx))

/-- The stored even tile `74` equals `tileCert` for row group `7`. Its column list
`evenTile74Idx` has length `16` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `27840` bits. -/
theorem evenTile74_eq : evenTile74 = tileCert 27 9 27840 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 16 evenTile74Idx) := by
  cega [fast]

/-- The column group indices of tile 75, in slots of `7` bits. -/
def evenTile75Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 75, precomputed (`precomputed%`). -/
def evenTile75 : ℕ := precomputed% 18720 0xc8f0ca6f2d3c5346
  computed_nat% (tileCert 27 8 10560 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 15 evenTile75Idx))

/-- The stored even tile `75` equals `tileCert` for row group `7`. Its column list
`evenTile75Idx` has length `15` in `7`-bit slots; the stride is `27`, the halving
depth `8` and the block width `10560` bits. -/
theorem evenTile75_eq : evenTile75 = tileCert 27 8 10560 evenNodeRowE (evenGroup 7)
    (tileInput evenGroup 7 15 evenTile75Idx) := by
  cega [fast]

/-- The column group indices of tile 76, in slots of `7` bits. -/
def evenTile76Idx : ℕ :=
  0x68c1628488

/-- The certified block outputs of tile 76, precomputed (`precomputed%`). -/
def evenTile76 : ℕ := precomputed% 29264 0x88f6b84d978d9c9a
  computed_nat% (tileCert 26 10 40128 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 6 evenTile76Idx))

/-- The stored even tile `76` equals `tileCert` for row group `8`. Its column list
`evenTile76Idx` has length `6` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `40128` bits. -/
theorem evenTile76_eq : evenTile76 = tileCert 26 10 40128 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 6 evenTile76Idx) := by
  cega [fast]

/-- The column group indices of tile 77, in slots of `7` bits. -/
def evenTile77Idx : ℕ :=
  0x50992224078e

/-- The certified block outputs of tile 77, precomputed (`precomputed%`). -/
def evenTile77 : ℕ := precomputed% 26792 0xe8152bbe38984d3a
  computed_nat% (tileCert 26 9 31808 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 7 evenTile77Idx))

/-- The stored even tile `77` equals `tileCert` for row group `8`. Its column list
`evenTile77Idx` has length `7` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `31808` bits. -/
theorem evenTile77_eq : evenTile77 = tileCert 26 9 31808 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 7 evenTile77Idx) := by
  cega [fast]

/-- The column group indices of tile 78, in slots of `7` bits. -/
def evenTile78Idx : ℕ :=
  0x386cd19305cb15

/-- The certified block outputs of tile 78, precomputed (`precomputed%`). -/
def evenTile78 : ℕ := precomputed% 22448 0x9ba50313a421cc54
  computed_nat% (tileCert 26 9 23488 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 8 evenTile78Idx))

/-- The stored even tile `78` equals `tileCert` for row group `8`. Its column list
`evenTile78Idx` has length `8` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `23488` bits. -/
theorem evenTile78_eq : evenTile78 = tileCert 26 9 23488 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 8 evenTile78Idx) := by
  cega [fast]

/-- The column group indices of tile 79, in slots of `7` bits. -/
def evenTile79Idx : ℕ :=
  0x1325488d121407cf1d

/-- The certified block outputs of tile 79, precomputed (`precomputed%`). -/
def evenTile79 : ℕ := precomputed% 15840 0xa47be0c9eed1230f
  computed_nat% (tileCert 26 8 13504 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 10 evenTile79Idx))

/-- The stored even tile `79` equals `tileCert` for row group `8`. Its column list
`evenTile79Idx` has length `10` in `7`-bit slots; the stride is `26`, the halving
depth `8` and the block width `13504` bits. -/
theorem evenTile79_eq : evenTile79 = tileCert 26 8 13504 evenNodeRowE (evenGroup 8)
    (tileInput evenGroup 8 10 evenTile79Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
