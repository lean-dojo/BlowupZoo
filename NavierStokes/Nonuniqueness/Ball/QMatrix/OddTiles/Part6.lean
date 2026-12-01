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
# Tiles 67 to 78 of the odd compensation pairing

The blocks of row groups 6 to 8 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 67, in slots of `7` bits. -/
def oddTile67Idx : ℕ :=
  0x24478d16243850603f7cf5e3b

/-- The certified block outputs of tile 67, precomputed (`precomputed%`). -/
def oddTile67 : ℕ := precomputed% 63952 0x9c920a453b6117b2
  computed_nat% (tileCert 28 10 37824 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 14 oddTile67Idx))

/-- The stored odd tile `67` equals `tileCert` for row group `6`. Its column list
`oddTile67Idx` has length `14` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `37824` bits. -/
theorem oddTile67_eq : oddTile67 = tileCert 28 10 37824 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 14 oddTile67Idx) := by
  cega [fast]

/-- The column group indices of tile 68, in slots of `7` bits. -/
def oddTile68Idx : ℕ :=
  0x5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 68, precomputed (`precomputed%`). -/
def oddTile68 : ℕ := precomputed% 45528 0x15efeb040b58cddb
  computed_nat% (tileCert 28 9 18112 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 21 oddTile68Idx))

/-- The stored odd tile `68` equals `tileCert` for row group `6`. Its column list
`oddTile68Idx` has length `21` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `18112` bits. -/
theorem oddTile68_eq : oddTile68 = tileCert 28 9 18112 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 21 oddTile68Idx) := by
  cega [fast]

/-- The column group indices of tile 69, in slots of `7` bits. -/
def oddTile69Idx : ℕ :=
  0x5e

/-- The certified block outputs of tile 69, precomputed (`precomputed%`). -/
def oddTile69 : ℕ := precomputed% 248 0x87d701ed34bec8cc
  computed_nat% (tileCert 28 5 1984 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 1 oddTile69Idx))

/-- The stored odd tile `69` equals `tileCert` for row group `6`. Its column list
`oddTile69Idx` has length `1` in `7`-bit slots; the stride is `28`, the halving
depth `5` and the block width `1984` bits. -/
theorem oddTile69_eq : oddTile69 = tileCert 28 5 1984 oddNodeRowE (oddGroup 6)
    (tileInput oddGroup 6 1 oddTile69Idx) := by
  cega [fast]

/-- The column group indices of tile 70, in slots of `7` bits. -/
def oddTile70Idx : ℕ :=
  0xb1424407

/-- The certified block outputs of tile 70, precomputed (`precomputed%`). -/
def oddTile70 : ℕ := precomputed% 26472 0xdab27142d0183ad2
  computed_nat% (tileCert 27 10 43392 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 5 oddTile70Idx))

/-- The stored odd tile `70` equals `tileCert` for row group `7`. Its column list
`oddTile70Idx` has length `5` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `43392` bits. -/
theorem oddTile70_eq : oddTile70 = tileCert 27 10 43392 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 5 oddTile70Idx) := by
  cega [fast]

/-- The column group indices of tile 71, in slots of `7` bits. -/
def oddTile71Idx : ℕ :=
  0x8901e3868c

/-- The certified block outputs of tile 71, precomputed (`precomputed%`). -/
def oddTile71 : ℕ := precomputed% 26496 0xcf278e5d76fd14f5
  computed_nat% (tileCert 27 10 36480 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 6 oddTile71Idx))

/-- The stored odd tile `71` equals `tileCert` for row group `7`. Its column list
`oddTile71Idx` has length `6` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `36480` bits. -/
theorem oddTile71_eq : oddTile71 = tileCert 27 10 36480 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 6 oddTile71Idx) := by
  cega [fast]

/-- The column group indices of tile 72, in slots of `7` bits. -/
def oddTile72Idx : ℕ :=
  0x60b962a50992

/-- The certified block outputs of tile 72, precomputed (`precomputed%`). -/
def oddTile72 : ℕ := precomputed% 23496 0x530d4c859d719daf
  computed_nat% (tileCert 27 9 27840 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 7 oddTile72Idx))

/-- The stored odd tile `72` equals `tileCert` for row group `7`. Its column list
`oddTile72Idx` has length `7` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `27840` bits. -/
theorem oddTile72_eq : oddTile72 = tileCert 27 9 27840 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 7 oddTile72Idx) := by
  cega [fast]

/-- The column group indices of tile 73, in slots of `7` bits. -/
def oddTile73Idx : ℕ :=
  0x21407cf1d386cd19

/-- The certified block outputs of tile 73, precomputed (`precomputed%`). -/
def oddTile73 : ℕ := precomputed% 20520 0x33cdb50fa58177b7
  computed_nat% (tileCert 27 9 19200 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 9 oddTile73Idx))

/-- The stored odd tile `73` equals `tileCert` for row group `7`. Its column list
`oddTile73Idx` has length `9` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `19200` bits. -/
theorem oddTile73_eq : oddTile73 = tileCert 27 9 19200 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 9 oddTile73Idx) := by
  cega [fast]

/-- The column group indices of tile 74, in slots of `7` bits. -/
def oddTile74Idx : ℕ :=
  0xb15aa52a13a64a911a2

/-- The certified block outputs of tile 74, precomputed (`precomputed%`). -/
def oddTile74 : ℕ := precomputed% 13440 0x63970b1a0a870654
  computed_nat% (tileCert 27 8 10560 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 11 oddTile74Idx))

/-- The stored odd tile `74` equals `tileCert` for row group `7`. Its column list
`oddTile74Idx` has length `11` in `7`-bit slots; the stride is `27`, the halving
depth `8` and the block width `10560` bits. -/
theorem oddTile74_eq : oddTile74 = tileCert 27 8 10560 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 11 oddTile74Idx) := by
  cega [fast]

/-- The column group indices of tile 75, in slots of `7` bits. -/
def oddTile75Idx : ℕ :=
  0x7cf5e3b74e5c376cbd72d

/-- The certified block outputs of tile 75, precomputed (`precomputed%`). -/
def oddTile75 : ℕ := precomputed% 63576 0x26ac0a974760e7b9
  computed_nat% (tileCert 27 10 43392 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 12 oddTile75Idx))

/-- The stored odd tile `75` equals `tileCert` for row group `7`. Its column list
`oddTile75Idx` has length `12` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `43392` bits. -/
theorem oddTile75_eq : oddTile75 = tileCert 27 10 43392 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 12 oddTile75Idx) := by
  cega [fast]

/-- The column group indices of tile 76, in slots of `7` bits. -/
def oddTile76Idx : ℕ :=
  0x9d3664b95264478d16243850603f

/-- The certified block outputs of tile 76, precomputed (`precomputed%`). -/
def oddTile76 : ℕ := precomputed% 60216 0x8cfec67247aa5380
  computed_nat% (tileCert 27 9 31296 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 16 oddTile76Idx))

/-- The stored odd tile `76` equals `tileCert` for row group `7`. Its column list
`oddTile76Idx` has length `16` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `31296` bits. -/
theorem oddTile76_eq : oddTile76 = tileCert 27 9 31296 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 16 oddTile76Idx) := by
  cega [fast]

/-- The column group indices of tile 77, in slots of `7` bits. -/
def oddTile77Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f

/-- The certified block outputs of tile 77, precomputed (`precomputed%`). -/
def oddTile77 : ℕ := precomputed% 23280 0xfef1ee7823c9b14b
  computed_nat% (tileCert 27 8 12288 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 16 oddTile77Idx))

/-- The stored odd tile `77` equals `tileCert` for row group `7`. Its column list
`oddTile77Idx` has length `16` in `7`-bit slots; the stride is `27`, the halving
depth `8` and the block width `12288` bits. -/
theorem oddTile77_eq : oddTile77 = tileCert 27 8 12288 oddNodeRowE (oddGroup 7)
    (tileInput oddGroup 7 16 oddTile77Idx) := by
  cega [fast]

/-- The column group indices of tile 78, in slots of `7` bits. -/
def oddTile78Idx : ℕ :=
  0x68c1628488

/-- The certified block outputs of tile 78, precomputed (`precomputed%`). -/
def oddTile78 : ℕ := precomputed% 29264 0x423cd1c946823006
  computed_nat% (tileCert 26 10 40128 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 6 oddTile78Idx))

/-- The stored odd tile `78` equals `tileCert` for row group `8`. Its column list
`oddTile78Idx` has length `6` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `40128` bits. -/
theorem oddTile78_eq : oddTile78 = tileCert 26 10 40128 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 6 oddTile78Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
