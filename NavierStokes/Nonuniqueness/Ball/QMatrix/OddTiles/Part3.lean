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
# Tiles 34 to 44 of the odd compensation pairing

The blocks of row groups 3 to 4 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 34, in slots of `7` bits. -/
def oddTile34Idx : ℕ :=
  0xb1424407

/-- The certified block outputs of tile 34, precomputed (`precomputed%`). -/
def oddTile34 : ℕ := precomputed% 30376 0x609ac340b1606912
  computed_nat% (tileCert 31 10 49792 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 5 oddTile34Idx))

/-- The stored odd tile `34` equals `tileCert` for row group `3`. Its column list
`oddTile34Idx` has length `5` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `49792` bits. -/
theorem oddTile34_eq : oddTile34 = tileCert 31 10 49792 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 5 oddTile34Idx) := by
  cega [fast]

/-- The column group indices of tile 35, in slots of `7` bits. -/
def oddTile35Idx : ℕ :=
  0x101e3868c

/-- The certified block outputs of tile 35, precomputed (`precomputed%`). -/
def oddTile35 : ℕ := precomputed% 25416 0x6124731ac65b692e
  computed_nat% (tileCert 31 10 41856 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 5 oddTile35Idx))

/-- The stored odd tile `35` equals `tileCert` for row group `3`. Its column list
`oddTile35Idx` has length `5` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `41856` bits. -/
theorem oddTile35_eq : oddTile35 = tileCert 31 10 41856 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 5 oddTile35Idx) := by
  cega [fast]

/-- The column group indices of tile 36, in slots of `7` bits. -/
def oddTile36Idx : ℕ :=
  0xb15284c911

/-- The certified block outputs of tile 36, precomputed (`precomputed%`). -/
def oddTile36 : ℕ := precomputed% 24448 0xfa3963d9fdf44cd6
  computed_nat% (tileCert 31 10 33920 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 6 oddTile36Idx))

/-- The stored odd tile `36` equals `tileCert` for row group `3`. Its column list
`oddTile36Idx` has length `6` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `33920` bits. -/
theorem oddTile36_eq : oddTile36 = tileCert 31 10 33920 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 6 oddTile36Idx) := by
  cega [fast]

/-- The column group indices of tile 37, in slots of `7` bits. -/
def oddTile37Idx : ℕ :=
  0x3c74e1b3464c17

/-- The certified block outputs of tile 37, precomputed (`precomputed%`). -/
def oddTile37 : ℕ := precomputed% 23008 0x91db1f1991b77674
  computed_nat% (tileCert 31 9 24000 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 8 oddTile37Idx))

/-- The stored odd tile `37` equals `tileCert` for row group `3`. Its column list
`oddTile37Idx` has length `8` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `24000` bits. -/
theorem oddTile37_eq : oddTile37 = tileCert 31 9 24000 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 8 oddTile37Idx) := by
  cega [fast]

/-- The column group indices of tile 38, in slots of `7` bits. -/
def oddTile38Idx : ℕ :=
  0x14274c95223448501f

/-- The certified block outputs of tile 38, precomputed (`precomputed%`). -/
def oddTile38 : ℕ := precomputed% 16608 0x37df08beacdca617
  computed_nat% (tileCert 31 8 14080 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 10 oddTile38Idx))

/-- The stored odd tile `38` equals `tileCert` for row group `3`. Its column list
`oddTile38Idx` has length `10` in `7`-bit slots; the stride is `31`, the halving
depth `8` and the block width `14080` bits. -/
theorem oddTile38_eq : oddTile38 = tileCert 31 8 14080 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 10 oddTile38Idx) := by
  cega [fast]

/-- The column group indices of tile 39, in slots of `7` bits. -/
def oddTile39Idx : ℕ :=
  0xd5a3364bd72d58ad529

/-- The certified block outputs of tile 39, precomputed (`precomputed%`). -/
def oddTile39 : ℕ := precomputed% 78632 0xda79824e17a2054d
  computed_nat% (tileCert 31 10 57728 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 11 oddTile39Idx))

/-- The stored odd tile `39` equals `tileCert` for row group `3`. Its column list
`oddTile39Idx` has length `11` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `57728` bits. -/
theorem oddTile39_eq : oddTile39 = tileCert 31 10 57728 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 11 oddTile39Idx) := by
  cega [fast]

/-- The column group indices of tile 40, in slots of `7` bits. -/
def oddTile40Idx : ℕ :=
  0x101fbe7af1dba72e1bb6

/-- The certified block outputs of tile 40, precomputed (`precomputed%`). -/
def oddTile40 : ℕ := precomputed% 66480 0xb7edd27a37afb117
  computed_nat% (tileCert 31 10 49792 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 11 oddTile40Idx))

/-- The stored odd tile `40` equals `tileCert` for row group `3`. Its column list
`oddTile40Idx` has length `11` in `7`-bit slots; the stride is `31`, the halving
depth `10` and the block width `49792` bits. -/
theorem oddTile40_eq : oddTile40 = tileCert 31 10 49792 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 11 oddTile40Idx) := by
  cega [fast]

/-- The column group indices of tile 41, in slots of `7` bits. -/
def oddTile41Idx : ℕ :=
  0x13e74d992e549911e345890e141

/-- The certified block outputs of tile 41, precomputed (`precomputed%`). -/
def oddTile41 : ℕ := precomputed% 57648 0xdd9dcfecb9de27da
  computed_nat% (tileCert 31 9 31936 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 15 oddTile41Idx))

/-- The stored odd tile `41` equals `tileCert` for row group `3`. Its column list
`oddTile41Idx` has length `15` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `31936` bits. -/
theorem oddTile41_eq : oddTile41 = tileCert 31 9 31936 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 15 oddTile41Idx) := by
  cega [fast]

/-- The column group indices of tile 42, in slots of `7` bits. -/
def oddTile42Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d0

/-- The certified block outputs of tile 42, precomputed (`precomputed%`). -/
def oddTile42 : ℕ := precomputed% 21440 0x1a04402d08a8ce56
  computed_nat% (tileCert 31 8 12096 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 15 oddTile42Idx))

/-- The stored odd tile `42` equals `tileCert` for row group `3`. Its column list
`oddTile42Idx` has length `15` in `7`-bit slots; the stride is `31`, the halving
depth `8` and the block width `12096` bits. -/
theorem oddTile42_eq : oddTile42 = tileCert 31 8 12096 oddNodeRowE (oddGroup 3)
    (tileInput oddGroup 3 15 oddTile42Idx) := by
  cega [fast]

/-- The column group indices of tile 43, in slots of `7` bits. -/
def oddTile43Idx : ℕ :=
  0x80e18284

/-- The certified block outputs of tile 43, precomputed (`precomputed%`). -/
def oddTile43 : ℕ := precomputed% 32760 0x678e343830a75c05
  computed_nat% (tileCert 30 10 53952 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 5 oddTile43Idx))

/-- The stored odd tile `43` equals `tileCert` for row group `4`. Its column list
`oddTile43Idx` has length `5` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem oddTile43_eq : oddTile43 = tileCert 30 10 53952 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 5 oddTile43Idx) := by
  cega [fast]

/-- The column group indices of tile 44, in slots of `7` bits. -/
def oddTile44Idx : ℕ :=
  0xd182c509

/-- The certified block outputs of tile 44, precomputed (`precomputed%`). -/
def oddTile44 : ℕ := precomputed% 27000 0xce1ada9855e4c053
  computed_nat% (tileCert 30 10 44352 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 5 oddTile44Idx))

/-- The stored odd tile `44` equals `tileCert` for row group `4`. Its column list
`oddTile44Idx` has length `5` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `44352` bits. -/
theorem oddTile44_eq : oddTile44 = tileCert 30 10 44352 oddNodeRowE (oddGroup 4)
    (tileInput oddGroup 4 5 oddTile44Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
