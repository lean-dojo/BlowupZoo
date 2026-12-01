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
# Tiles 11 to 21 of the odd compensation pairing

The blocks of row group 1 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 11, in slots of `7` bits. -/
def oddTile11Idx : ℕ :=
  0x80c101

/-- The certified block outputs of tile 11, precomputed (`precomputed%`). -/
def oddTile11 : ℕ := precomputed% 32040 0x81bb8700faf0688f
  computed_nat% (tileCert 33 10 65664 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 4 oddTile11Idx))

/-- The stored odd tile `11` equals `tileCert` for row group `1`. Its column list
`oddTile11Idx` has length `4` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `65664` bits. -/
theorem oddTile11_eq : oddTile11 = tileCert 33 10 65664 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 4 oddTile11Idx) := by
  cega [fast]

/-- The column group indices of tile 12, in slots of `7` bits. -/
def oddTile12Idx : ℕ :=
  0x101c305

/-- The certified block outputs of tile 12, precomputed (`precomputed%`). -/
def oddTile12 : ℕ := precomputed% 27816 0x90778498e33b0579
  computed_nat% (tileCert 33 10 57216 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 4 oddTile12Idx))

/-- The stored odd tile `12` equals `tileCert` for row group `1`. Its column list
`oddTile12Idx` has length `4` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `57216` bits. -/
theorem oddTile12_eq : oddTile12 = tileCert 33 10 57216 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 4 oddTile12Idx) := by
  cega [fast]

/-- The column group indices of tile 13, in slots of `7` bits. -/
def oddTile13Idx : ℕ :=
  0xd182c509

/-- The certified block outputs of tile 13, precomputed (`precomputed%`). -/
def oddTile13 : ℕ := precomputed% 29688 0xc70043e82bfb48b6
  computed_nat% (tileCert 33 10 48768 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 5 oddTile13Idx))

/-- The stored odd tile `13` equals `tileCert` for row group `1`. Its column list
`oddTile13Idx` has length `5` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `48768` bits. -/
theorem oddTile13_eq : oddTile13 = tileCert 33 10 48768 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 5 oddTile13Idx) := by
  cega [fast]

/-- The column group indices of tile 14, in slots of `7` bits. -/
def oddTile14Idx : ℕ :=
  0x992224078e

/-- The certified block outputs of tile 14, precomputed (`precomputed%`). -/
def oddTile14 : ℕ := precomputed% 29184 0x35459b99054a8e63
  computed_nat% (tileCert 33 10 40320 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 6 oddTile14Idx))

/-- The stored odd tile `14` equals `tileCert` for row group `1`. Its column list
`oddTile14Idx` has length `6` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `40320` bits. -/
theorem oddTile14_eq : oddTile14 = tileCert 33 10 40320 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 6 oddTile14Idx) := by
  cega [fast]

/-- The column group indices of tile 15, in slots of `7` bits. -/
def oddTile15Idx : ℕ :=
  0x68c982e58a94

/-- The certified block outputs of tile 15, precomputed (`precomputed%`). -/
def oddTile15 : ℕ := precomputed% 26568 0xecac110c02286bad
  computed_nat% (tileCert 33 9 31872 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 7 oddTile15Idx))

/-- The stored odd tile `15` equals `tileCert` for row group `1`. Its column list
`oddTile15Idx` has length `7` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `31872` bits. -/
theorem oddTile15_eq : oddTile15 = tileCert 33 9 31872 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 7 oddTile15Idx) := by
  cega [fast]

/-- The column group indices of tile 16, in slots of `7` bits. -/
def oddTile16Idx : ℕ :=
  0x448501f3c74e1b

/-- The certified block outputs of tile 16, precomputed (`precomputed%`). -/
def oddTile16 : ℕ := precomputed% 20256 0x66372a782edfcd1e
  computed_nat% (tileCert 33 9 21312 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 8 oddTile16Idx))

/-- The stored odd tile `16` equals `tileCert` for row group `1`. Its column list
`oddTile16Idx` has length `8` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `21312` bits. -/
theorem oddTile16_eq : oddTile16 = tileCert 33 9 21312 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 8 oddTile16Idx) := by
  cega [fast]

/-- The column group indices of tile 17, in slots of `7` bits. -/
def oddTile17Idx : ℕ :=
  0xb562b54a54274c95223

/-- The certified block outputs of tile 17, precomputed (`precomputed%`). -/
def oddTile17 : ℕ := precomputed% 13728 0x3eba8947aebe7776
  computed_nat% (tileCert 33 8 10752 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 11 oddTile17Idx))

/-- The stored odd tile `17` equals `tileCert` for row group `1`. Its column list
`oddTile17Idx` has length `11` in `7`-bit slots; the stride is `33`, the halving
depth `8` and the block width `10752` bits. -/
theorem oddTile17_eq : oddTile17 = tileCert 33 8 10752 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 11 oddTile17Idx) := by
  cega [fast]

/-- The column group indices of tile 18, in slots of `7` bits. -/
def oddTile18Idx : ℕ :=
  0x366ad19b262c17ae

/-- The certified block outputs of tile 18, precomputed (`precomputed%`). -/
def oddTile18 : ℕ := precomputed% 72288 0x7ae06893e767571b
  computed_nat% (tileCert 33 10 65664 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 9 oddTile18Idx))

/-- The stored odd tile `18` equals `tileCert` for row group `1`. Its column list
`oddTile18Idx` has length `9` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `65664` bits. -/
theorem oddTile18_eq : oddTile18 = tileCert 33 10 65664 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 9 oddTile18Idx) := by
  cega [fast]

/-- The column group indices of tile 19, in slots of `7` bits. -/
def oddTile19Idx : ℕ :=
  0x10603f7cf5e3b74e5c37

/-- The certified block outputs of tile 19, precomputed (`precomputed%`). -/
def oddTile19 : ℕ := precomputed% 67848 0xe4a6b0ea217bd9a6
  computed_nat% (tileCert 33 10 50880 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 11 oddTile19Idx))

/-- The stored odd tile `19` equals `tileCert` for row group `1`. Its column list
`oddTile19Idx` has length `11` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `50880` bits. -/
theorem oddTile19_eq : oddTile19 = tileCert 33 10 50880 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 11 oddTile19Idx) := by
  cega [fast]

/-- The column group indices of tile 20, in slots of `7` bits. -/
def oddTile20Idx : ℕ :=
  0x1427ce9b325ca93223c68b121c2

/-- The certified block outputs of tile 20, precomputed (`precomputed%`). -/
def oddTile20 : ℕ := precomputed% 57384 0x265477948447ef8d
  computed_nat% (tileCert 33 9 31872 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 15 oddTile20Idx))

/-- The stored odd tile `20` equals `tileCert` for row group `1`. Its column list
`oddTile20Idx` has length `15` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `31872` bits. -/
theorem oddTile20_eq : oddTile20 = tileCert 33 9 31872 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 15 oddTile20Idx) := by
  cega [fast]

/-- The column group indices of tile 21, in slots of `7` bits. -/
def oddTile21Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 21, precomputed (`precomputed%`). -/
def oddTile21 : ℕ := precomputed% 21192 0xb24d24b0585fdbbd
  computed_nat% (tileCert 33 8 12864 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 14 oddTile21Idx))

/-- The stored odd tile `21` equals `tileCert` for row group `1`. Its column list
`oddTile21Idx` has length `14` in `7`-bit slots; the stride is `33`, the halving
depth `8` and the block width `12864` bits. -/
theorem oddTile21_eq : oddTile21 = tileCert 33 8 12864 oddNodeRowE (oddGroup 1)
    (tileInput oddGroup 1 14 oddTile21Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
