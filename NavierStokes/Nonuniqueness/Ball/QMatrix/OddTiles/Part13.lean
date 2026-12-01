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
# Tiles 151 to 162 of the odd compensation pairing

The blocks of row groups 20 to 23 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 151, in slots of `7` bits. -/
def oddTile151Idx : ℕ :=
  0x93223c68b121c25eb96ac56a94a8

/-- The certified block outputs of tile 151, precomputed (`precomputed%`). -/
def oddTile151 : ℕ := precomputed% 32344 0x2df97255ffb7e993
  computed_nat% (tileCert 17 8 16512 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 16 oddTile151Idx))

/-- The stored odd tile `151` equals `tileCert` for row group `20`. Its column list
`oddTile151Idx` has length `16` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `16512` bits. -/
theorem oddTile151_eq : oddTile151 = tileCert 17 8 16512 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 16 oddTile151Idx) := by
  cega [fast]

/-- The column group indices of tile 152, in slots of `7` bits. -/
def oddTile152Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce9b325ca

/-- The certified block outputs of tile 152, precomputed (`precomputed%`). -/
def oddTile152 : ℕ := precomputed% 27840 0xb3fd51058918b55a
  computed_nat% (tileCert 17 8 11072 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 21 oddTile152Idx))

/-- The stored odd tile `152` equals `tileCert` for row group `20`. Its column list
`oddTile152Idx` has length `21` in `7`-bit slots; the stride is `17`, the halving
depth `8` and the block width `11072` bits. -/
theorem oddTile152_eq : oddTile152 = tileCert 17 8 11072 oddNodeRowE (oddGroup 20)
    (tileInput oddGroup 20 21 oddTile152Idx) := by
  cega [fast]

/-- The column group indices of tile 153, in slots of `7` bits. -/
def oddTile153Idx : ℕ :=
  0xf1d386cd19305cb15

/-- The certified block outputs of tile 153, precomputed (`precomputed%`). -/
def oddTile153 : ℕ := precomputed% 17392 0x7706cfcb55485409
  computed_nat% (tileCert 16 8 14528 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 10 oddTile153Idx))

/-- The stored odd tile `153` equals `tileCert` for row group `21`. Its column list
`oddTile153Idx` has length `10` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem oddTile153_eq : oddTile153 = tileCert 16 8 14528 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 10 oddTile153Idx) := by
  cega [fast]

/-- The column group indices of tile 154, in slots of `7` bits. -/
def oddTile154Idx : ℕ :=
  0x54a54274c95223448501f

/-- The certified block outputs of tile 154, precomputed (`precomputed%`). -/
def oddTile154 : ℕ := precomputed% 10400 0x8379a0e666877a9e
  computed_nat% (tileCert 16 7 7360 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 12 oddTile154Idx))

/-- The stored odd tile `154` equals `tileCert` for row group `21`. Its column list
`oddTile154Idx` has length `12` in `7`-bit slots; the stride is `16`, the halving
depth `7` and the block width `7360` bits. -/
theorem oddTile154_eq : oddTile154 = tileCert 16 7 7360 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 12 oddTile154Idx) := by
  cega [fast]

/-- The column group indices of tile 155, in slots of `7` bits. -/
def oddTile155Idx : ℕ :=
  0x27ce9b325ca93223c68b121af5cb562b

/-- The certified block outputs of tile 155, precomputed (`precomputed%`). -/
def oddTile155 : ℕ := precomputed% 31792 0x3d40def272b2569f
  computed_nat% (tileCert 16 8 14528 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 18 oddTile155Idx))

/-- The stored odd tile `155` equals `tileCert` for row group `21`. Its column list
`oddTile155Idx` has length `18` in `7`-bit slots; the stride is `16`, the halving
depth `8` and the block width `14528` bits. -/
theorem oddTile155_eq : oddTile155 = tileCert 16 8 14528 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 18 oddTile155Idx) := by
  cega [fast]

/-- The column group indices of tile 156, in slots of `7` bits. -/
def oddTile156Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d0

/-- The certified block outputs of tile 156, precomputed (`precomputed%`). -/
def oddTile156 : ℕ := precomputed% 11240 0xb3c7dc4790ff6edc
  computed_nat% (tileCert 16 7 6336 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 15 oddTile156Idx))

/-- The stored odd tile `156` equals `tileCert` for row group `21`. Its column list
`oddTile156Idx` has length `15` in `7`-bit slots; the stride is `16`, the halving
depth `7` and the block width `6336` bits. -/
theorem oddTile156_eq : oddTile156 = tileCert 16 7 6336 oddNodeRowE (oddGroup 21)
    (tileInput oddGroup 21 15 oddTile156Idx) := by
  cega [fast]

/-- The column group indices of tile 157, in slots of `7` bits. -/
def oddTile157Idx : ℕ :=
  0xf9e3a70d9a3260b96

/-- The certified block outputs of tile 157, precomputed (`precomputed%`). -/
def oddTile157 : ℕ := precomputed% 15120 0x429772452237999b
  computed_nat% (tileCert 15 8 12672 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 10 oddTile157Idx))

/-- The stored odd tile `157` equals `tileCert` for row group `22`. Its column list
`oddTile157Idx` has length `10` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem oddTile157_eq : oddTile157 = tileCert 15 8 12672 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 10 oddTile157Idx) := by
  cega [fast]

/-- The column group indices of tile 158, in slots of `7` bits. -/
def oddTile158Idx : ℕ :=
  0x56a94a84e992a446890a0

/-- The certified block outputs of tile 158, precomputed (`precomputed%`). -/
def oddTile158 : ℕ := precomputed% 9768 0x663469fcfe1f1452
  computed_nat% (tileCert 15 7 6912 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 12 oddTile158Idx))

/-- The stored odd tile `158` equals `tileCert` for row group `22`. Its column list
`oddTile158Idx` has length `12` in `7`-bit slots; the stride is `15`, the halving
depth `7` and the block width `6912` bits. -/
theorem oddTile158_eq : oddTile158 = tileCert 15 7 6912 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 12 oddTile158Idx) := by
  cega [fast]

/-- The column group indices of tile 159, in slots of `7` bits. -/
def oddTile159Idx : ℕ :=
  0xa94e951a13e74d992e549911e3455eb96ac

/-- The certified block outputs of tile 159, precomputed (`precomputed%`). -/
def oddTile159 : ℕ := precomputed% 30600 0x7afe789e1615f798
  computed_nat% (tileCert 15 8 12672 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 20 oddTile159Idx))

/-- The stored odd tile `159` equals `tileCert` for row group `22`. Its column list
`oddTile159Idx` has length `20` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem oddTile159_eq : oddTile159 = tileCert 15 8 12672 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 20 oddTile159Idx) := by
  cega [fast]

/-- The column group indices of tile 160, in slots of `7` bits. -/
def oddTile160Idx : ℕ :=
  0x2f5db96ed59b15eb55

/-- The certified block outputs of tile 160, precomputed (`precomputed%`). -/
def oddTile160 : ℕ := precomputed% 4680 0xdc9168f4f20fcded
  computed_nat% (tileCert 15 6 4032 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 10 oddTile160Idx))

/-- The stored odd tile `160` equals `tileCert` for row group `22`. Its column list
`oddTile160Idx` has length `10` in `7`-bit slots; the stride is `15`, the halving
depth `6` and the block width `4032` bits. -/
theorem oddTile160_eq : oddTile160 = tileCert 15 6 4032 oddNodeRowE (oddGroup 22)
    (tileInput oddGroup 22 10 oddTile160Idx) := by
  cega [fast]

/-- The column group indices of tile 161, in slots of `7` bits. -/
def oddTile161Idx : ℕ :=
  0x8501f3c74e1b3464c17

/-- The certified block outputs of tile 161, precomputed (`precomputed%`). -/
def oddTile161 : ℕ := precomputed% 14376 0x8c5ee18ecb2d18e9
  computed_nat% (tileCert 14 8 10944 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 11 oddTile161Idx))

/-- The stored odd tile `161` equals `tileCert` for row group `23`. Its column list
`oddTile161Idx` has length `11` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile161_eq : oddTile161 = tileCert 14 8 10944 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 11 oddTile161Idx) := by
  cega [fast]

/-- The column group indices of tile 162, in slots of `7` bits. -/
def oddTile162Idx : ℕ :=
  0x2e5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 162, precomputed (`precomputed%`). -/
def oddTile162 : ℕ := precomputed% 8488 0x238a98adc28608b5
  computed_nat% (tileCert 14 7 5568 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 13 oddTile162Idx))

/-- The stored odd tile `162` equals `tileCert` for row group `23`. Its column list
`oddTile162Idx` has length `13` in `7`-bit slots; the stride is `14`, the halving
depth `7` and the block width `5568` bits. -/
theorem oddTile162_eq : oddTile162 = tileCert 14 7 5568 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 13 oddTile162Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
