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
# Tiles 153 to 166 of the even compensation pairing

The blocks of row groups 21 to 25 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 153, in slots of `7` bits. -/
def evenTile153Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 153, precomputed (`precomputed%`). -/
def evenTile153 : ℕ := precomputed% 11240 0x736842e07c6f13d3
  computed_nat% (tileCert 16 7 6336 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 15 evenTile153Idx))

/-- The stored even tile `153` equals `tileCert` for row group `21`. Its column list
`evenTile153Idx` has length `15` in `7`-bit slots; the stride is `16`, the halving
depth `7` and the block width `6336` bits. -/
theorem evenTile153_eq : evenTile153 = tileCert 16 7 6336 evenNodeRowE (evenGroup 21)
    (tileInput evenGroup 21 15 evenTile153Idx) := by
  cega [fast]

/-- The column group indices of tile 154, in slots of `7` bits. -/
def evenTile154Idx : ℕ :=
  0xf9e3a70d9a3260b96

/-- The certified block outputs of tile 154, precomputed (`precomputed%`). -/
def evenTile154 : ℕ := precomputed% 15120 0x872938261d3aef04
  computed_nat% (tileCert 15 8 12672 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 10 evenTile154Idx))

/-- The stored even tile `154` equals `tileCert` for row group `22`. Its column list
`evenTile154Idx` has length `10` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem evenTile154_eq : evenTile154 = tileCert 15 8 12672 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 10 evenTile154Idx) := by
  cega [fast]

/-- The column group indices of tile 155, in slots of `7` bits. -/
def evenTile155Idx : ℕ :=
  0x2c56a94a84e992a446890a0

/-- The certified block outputs of tile 155, precomputed (`precomputed%`). -/
def evenTile155 : ℕ := precomputed% 9072 0xe946f8c93fab0e7d
  computed_nat% (tileCert 15 7 5952 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 13 evenTile155Idx))

/-- The stored even tile `155` equals `tileCert` for row group `22`. Its column list
`evenTile155Idx` has length `13` in `7`-bit slots; the stride is `15`, the halving
depth `7` and the block width `5952` bits. -/
theorem evenTile155_eq : evenTile155 = tileCert 15 7 5952 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 13 evenTile155Idx) := by
  cega [fast]

/-- The column group indices of tile 156, in slots of `7` bits. -/
def evenTile156Idx : ℕ :=
  0xab529d2a3427ce9b325ca93223c68abd72d

/-- The certified block outputs of tile 156, precomputed (`precomputed%`). -/
def evenTile156 : ℕ := precomputed% 30600 0x19fa1fe0cee43427
  computed_nat% (tileCert 15 8 12672 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 20 evenTile156Idx))

/-- The stored even tile `156` equals `tileCert` for row group `22`. Its column list
`evenTile156Idx` has length `20` in `7`-bit slots; the stride is `15`, the halving
depth `8` and the block width `12672` bits. -/
theorem evenTile156_eq : evenTile156 = tileCert 15 8 12672 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 20 evenTile156Idx) := by
  cega [fast]

/-- The column group indices of tile 157, in slots of `7` bits. -/
def evenTile157Idx : ℕ :=
  0x2fdebb72ddab362bd6

/-- The certified block outputs of tile 157, precomputed (`precomputed%`). -/
def evenTile157 : ℕ := precomputed% 3600 0x98c0823cc929c8db
  computed_nat% (tileCert 15 6 3072 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 10 evenTile157Idx))

/-- The stored even tile `157` equals `tileCert` for row group `22`. Its column list
`evenTile157Idx` has length `10` in `7`-bit slots; the stride is `15`, the halving
depth `6` and the block width `3072` bits. -/
theorem evenTile157_eq : evenTile157 = tileCert 15 6 3072 evenNodeRowE (evenGroup 22)
    (tileInput evenGroup 22 10 evenTile157Idx) := by
  cega [fast]

/-- The column group indices of tile 158, in slots of `7` bits. -/
def evenTile158Idx : ℕ :=
  0x8501f3c74e1b3464c17

/-- The certified block outputs of tile 158, precomputed (`precomputed%`). -/
def evenTile158 : ℕ := precomputed% 14376 0x139f5e9ac6475669
  computed_nat% (tileCert 14 8 10944 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 11 evenTile158Idx))

/-- The stored even tile `158` equals `tileCert` for row group `23`. Its column list
`evenTile158Idx` has length `11` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem evenTile158_eq : evenTile158 = tileCert 14 8 10944 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 11 evenTile158Idx) := by
  cega [fast]

/-- The column group indices of tile 159, in slots of `7` bits. -/
def evenTile159Idx : ℕ :=
  0x2e5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 159, precomputed (`precomputed%`). -/
def evenTile159 : ℕ := precomputed% 7144 0x4ba3a3619cd57438
  computed_nat% (tileCert 14 7 4672 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 13 evenTile159Idx))

/-- The stored even tile `159` equals `tileCert` for row group `23`. Its column list
`evenTile159Idx` has length `13` in `7`-bit slots; the stride is `14`, the halving
depth `7` and the block width `4672` bits. -/
theorem evenTile159_eq : evenTile159 = tileCert 14 7 4672 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 13 evenTile159Idx) := by
  cega [fast]

/-- The column group indices of tile 160, in slots of `7` bits. -/
def evenTile160Idx : ℕ :=
  0x172ddab362bd6ab529d2a3427ce9b325ca93223af

/-- The certified block outputs of tile 160, precomputed (`precomputed%`). -/
def evenTile160 : ℕ := precomputed% 30232 0x06f20cb7ab5a7c12
  computed_nat% (tileCert 14 8 10944 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 23 evenTile160Idx))

/-- The stored even tile `160` equals `tileCert` for row group `23`. Its column list
`evenTile160Idx` has length `23` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem evenTile160_eq : evenTile160 = tileCert 14 8 10944 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 23 evenTile160Idx) := by
  cega [fast]

/-- The column group indices of tile 161, in slots of `7` bits. -/
def evenTile161Idx : ℕ :=
  0x17ef5d

/-- The certified block outputs of tile 161, precomputed (`precomputed%`). -/
def evenTile161 : ℕ := precomputed% 408 0xd2eff31709355f43
  computed_nat% (tileCert 14 4 1088 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 3 evenTile161Idx))

/-- The stored even tile `161` equals `tileCert` for row group `23`. Its column list
`evenTile161Idx` has length `3` in `7`-bit slots; the stride is `14`, the halving
depth `4` and the block width `1088` bits. -/
theorem evenTile161_eq : evenTile161 = tileCert 14 4 1088 evenNodeRowE (evenGroup 23)
    (tileInput evenGroup 23 3 evenTile161Idx) := by
  cega [fast]

/-- The column group indices of tile 162, in slots of `7` bits. -/
def evenTile162Idx : ℕ :=
  0x890a03e78e9c3668c98

/-- The certified block outputs of tile 162, precomputed (`precomputed%`). -/
def evenTile162 : ℕ := precomputed% 12224 0x7709f2c5526b7e11
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 24)
    (tileInput evenGroup 24 11 evenTile162Idx))

/-- The stored even tile `162` equals `tileCert` for row group `24`. Its column list
`evenTile162Idx` has length `11` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile162_eq : evenTile162 = tileCert 13 8 9344 evenNodeRowE (evenGroup 24)
    (tileInput evenGroup 24 11 evenTile162Idx) := by
  cega [fast]

/-- The column group indices of tile 163, in slots of `7` bits. -/
def evenTile163Idx : ℕ :=
  0x242f5cb562b54a54274c95223

/-- The certified block outputs of tile 163, precomputed (`precomputed%`). -/
def evenTile163 : ℕ := precomputed% 16352 0xb96c14142370c9de
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 24)
    (tileInput evenGroup 24 14 evenTile163Idx))

/-- The stored even tile `163` equals `tileCert` for row group `24`. Its column list
`evenTile163Idx` has length `14` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile163_eq : evenTile163 = tileCert 13 8 9344 evenNodeRowE (evenGroup 24)
    (tileInput evenGroup 24 14 evenTile163Idx) := by
  cega [fast]

/-- The column group indices of tile 164, in slots of `7` bits. -/
def evenTile164Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 164, precomputed (`precomputed%`). -/
def evenTile164 : ℕ := precomputed% 25824 0x4d9c69a35801c0b0
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 24)
    (tileInput evenGroup 24 23 evenTile164Idx))

/-- The stored even tile `164` equals `tileCert` for row group `24`. Its column list
`evenTile164Idx` has length `23` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile164_eq : evenTile164 = tileCert 13 8 9344 evenNodeRowE (evenGroup 24)
    (tileInput evenGroup 24 23 evenTile164Idx) := by
  cega [fast]

/-- The column group indices of tile 165, in slots of `7` bits. -/
def evenTile165Idx : ℕ :=
  0x8d121407cf1d386cd19

/-- The certified block outputs of tile 165, precomputed (`precomputed%`). -/
def evenTile165 : ℕ := precomputed% 12224 0xdeef596376193d1f
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 25)
    (tileInput evenGroup 25 11 evenTile165Idx))

/-- The stored even tile `165` equals `tileCert` for row group `25`. Its column list
`evenTile165Idx` has length `11` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile165_eq : evenTile165 = tileCert 13 8 9344 evenNodeRowE (evenGroup 25)
    (tileInput evenGroup 25 11 evenTile165Idx) := by
  cega [fast]

/-- The column group indices of tile 166, in slots of `7` bits. -/
def evenTile166Idx : ℕ :=
  0x24c85eb96ac56a94a84e992a4

/-- The certified block outputs of tile 166, precomputed (`precomputed%`). -/
def evenTile166 : ℕ := precomputed% 16352 0x9b7882dcf5bcdfeb
  computed_nat% (tileCert 13 8 9344 evenNodeRowE (evenGroup 25)
    (tileInput evenGroup 25 14 evenTile166Idx))

/-- The stored even tile `166` equals `tileCert` for row group `25`. Its column list
`evenTile166Idx` has length `14` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem evenTile166_eq : evenTile166 = tileCert 13 8 9344 evenNodeRowE (evenGroup 25)
    (tileInput evenGroup 25 14 evenTile166Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
