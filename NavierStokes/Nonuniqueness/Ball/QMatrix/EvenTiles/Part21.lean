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
# Tiles 241 to 249 of the even compensation pairing

The blocks of row groups 54 to 56 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 241, in slots of `7` bits. -/
def evenTile241Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3427ce9b325ca93223c68b121c2

/-- The certified block outputs of tile 241, precomputed (`precomputed%`). -/
def evenTile241 : ℕ := precomputed% 104880 0x2110d7c0da97cac7
  computed_nat% (tileCert 28 9 28864 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 30 evenTile241Idx))

/-- The stored even tile `241` equals `tileCert` for row group `54`. Its column list
`evenTile241Idx` has length `30` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `28864` bits. -/
theorem evenTile241_eq : evenTile241 = tileCert 28 9 28864 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 30 evenTile241Idx) := by
  cega [fast]

/-- The column group indices of tile 242, in slots of `7` bits. -/
def evenTile242Idx : ℕ :=
  0x1426488901e3868c1628488

/-- The certified block outputs of tile 242, precomputed (`precomputed%`). -/
def evenTile242 : ℕ := precomputed% 65544 0x344ad60fdbbcd77f
  computed_nat% (tileCert 27 10 41664 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 13 evenTile242Idx))

/-- The stored even tile `242` equals `tileCert` for row group `55`. Its column list
`evenTile242Idx` has length `13` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `41664` bits. -/
theorem evenTile242_eq : evenTile242 = tileCert 27 10 41664 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 13 evenTile242Idx) := by
  cega [fast]

/-- The column group indices of tile 243, in slots of `7` bits. -/
def evenTile243Idx : ℕ :=
  0x9d325488d121407cf1d386cd19305cb15

/-- The certified block outputs of tile 243, precomputed (`precomputed%`). -/
def evenTile243 : ℕ := precomputed% 55536 0xb361d13786a944e6
  computed_nat% (tileCert 27 9 24384 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 19 evenTile243Idx))

/-- The stored even tile `243` equals `tileCert` for row group `55`. Its column list
`evenTile243Idx` has length `19` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `24384` bits. -/
theorem evenTile243_eq : evenTile243 = tileCert 27 9 24384 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 19 evenTile243Idx) := by
  cega [fast]

/-- The column group indices of tile 244, in slots of `7` bits. -/
def evenTile244Idx : ℕ :=
  0x24478d16243850603f7cf5e3b74e5c375eb96ac56a94a8

/-- The certified block outputs of tile 244, precomputed (`precomputed%`). -/
def evenTile244 : ℕ := precomputed% 138000 0x9352418b80d57a89
  computed_nat% (tileCert 27 10 43392 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 26 evenTile244Idx))

/-- The stored even tile `244` equals `tileCert` for row group `55`. Its column list
`evenTile244Idx` has length `26` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `43392` bits. -/
theorem evenTile244_eq : evenTile244 = tileCert 27 10 43392 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 26 evenTile244Idx) := by
  cega [fast]

/-- The column group indices of tile 245, in slots of `7` bits. -/
def evenTile245Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 245, precomputed (`precomputed%`). -/
def evenTile245 : ℕ := precomputed% 53040 0xf7c2090d641a8753
  computed_nat% (tileCert 27 9 19200 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 23 evenTile245Idx))

/-- The stored even tile `245` equals `tileCert` for row group `55`. Its column list
`evenTile245Idx` has length `23` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `19200` bits. -/
theorem evenTile245_eq : evenTile245 = tileCert 27 9 19200 evenNodeRowE (evenGroup 55)
    (tileInput evenGroup 55 23 evenTile245Idx) := by
  cega [fast]

/-- The column group indices of tile 246, in slots of `7` bits. -/
def evenTile246Idx : ℕ :=
  0x15284c911203c70d182c509

/-- The certified block outputs of tile 246, precomputed (`precomputed%`). -/
def evenTile246 : ℕ := precomputed% 60632 0xd3c1af579e070f6a
  computed_nat% (tileCert 26 10 38464 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 13 evenTile246Idx))

/-- The stored even tile `246` equals `tileCert` for row group `56`. Its column list
`evenTile246Idx` has length `13` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `38464` bits. -/
theorem evenTile246_eq : evenTile246 = tileCert 26 10 38464 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 13 evenTile246Idx) := by
  cega [fast]

/-- The column group indices of tile 247, in slots of `7` bits. -/
def evenTile247Idx : ℕ :=
  0x52a13a64a911a24280f9e3a70d9a3260b96

/-- The certified block outputs of tile 247, precomputed (`precomputed%`). -/
def evenTile247 : ℕ := precomputed% 52272 0x623bf90bcb2c7113
  computed_nat% (tileCert 26 9 21824 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 20 evenTile247Idx))

/-- The stored even tile `247` equals `tileCert` for row group `56`. Its column list
`evenTile247Idx` has length `20` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `21824` bits. -/
theorem evenTile247_eq : evenTile247 = tileCert 26 9 21824 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 20 evenTile247Idx) := by
  cega [fast]

/-- The column group indices of tile 248, in slots of `7` bits. -/
def evenTile248Idx : ℕ :=
  0x9b325ca93223c68b121c28301fbe7af1dba72e17ae5ab15aa

/-- The certified block outputs of tile 248, precomputed (`precomputed%`). -/
def evenTile248 : ℕ := precomputed% 137120 0xc4a982b742c49f38
  computed_nat% (tileCert 26 10 40128 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 28 evenTile248Idx))

/-- The stored even tile `248` equals `tileCert` for row group `56`. Its column list
`evenTile248Idx` has length `28` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `40128` bits. -/
theorem evenTile248_eq : evenTile248 = tileCert 26 10 40128 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 28 evenTile248Idx) := by
  cega [fast]

/-- The column group indices of tile 249, in slots of `7` bits. -/
def evenTile249Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3427ce

/-- The certified block outputs of tile 249, precomputed (`precomputed%`). -/
def evenTile249 : ℕ := precomputed% 28928 0x65b9f7bba6fd5bd7
  computed_nat% (tileCert 26 8 13504 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 18 evenTile249Idx))

/-- The stored even tile `249` equals `tileCert` for row group `56`. Its column list
`evenTile249Idx` has length `18` in `7`-bit slots; the stride is `26`, the halving
depth `8` and the block width `13504` bits. -/
theorem evenTile249_eq : evenTile249 = tileCert 26 8 13504 evenNodeRowE (evenGroup 56)
    (tileInput evenGroup 56 18 evenTile249Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
