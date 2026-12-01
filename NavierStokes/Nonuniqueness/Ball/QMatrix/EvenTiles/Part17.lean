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
# Tiles 211 to 217 of the even compensation pairing

The blocks of row groups 48 to 49 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 211, in slots of `7` bits. -/
def evenTile211Idx : ℕ :=
  0x3a72e1bb66ad19b262c17ae5ab15aa52a13a6

/-- The certified block outputs of tile 211, precomputed (`precomputed%`). -/
def evenTile211 : ℕ := precomputed% 169992 0xb57a109c4c3bf191
  computed_nat% (tileCert 33 10 65664 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 21 evenTile211Idx))

/-- The stored even tile `211` equals `tileCert` for row group `48`. Its column list
`evenTile211Idx` has length `21` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `65664` bits. -/
theorem evenTile211_eq : evenTile211 = tileCert 33 10 65664 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 21 evenTile211Idx) := by
  cega [fast]

/-- The column group indices of tile 212, in slots of `7` bits. -/
def evenTile212Idx : ℕ :=
  0x166c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b

/-- The certified block outputs of tile 212, precomputed (`precomputed%`). -/
def evenTile212 : ℕ := precomputed% 167592 0x0c579ae0b9dbb5af
  computed_nat% (tileCert 33 10 44544 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 31 evenTile212Idx))

/-- The stored even tile `212` equals `tileCert` for row group `48`. Its column list
`evenTile212Idx` has length `31` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `44544` bits. -/
theorem evenTile212_eq : evenTile212 = tileCert 33 10 44544 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 31 evenTile212Idx) := by
  cega [fast]

/-- The column group indices of tile 213, in slots of `7` bits. -/
def evenTile213Idx : ℕ :=
  0x2fdebb72dda

/-- The certified block outputs of tile 213, precomputed (`precomputed%`). -/
def evenTile213 : ℕ := precomputed% 3048 0x6639b22d2b373f60
  computed_nat% (tileCert 33 7 4416 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 6 evenTile213Idx))

/-- The stored even tile `213` equals `tileCert` for row group `48`. Its column list
`evenTile213Idx` has length `6` in `7`-bit slots; the stride is `33`, the halving
depth `7` and the block width `4416` bits. -/
theorem evenTile213_eq : evenTile213 = tileCert 33 7 4416 evenNodeRowE (evenGroup 48)
    (tileInput evenGroup 48 6 evenTile213Idx) := by
  cega [fast]

/-- The column group indices of tile 214, in slots of `7` bits. -/
def evenTile214Idx : ℕ :=
  0xa12203860a10182

/-- The certified block outputs of tile 214, precomputed (`precomputed%`). -/
def evenTile214 : ℕ := precomputed% 65240 0xe2425d30d76fc535
  computed_nat% (tileCert 32 10 59584 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 9 evenTile214Idx))

/-- The stored even tile `214` equals `tileCert` for row group `49`. Its column list
`evenTile214Idx` has length `9` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `59584` bits. -/
theorem evenTile214_eq : evenTile214 = tileCert 32 10 59584 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 9 evenTile214Idx) := by
  cega [fast]

/-- The column group indices of tile 215, in slots of `7` bits. -/
def evenTile215Idx : ℕ :=
  0x2c54a13244480f1c3460b

/-- The certified block outputs of tile 215, precomputed (`precomputed%`). -/
def evenTile215 : ℕ := precomputed% 62752 0xd0e997c1bbdb569f
  computed_nat% (tileCert 32 10 43200 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 12 evenTile215Idx))

/-- The stored even tile `215` equals `tileCert` for row group `49`. Its column list
`evenTile215Idx` has length `12` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `43200` bits. -/
theorem evenTile215_eq : evenTile215 = tileCert 32 10 43200 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 12 evenTile215Idx) := by
  cega [fast]

/-- The column group indices of tile 216, in slots of `7` bits. -/
def evenTile216Idx : ℕ :=
  0x14274c95223448501f3c74e1b3464c17

/-- The certified block outputs of tile 216, precomputed (`precomputed%`). -/
def evenTile216 : ℕ := precomputed% 53424 0xa7c7309e7cf65773
  computed_nat% (tileCert 32 9 24768 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 18 evenTile216Idx))

/-- The stored even tile `216` equals `tileCert` for row group `49`. Its column list
`evenTile216Idx` has length `18` in `7`-bit slots; the stride is `32`, the halving
depth `9` and the block width `24768` bits. -/
theorem evenTile216_eq : evenTile216 = tileCert 32 9 24768 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 18 evenTile216Idx) := by
  cega [fast]

/-- The column group indices of tile 217, in slots of `7` bits. -/
def evenTile217Idx : ℕ :=
  0x3e7af1dba72e1bb66ad19b262bd72d58ad529

/-- The certified block outputs of tile 217, precomputed (`precomputed%`). -/
def evenTile217 : ℕ := precomputed% 158968 0x299b3382ef2df5d2
  computed_nat% (tileCert 32 10 61632 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 21 evenTile217Idx))

/-- The stored even tile `217` equals `tileCert` for row group `49`. Its column list
`evenTile217Idx` has length `21` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `61632` bits. -/
theorem evenTile217_eq : evenTile217 = tileCert 32 10 61632 evenNodeRowE (evenGroup 49)
    (tileInput evenGroup 49 21 evenTile217Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
