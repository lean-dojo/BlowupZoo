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
# Tiles 234 to 240 of the even compensation pairing

The blocks of row groups 53 to 54 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 234, in slots of `7` bits. -/
def evenTile234Idx : ℕ :=
  0x4078e1a3058a1220386

/-- The certified block outputs of tile 234, precomputed (`precomputed%`). -/
def evenTile234 : ℕ := precomputed% 64528 0x4ad43fa8b3e94463
  computed_nat% (tileCert 29 10 48448 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 11 evenTile234Idx))

/-- The stored even tile `234` equals `tileCert` for row group `53`. Its column list
`evenTile234Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `48448` bits. -/
theorem evenTile234_eq : evenTile234 = tileCert 29 10 48448 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 11 evenTile234Idx) := by
  cega [fast]

/-- The column group indices of tile 235, in slots of `7` bits. -/
def evenTile235Idx : ℕ :=
  0x407cf1d386cd19305cb15284c911

/-- The certified block outputs of tile 235, precomputed (`precomputed%`). -/
def evenTile235 : ℕ := precomputed% 57456 0x299bf22d9f955115
  computed_nat% (tileCert 29 9 29888 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 16 evenTile235Idx))

/-- The stored even tile `235` equals `tileCert` for row group `53`. Its column list
`evenTile235Idx` has length `16` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `29888` bits. -/
theorem evenTile235_eq : evenTile235 = tileCert 29 9 29888 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 16 evenTile235Idx) := by
  cega [fast]

/-- The column group indices of tile 236, in slots of `7` bits. -/
def evenTile236Idx : ℕ :=
  0xf1dba72e1bb66abd72d58ad529509d325488d121

/-- The certified block outputs of tile 236, precomputed (`precomputed%`). -/
def evenTile236 : ℕ := precomputed% 143000 0x4460902b3b96a18a
  computed_nat% (tileCert 29 10 50304 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 23 evenTile236Idx))

/-- The stored even tile `236` equals `tileCert` for row group `53`. Its column list
`evenTile236Idx` has length `23` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem evenTile236_eq : evenTile236 = tileCert 29 10 50304 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 23 evenTile236Idx) := by
  cega [fast]

/-- The column group indices of tile 237, in slots of `7` bits. -/
def evenTile237Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951a13e74d992e549911e345890e14180fdf3d

/-- The certified block outputs of tile 237, precomputed (`precomputed%`). -/
def evenTile237 : ℕ := precomputed% 158832 0x0674b813a76f2f7b
  computed_nat% (tileCert 29 10 37312 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 35 evenTile237Idx))

/-- The stored even tile `237` equals `tileCert` for row group `53`. Its column list
`evenTile237Idx` has length `35` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `37312` bits. -/
theorem evenTile237_eq : evenTile237 = tileCert 29 10 37312 evenNodeRowE (evenGroup 53)
    (tileInput evenGroup 53 35 evenTile237Idx) := by
  cega [fast]

/-- The column group indices of tile 238, in slots of `7` bits. -/
def evenTile238Idx : ℕ :=
  0x244480f1c3460b1424407

/-- The certified block outputs of tile 238, precomputed (`precomputed%`). -/
def evenTile238 : ℕ := precomputed% 65472 0xc107d518bab2c203
  computed_nat% (tileCert 28 10 44992 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 12 evenTile238Idx))

/-- The stored even tile `238` equals `tileCert` for row group `54`. Its column list
`evenTile238Idx` has length `12` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `44992` bits. -/
theorem evenTile238_eq : evenTile238 = tileCert 28 10 44992 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 12 evenTile238Idx) := by
  cega [fast]

/-- The column group indices of tile 239, in slots of `7` bits. -/
def evenTile239Idx : ℕ :=
  0x23448501f3c74e1b3464c172c54a13

/-- The certified block outputs of tile 239, precomputed (`precomputed%`). -/
def evenTile239 : ℕ := precomputed% 55288 0xab011484eb6903d6
  computed_nat% (tileCert 28 9 27072 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 17 evenTile239Idx))

/-- The stored even tile `239` equals `tileCert` for row group `54`. Its column list
`evenTile239Idx` has length `17` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `27072` bits. -/
theorem evenTile239_eq : evenTile239 = tileCert 28 9 27072 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 17 evenTile239Idx) := by
  cega [fast]

/-- The column group indices of tile 240, in slots of `7` bits. -/
def evenTile240Idx : ℕ :=
  0x8301fbe7af1dba72e1bb65eb96ac56a94a84e992a4

/-- The certified block outputs of tile 240, precomputed (`precomputed%`). -/
def evenTile240 : ℕ := precomputed% 138112 0x381a818bba7f98b4
  computed_nat% (tileCert 28 10 46784 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 24 evenTile240Idx))

/-- The stored even tile `240` equals `tileCert` for row group `54`. Its column list
`evenTile240Idx` has length `24` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `46784` bits. -/
theorem evenTile240_eq : evenTile240 = tileCert 28 10 46784 evenNodeRowE (evenGroup 54)
    (tileInput evenGroup 54 24 evenTile240Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
