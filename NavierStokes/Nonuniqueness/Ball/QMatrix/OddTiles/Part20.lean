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
# Tiles 234 to 241 of the odd compensation pairing

The blocks of row groups 52 to 54 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 234, in slots of `7` bits. -/
def oddTile234Idx : ℕ :=
  0x1cb86ed9ab45eb96ac56a94a84e992a446890a0

/-- The certified block outputs of tile 234, precomputed (`precomputed%`). -/
def oddTile234 : ℕ := precomputed% 137408 0x12782fa4be267785
  computed_nat% (tileCert 29 10 50304 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 22 oddTile234Idx))

/-- The stored odd tile `234` equals `tileCert` for row group `52`. Its column list
`oddTile234Idx` has length `22` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem oddTile234_eq : oddTile234 = tileCert 29 10 50304 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 22 oddTile234Idx) := by
  cega [fast]

/-- The column group indices of tile 235, in slots of `7` bits. -/
def oddTile235Idx : ℕ :=
  0x5ab362bd6ab529d2a3427ce9b325ca93223c68b121c28301fbe7af1dba

/-- The certified block outputs of tile 235, precomputed (`precomputed%`). -/
def oddTile235 : ℕ := precomputed% 164584 0x02db9a308e40e076
  computed_nat% (tileCert 29 10 41024 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 33 oddTile235Idx))

/-- The stored odd tile `235` equals `tileCert` for row group `52`. Its column list
`oddTile235Idx` has length `33` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `41024` bits. -/
theorem oddTile235_eq : oddTile235 = tileCert 29 10 41024 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 33 oddTile235Idx) := by
  cega [fast]

/-- The column group indices of tile 236, in slots of `7` bits. -/
def oddTile236Idx : ℕ :=
  0xbd76e5b

/-- The certified block outputs of tile 236, precomputed (`precomputed%`). -/
def oddTile236 : ℕ := precomputed% 1024 0xb4bc2ca787205181
  computed_nat% (tileCert 29 5 2048 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 4 oddTile236Idx))

/-- The stored odd tile `236` equals `tileCert` for row group `52`. Its column list
`oddTile236Idx` has length `4` in `7`-bit slots; the stride is `29`, the halving
depth `5` and the block width `2048` bits. -/
theorem oddTile236_eq : oddTile236 = tileCert 29 5 2048 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 4 oddTile236Idx) := by
  cega [fast]

/-- The column group indices of tile 237, in slots of `7` bits. -/
def oddTile237Idx : ℕ :=
  0x244480f1c3460b1424407

/-- The certified block outputs of tile 237, precomputed (`precomputed%`). -/
def oddTile237 : ℕ := precomputed% 65472 0xa1722cb1ebe5399f
  computed_nat% (tileCert 28 10 44992 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 12 oddTile237Idx))

/-- The stored odd tile `237` equals `tileCert` for row group `53`. Its column list
`oddTile237Idx` has length `12` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `44992` bits. -/
theorem oddTile237_eq : oddTile237 = tileCert 28 10 44992 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 12 oddTile237Idx) := by
  cega [fast]

/-- The column group indices of tile 238, in slots of `7` bits. -/
def oddTile238Idx : ℕ :=
  0x23448501f3c74e1b3464c172c54a13

/-- The certified block outputs of tile 238, precomputed (`precomputed%`). -/
def oddTile238 : ℕ := precomputed% 55288 0x97f439dd62e508fb
  computed_nat% (tileCert 28 9 27072 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 17 oddTile238Idx))

/-- The stored odd tile `238` equals `tileCert` for row group `53`. Its column list
`oddTile238Idx` has length `17` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `27072` bits. -/
theorem oddTile238_eq : oddTile238 = tileCert 28 9 27072 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 17 oddTile238Idx) := by
  cega [fast]

/-- The column group indices of tile 239, in slots of `7` bits. -/
def oddTile239Idx : ℕ :=
  0x80fdf3d78edd3970ddb355eb96ac56a94a84e992a4

/-- The certified block outputs of tile 239, precomputed (`precomputed%`). -/
def oddTile239 : ℕ := precomputed% 138336 0x05b550d294fac5e9
  computed_nat% (tileCert 28 10 46784 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 24 oddTile239Idx))

/-- The stored odd tile `239` equals `tileCert` for row group `53`. Its column list
`oddTile239Idx` has length `24` in `7`-bit slots; the stride is `28`, the halving
depth `10` and the block width `46784` bits. -/
theorem oddTile239_eq : oddTile239 = tileCert 28 10 46784 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 24 oddTile239Idx) := by
  cega [fast]

/-- The column group indices of tile 240, in slots of `7` bits. -/
def oddTile240Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549911e345890e141

/-- The certified block outputs of tile 240, precomputed (`precomputed%`). -/
def oddTile240 : ℕ := precomputed% 104880 0xa05d8adf79c35c5c
  computed_nat% (tileCert 28 9 28864 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 30 oddTile240Idx))

/-- The stored odd tile `240` equals `tileCert` for row group `53`. Its column list
`oddTile240Idx` has length `30` in `7`-bit slots; the stride is `28`, the halving
depth `9` and the block width `28864` bits. -/
theorem oddTile240_eq : oddTile240 = tileCert 28 9 28864 oddNodeRowE (oddGroup 53)
    (tileInput oddGroup 53 30 oddTile240Idx) := by
  cega [fast]

/-- The column group indices of tile 241, in slots of `7` bits. -/
def oddTile241Idx : ℕ :=
  0x26488901e3868c1628488

/-- The certified block outputs of tile 241, precomputed (`precomputed%`). -/
def oddTile241 : ℕ := precomputed% 60552 0x785afad74ca61542
  computed_nat% (tileCert 27 10 41664 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 12 oddTile241Idx))

/-- The stored odd tile `241` equals `tileCert` for row group `54`. Its column list
`oddTile241Idx` has length `12` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `41664` bits. -/
theorem oddTile241_eq : oddTile241 = tileCert 27 10 41664 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 12 oddTile241Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
