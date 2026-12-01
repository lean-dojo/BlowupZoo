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
# Tiles 269 to 279 of the odd compensation pairing

The blocks of row groups 62 to 65 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 269, in slots of `7` bits. -/
def oddTile269Idx : ℕ :=
  0x8d121407cf1d386cd19305cb15284c911

/-- The certified block outputs of tile 269, precomputed (`precomputed%`). -/
def oddTile269 : ℕ := precomputed% 50216 0x301269ce1e0de2a3
  computed_nat% (tileCert 20 9 21952 oddNodeRowE (oddGroup 62)
    (tileInput oddGroup 62 19 oddTile269Idx))

/-- The stored odd tile `269` equals `tileCert` for row group `62`. Its column list
`oddTile269Idx` has length `19` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `21952` bits. -/
theorem oddTile269_eq : oddTile269 = tileCert 20 9 21952 oddNodeRowE (oddGroup 62)
    (tileInput oddGroup 62 19 oddTile269Idx) := by
  cega [fast]

/-- The column group indices of tile 270, in slots of `7` bits. -/
def oddTile270Idx : ℕ :=
  0xa3427ce9b325ca93223c68b121c28301fbe5eb96ac56a94a84e992a4

/-- The certified block outputs of tile 270, precomputed (`precomputed%`). -/
def oddTile270 : ℕ := precomputed% 91008 0x098ccd07aa165631
  computed_nat% (tileCert 20 9 23232 oddNodeRowE (oddGroup 62)
    (tileInput oddGroup 62 32 oddTile270Idx))

/-- The stored odd tile `270` equals `tileCert` for row group `62`. Its column list
`oddTile270Idx` has length `32` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem oddTile270_eq : oddTile270 = tileCert 20 9 23232 oddNodeRowE (oddGroup 62)
    (tileInput oddGroup 62 32 oddTile270Idx) := by
  cega [fast]

/-- The column group indices of tile 271, in slots of `7` bits. -/
def oddTile271Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2

/-- The certified block outputs of tile 271, precomputed (`precomputed%`). -/
def oddTile271 : ℕ := precomputed% 10072 0x992e47bcd9e7849c
  computed_nat% (tileCert 20 7 6592 oddNodeRowE (oddGroup 62)
    (tileInput oddGroup 62 13 oddTile271Idx))

/-- The stored odd tile `271` equals `tileCert` for row group `62`. Its column list
`oddTile271Idx` has length `13` in `7`-bit slots; the stride is `20`, the halving
depth `7` and the block width `6592` bits. -/
theorem oddTile271_eq : oddTile271 = tileCert 20 7 6592 oddNodeRowE (oddGroup 62)
    (tileInput oddGroup 62 13 oddTile271Idx) := by
  cega [fast]

/-- The column group indices of tile 272, in slots of `7` bits. -/
def oddTile272Idx : ℕ :=
  0x8d121407cf1d386cd19305cb15284c911

/-- The certified block outputs of tile 272, precomputed (`precomputed%`). -/
def oddTile272 : ℕ := precomputed% 50216 0x135d3b650ea714f4
  computed_nat% (tileCert 20 9 21952 oddNodeRowE (oddGroup 63)
    (tileInput oddGroup 63 19 oddTile272Idx))

/-- The stored odd tile `272` equals `tileCert` for row group `63`. Its column list
`oddTile272Idx` has length `19` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `21952` bits. -/
theorem oddTile272_eq : oddTile272 = tileCert 20 9 21952 oddNodeRowE (oddGroup 63)
    (tileInput oddGroup 63 19 oddTile272Idx) := by
  cega [fast]

/-- The column group indices of tile 273, in slots of `7` bits. -/
def oddTile273Idx : ℕ :=
  0xa54684f9d3664b95264478d16243850603f5eb96ac56a94a84e992a4

/-- The certified block outputs of tile 273, precomputed (`precomputed%`). -/
def oddTile273 : ℕ := precomputed% 90848 0x577c7f58e1c69a70
  computed_nat% (tileCert 20 9 23232 oddNodeRowE (oddGroup 63)
    (tileInput oddGroup 63 32 oddTile273Idx))

/-- The stored odd tile `273` equals `tileCert` for row group `63`. Its column list
`oddTile273Idx` has length `32` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem oddTile273_eq : oddTile273 = tileCert 20 9 23232 oddNodeRowE (oddGroup 63)
    (tileInput oddGroup 63 32 oddTile273Idx) := by
  cega [fast]

/-- The column group indices of tile 274, in slots of `7` bits. -/
def oddTile274Idx : ℕ :=
  0xbd76e5bb566c57ad56a53

/-- The certified block outputs of tile 274, precomputed (`precomputed%`). -/
def oddTile274 : ℕ := precomputed% 9248 0xd23c02dbea30b31e
  computed_nat% (tileCert 20 7 6592 oddNodeRowE (oddGroup 63)
    (tileInput oddGroup 63 12 oddTile274Idx))

/-- The stored odd tile `274` equals `tileCert` for row group `63`. Its column list
`oddTile274Idx` has length `12` in `7`-bit slots; the stride is `20`, the halving
depth `7` and the block width `6592` bits. -/
theorem oddTile274_eq : oddTile274 = tileCert 20 7 6592 oddNodeRowE (oddGroup 63)
    (tileInput oddGroup 63 12 oddTile274Idx) := by
  cega [fast]

/-- The column group indices of tile 275, in slots of `7` bits. -/
def oddTile275Idx : ℕ :=
  0x4a911a24280f9e3a70d9a3260b962a50992

/-- The certified block outputs of tile 275, precomputed (`precomputed%`). -/
def oddTile275 : ℕ := precomputed% 47296 0x6053c8d299779418
  computed_nat% (tileCert 19 9 19648 oddNodeRowE (oddGroup 64)
    (tileInput oddGroup 64 20 oddTile275Idx))

/-- The stored odd tile `275` equals `tileCert` for row group `64`. Its column list
`oddTile275Idx` has length `20` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `19648` bits. -/
theorem oddTile275_eq : oddTile275 = tileCert 19 9 19648 oddNodeRowE (oddGroup 64)
    (tileInput oddGroup 64 20 oddTile275Idx) := by
  cega [fast]

/-- The column group indices of tile 276, in slots of `7` bits. -/
def oddTile276Idx : ℕ :=
  0xb362bd6ab529d2a3427ce9b325ca93223c68b121c283017ae5ab15aa52a13a6

/-- The certified block outputs of tile 276, precomputed (`precomputed%`). -/
def oddTile276 : ℕ := precomputed% 91608 0x61b833828122bc1a
  computed_nat% (tileCert 19 9 20864 oddNodeRowE (oddGroup 64)
    (tileInput oddGroup 64 36 oddTile276Idx))

/-- The stored odd tile `276` equals `tileCert` for row group `64`. Its column list
`oddTile276Idx` has length `36` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `20864` bits. -/
theorem oddTile276_eq : oddTile276 = tileCert 19 9 20864 oddNodeRowE (oddGroup 64)
    (tileInput oddGroup 64 36 oddTile276Idx) := by
  cega [fast]

/-- The column group indices of tile 277, in slots of `7` bits. -/
def oddTile277Idx : ℕ :=
  0x5ebb72dda

/-- The certified block outputs of tile 277, precomputed (`precomputed%`). -/
def oddTile277 : ℕ := precomputed% 1488 0x37c8e6cfd0629a25
  computed_nat% (tileCert 19 6 2624 oddNodeRowE (oddGroup 64)
    (tileInput oddGroup 64 5 oddTile277Idx))

/-- The stored odd tile `277` equals `tileCert` for row group `64`. Its column list
`oddTile277Idx` has length `5` in `7`-bit slots; the stride is `19`, the halving
depth `6` and the block width `2624` bits. -/
theorem oddTile277_eq : oddTile277 = tileCert 19 6 2624 oddNodeRowE (oddGroup 64)
    (tileInput oddGroup 64 5 oddTile277Idx) := by
  cega [fast]

/-- The column group indices of tile 278, in slots of `7` bits. -/
def oddTile278Idx : ℕ :=
  0x274c95223448501f3c74e1b3464c172c54a13

/-- The certified block outputs of tile 278, precomputed (`precomputed%`). -/
def oddTile278 : ℕ := precomputed% 44136 0xa7fd53f172c76d8d
  computed_nat% (tileCert 18 9 17472 oddNodeRowE (oddGroup 65)
    (tileInput oddGroup 65 21 oddTile278Idx))

/-- The stored odd tile `278` equals `tileCert` for row group `65`. Its column list
`oddTile278Idx` has length `21` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `17472` bits. -/
theorem oddTile278_eq : oddTile278 = tileCert 18 9 17472 oddNodeRowE (oddGroup 65)
    (tileInput oddGroup 65 21 oddTile278Idx) := by
  cega [fast]

/-- The column group indices of tile 279, in slots of `7` bits. -/
def oddTile279Idx : ℕ :=
  0xdb96ed59b15eb55a94e951a13e74d992e549911e345890e1415eb96ac56a94a8
    + 0x2f5 * 2 ^ 256

/-- The certified block outputs of tile 279, precomputed (`precomputed%`). -/
def oddTile279 : ℕ := precomputed% 86304 0x48ab4b507c6f6eba
  computed_nat% (tileCert 18 9 18624 oddNodeRowE (oddGroup 65)
    (tileInput oddGroup 65 38 oddTile279Idx))

/-- The stored odd tile `279` equals `tileCert` for row group `65`. Its column list
`oddTile279Idx` has length `38` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem oddTile279_eq : oddTile279 = tileCert 18 9 18624 oddNodeRowE (oddGroup 65)
    (tileInput oddGroup 65 38 oddTile279Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
