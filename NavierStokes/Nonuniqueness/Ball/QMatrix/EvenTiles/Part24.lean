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
# Tiles 269 to 279 of the even compensation pairing

The blocks of row groups 62 to 66 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 269, in slots of `7` bits. -/
def evenTile269Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f9d3664b

/-- The certified block outputs of tile 269, precomputed (`precomputed%`). -/
def evenTile269 : ℕ := precomputed% 30912 0xab3252614cca70df
  computed_nat% (tileCert 21 8 12288 evenNodeRowE (evenGroup 62)
    (tileInput evenGroup 62 21 evenTile269Idx))

/-- The stored even tile `269` equals `tileCert` for row group `62`. Its column list
`evenTile269Idx` has length `21` in `7`-bit slots; the stride is `21`, the halving
depth `8` and the block width `12288` bits. -/
theorem evenTile269_eq : evenTile269 = tileCert 21 8 12288 evenNodeRowE (evenGroup 62)
    (tileInput evenGroup 62 21 evenTile269Idx) := by
  cega [fast]

/-- The column group indices of tile 270, in slots of `7` bits. -/
def evenTile270Idx : ℕ :=
  0x890a03e78e9c3668c982e58a942648890

/-- The certified block outputs of tile 270, precomputed (`precomputed%`). -/
def evenTile270 : ℕ := precomputed% 50216 0xeb5e596554976e64
  computed_nat% (tileCert 20 9 21952 evenNodeRowE (evenGroup 63)
    (tileInput evenGroup 63 19 evenTile270Idx))

/-- The stored even tile `270` equals `tileCert` for row group `63`. Its column list
`evenTile270Idx` has length `19` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `21952` bits. -/
theorem evenTile270_eq : evenTile270 = tileCert 20 9 21952 evenNodeRowE (evenGroup 63)
    (tileInput evenGroup 63 19 evenTile270Idx) := by
  cega [fast]

/-- The column group indices of tile 271, in slots of `7` bits. -/
def evenTile271Idx : ℕ :=
  0x1427ce9b325ca93223c68b121c28301faf5cb562b54a54274c95223

/-- The certified block outputs of tile 271, precomputed (`precomputed%`). -/
def evenTile271 : ℕ := precomputed% 88104 0x8e89d1983f2c746c
  computed_nat% (tileCert 20 9 23232 evenNodeRowE (evenGroup 63)
    (tileInput evenGroup 63 31 evenTile271Idx))

/-- The stored even tile `271` equals `tileCert` for row group `63`. Its column list
`evenTile271Idx` has length `31` in `7`-bit slots; the stride is `20`, the halving
depth `9` and the block width `23232` bits. -/
theorem evenTile271_eq : evenTile271 = tileCert 20 9 23232 evenNodeRowE (evenGroup 63)
    (tileInput evenGroup 63 31 evenTile271Idx) := by
  cega [fast]

/-- The column group indices of tile 272, in slots of `7` bits. -/
def evenTile272Idx : ℕ :=
  0x17ef5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 272, precomputed (`precomputed%`). -/
def evenTile272 : ℕ := precomputed% 13960 0x28e62a8bd110fa5c
  computed_nat% (tileCert 20 7 7872 evenNodeRowE (evenGroup 63)
    (tileInput evenGroup 63 15 evenTile272Idx))

/-- The stored even tile `272` equals `tileCert` for row group `63`. Its column list
`evenTile272Idx` has length `15` in `7`-bit slots; the stride is `20`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile272_eq : evenTile272 = tileCert 20 7 7872 evenNodeRowE (evenGroup 63)
    (tileInput evenGroup 63 15 evenTile272Idx) := by
  cega [fast]

/-- The column group indices of tile 273, in slots of `7` bits. -/
def evenTile273Idx : ℕ :=
  0x488d121407cf1d386cd19305cb15284c911

/-- The certified block outputs of tile 273, precomputed (`precomputed%`). -/
def evenTile273 : ℕ := precomputed% 47296 0x4ed969edbda3ca2b
  computed_nat% (tileCert 19 9 19648 evenNodeRowE (evenGroup 64)
    (tileInput evenGroup 64 20 evenTile273Idx))

/-- The stored even tile `273` equals `tileCert` for row group `64`. Its column list
`evenTile273Idx` has length `20` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `19648` bits. -/
theorem evenTile273_eq : evenTile273 = tileCert 19 9 19648 evenNodeRowE (evenGroup 64)
    (tileInput evenGroup 64 20 evenTile273Idx) := by
  cega [fast]

/-- The column group indices of tile 274, in slots of `7` bits. -/
def evenTile274Idx : ℕ :=
  0x2b55a94e951a13e74d992e549911e345890e14180bd72d58ad529509d325

/-- The certified block outputs of tile 274, precomputed (`precomputed%`). -/
def evenTile274 : ℕ := precomputed% 86544 0xdf4cef9c232f6aa5
  computed_nat% (tileCert 19 9 20864 evenNodeRowE (evenGroup 64)
    (tileInput evenGroup 64 34 evenTile274Idx))

/-- The stored even tile `274` equals `tileCert` for row group `64`. Its column list
`evenTile274Idx` has length `34` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `20864` bits. -/
theorem evenTile274_eq : evenTile274 = tileCert 19 9 20864 evenNodeRowE (evenGroup 64)
    (tileInput evenGroup 64 34 evenTile274Idx) := by
  cega [fast]

/-- The column group indices of tile 275, in slots of `7` bits. -/
def evenTile275Idx : ℕ :=
  0x5fbd76e5bb566c57

/-- The certified block outputs of tile 275, precomputed (`precomputed%`). -/
def evenTile275 : ℕ := precomputed% 4016 0xe052b0b103f0726c
  computed_nat% (tileCert 19 6 3840 evenNodeRowE (evenGroup 64)
    (tileInput evenGroup 64 9 evenTile275Idx))

/-- The stored even tile `275` equals `tileCert` for row group `64`. Its column list
`evenTile275Idx` has length `9` in `7`-bit slots; the stride is `19`, the halving
depth `6` and the block width `3840` bits. -/
theorem evenTile275_eq : evenTile275 = tileCert 19 6 3840 evenNodeRowE (evenGroup 64)
    (tileInput evenGroup 64 9 evenTile275Idx) := by
  cega [fast]

/-- The column group indices of tile 276, in slots of `7` bits. -/
def evenTile276Idx : ℕ :=
  0x274c95223448501f3c74e1b3464c172c54a13

/-- The certified block outputs of tile 276, precomputed (`precomputed%`). -/
def evenTile276 : ℕ := precomputed% 44136 0xc9107e19b82e8574
  computed_nat% (tileCert 18 9 17472 evenNodeRowE (evenGroup 65)
    (tileInput evenGroup 65 21 evenTile276Idx))

/-- The stored even tile `276` equals `tileCert` for row group `65`. Its column list
`evenTile276Idx` has length `21` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `17472` bits. -/
theorem evenTile276_eq : evenTile276 = tileCert 18 9 17472 evenNodeRowE (evenGroup 65)
    (tileInput evenGroup 65 21 evenTile276Idx) := by
  cega [fast]

/-- The column group indices of tile 277, in slots of `7` bits. -/
def evenTile277Idx : ℕ :=
  0xdb96ed59b15eb55a94e951a13e74d992e549911e345890e1415eb96ac56a94a8
    + 0x17ef5 * 2 ^ 256

/-- The certified block outputs of tile 277, precomputed (`precomputed%`). -/
def evenTile277 : ℕ := precomputed% 88632 0x8ce9d67ad009fdef
  computed_nat% (tileCert 18 9 18624 evenNodeRowE (evenGroup 65)
    (tileInput evenGroup 65 39 evenTile277Idx))

/-- The stored even tile `277` equals `tileCert` for row group `65`. Its column list
`evenTile277Idx` has length `39` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile277_eq : evenTile277 = tileCert 18 9 18624 evenNodeRowE (evenGroup 65)
    (tileInput evenGroup 65 39 evenTile277Idx) := by
  cega [fast]

/-- The column group indices of tile 278, in slots of `7` bits. -/
def evenTile278Idx : ℕ :=
  0x274c95223448501f3c74e1b3464c172c54a13

/-- The certified block outputs of tile 278, precomputed (`precomputed%`). -/
def evenTile278 : ℕ := precomputed% 44136 0x5868d1be280e7dd7
  computed_nat% (tileCert 18 9 17472 evenNodeRowE (evenGroup 66)
    (tileInput evenGroup 66 21 evenTile278Idx))

/-- The stored even tile `278` equals `tileCert` for row group `66`. Its column list
`evenTile278Idx` has length `21` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `17472` bits. -/
theorem evenTile278_eq : evenTile278 = tileCert 18 9 17472 evenNodeRowE (evenGroup 66)
    (tileInput evenGroup 66 21 evenTile278Idx) := by
  cega [fast]

/-- The column group indices of tile 279, in slots of `7` bits. -/
def evenTile279Idx : ℕ :=
  0xebb72ddab362bd6ab529d2a3427ce9b325ca93223c68b121c25eb96ac56a94a8
    + 0x2fd * 2 ^ 256

/-- The certified block outputs of tile 279, precomputed (`precomputed%`). -/
def evenTile279 : ℕ := precomputed% 86304 0x5d72121a5b5a63d3
  computed_nat% (tileCert 18 9 18624 evenNodeRowE (evenGroup 66)
    (tileInput evenGroup 66 38 evenTile279Idx))

/-- The stored even tile `279` equals `tileCert` for row group `66`. Its column list
`evenTile279Idx` has length `38` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile279_eq : evenTile279 = tileCert 18 9 18624 evenNodeRowE (evenGroup 66)
    (tileInput evenGroup 66 38 evenTile279Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
