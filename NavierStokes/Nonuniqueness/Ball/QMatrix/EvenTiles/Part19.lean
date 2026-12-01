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
# Tiles 225 to 233 of the even compensation pairing

The blocks of row groups 51 to 52 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 225, in slots of `7` bits. -/
def evenTile225Idx : ℕ :=
  0x78e9c3668c982e58a942648890

/-- The certified block outputs of tile 225, precomputed (`precomputed%`). -/
def evenTile225 : ℕ := precomputed% 59400 0x4460b0c1e12ac1e3
  computed_nat% (tileCert 30 9 32832 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 15 evenTile225Idx))

/-- The stored even tile `225` equals `tileCert` for row group `51`. Its column list
`evenTile225Idx` has length `15` in `7`-bit slots; the stride is `30`, the halving
depth `9` and the block width `32832` bits. -/
theorem evenTile225_eq : evenTile225 = tileCert 30 9 32832 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 15 evenTile225Idx) := by
  cega [fast]

/-- The column group indices of tile 226, in slots of `7` bits. -/
def evenTile226Idx : ℕ :=
  0x1bb66ad19af5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 226, precomputed (`precomputed%`). -/
def evenTile226 : ℕ := precomputed% 147648 0x4c2b798b12f10491
  computed_nat% (tileCert 30 10 53952 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 22 evenTile226Idx))

/-- The stored even tile `226` equals `tileCert` for row group `51`. Its column list
`evenTile226Idx` has length `22` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem evenTile226_eq : evenTile226 = tileCert 30 10 53952 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 22 evenTile226Idx) := by
  cega [fast]

/-- The column group indices of tile 227, in slots of `7` bits. -/
def evenTile227Idx : ℕ :=
  0x54a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb8

/-- The certified block outputs of tile 227, precomputed (`precomputed%`). -/
def evenTile227 : ℕ := precomputed% 162936 0xa59fda0a5ab84133
  computed_nat% (tileCert 30 10 46272 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 29 evenTile227Idx))

/-- The stored even tile `227` equals `tileCert` for row group `51`. Its column list
`evenTile227Idx` has length `29` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `46272` bits. -/
theorem evenTile227_eq : evenTile227 = tileCert 30 10 46272 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 29 evenTile227Idx) := by
  cega [fast]

/-- The column group indices of tile 228, in slots of `7` bits. -/
def evenTile228Idx : ℕ :=
  0x17ef5db96ed59b15eb55

/-- The certified block outputs of tile 228, precomputed (`precomputed%`). -/
def evenTile228 : ℕ := precomputed% 10104 0x00df720539672392
  computed_nat% (tileCert 30 7 7872 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 11 evenTile228Idx))

/-- The stored even tile `228` equals `tileCert` for row group `51`. Its column list
`evenTile228Idx` has length `11` in `7`-bit slots; the stride is `30`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile228_eq : evenTile228 = tileCert 30 7 7872 evenNodeRowE (evenGroup 51)
    (tileInput evenGroup 51 11 evenTile228Idx) := by
  cega [fast]

/-- The column group indices of tile 229, in slots of `7` bits. -/
def evenTile229Idx : ℕ :=
  0x4078e1a3058a1220386

/-- The certified block outputs of tile 229, precomputed (`precomputed%`). -/
def evenTile229 : ℕ := precomputed% 64528 0x5a28d6cc3f22dac0
  computed_nat% (tileCert 29 10 48448 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 11 evenTile229Idx))

/-- The stored even tile `229` equals `tileCert` for row group `52`. Its column list
`evenTile229Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `48448` bits. -/
theorem evenTile229_eq : evenTile229 = tileCert 29 10 48448 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 11 evenTile229Idx) := by
  cega [fast]

/-- The column group indices of tile 230, in slots of `7` bits. -/
def evenTile230Idx : ℕ :=
  0x407cf1d386cd19305cb15284c911

/-- The certified block outputs of tile 230, precomputed (`precomputed%`). -/
def evenTile230 : ℕ := precomputed% 57456 0xe27737584aa1f371
  computed_nat% (tileCert 29 9 29888 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 16 evenTile230Idx))

/-- The stored even tile `230` equals `tileCert` for row group `52`. Its column list
`evenTile230Idx` has length `16` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `29888` bits. -/
theorem evenTile230_eq : evenTile230 = tileCert 29 9 29888 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 16 evenTile230Idx) := by
  cega [fast]

/-- The column group indices of tile 231, in slots of `7` bits. -/
def evenTile231Idx : ℕ :=
  0x1d3970ddb3568bd72d58ad529509d325488d121

/-- The certified block outputs of tile 231, precomputed (`precomputed%`). -/
def evenTile231 : ℕ := precomputed% 137176 0x2efc7d4b9376614d
  computed_nat% (tileCert 29 10 50304 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 22 evenTile231Idx))

/-- The stored even tile `231` equals `tileCert` for row group `52`. Its column list
`evenTile231Idx` has length `22` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `50304` bits. -/
theorem evenTile231_eq : evenTile231 = tileCert 29 10 50304 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 22 evenTile231Idx) := by
  cega [fast]

/-- The column group indices of tile 232, in slots of `7` bits. -/
def evenTile232Idx : ℕ :=
  0x2e5bb566c57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b

/-- The certified block outputs of tile 232, precomputed (`precomputed%`). -/
def evenTile232 : ℕ := precomputed% 161824 0x7cd26588e6103626
  computed_nat% (tileCert 29 10 39168 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 34 evenTile232Idx))

/-- The stored even tile `232` equals `tileCert` for row group `52`. Its column list
`evenTile232Idx` has length `34` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `39168` bits. -/
theorem evenTile232_eq : evenTile232 = tileCert 29 10 39168 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 34 evenTile232Idx) := by
  cega [fast]

/-- The column group indices of tile 233, in slots of `7` bits. -/
def evenTile233Idx : ℕ :=
  0x17ef5d

/-- The certified block outputs of tile 233, precomputed (`precomputed%`). -/
def evenTile233 : ℕ := precomputed% 768 0x0f21020d1bd3fe57
  computed_nat% (tileCert 29 5 2048 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 3 evenTile233Idx))

/-- The stored even tile `233` equals `tileCert` for row group `52`. Its column list
`evenTile233Idx` has length `3` in `7`-bit slots; the stride is `29`, the halving
depth `5` and the block width `2048` bits. -/
theorem evenTile233_eq : evenTile233 = tileCert 29 5 2048 evenNodeRowE (evenGroup 52)
    (tileInput evenGroup 52 3 evenTile233Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
