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
# Tiles 226 to 233 of the odd compensation pairing

The blocks of row groups 50 to 52 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 226, in slots of `7` bits. -/
def oddTile226Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549

/-- The certified block outputs of tile 226, precomputed (`precomputed%`). -/
def oddTile226 : ℕ := precomputed% 52856 0xecf530c97a47b135
  computed_nat% (tileCert 31 9 20032 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 22 oddTile226Idx))

/-- The stored odd tile `226` equals `tileCert` for row group `50`. Its column list
`oddTile226Idx` has length `22` in `7`-bit slots; the stride is `31`, the halving
depth `9` and the block width `20032` bits. -/
theorem oddTile226_eq : oddTile226 = tileCert 31 9 20032 oddNodeRowE (oddGroup 50)
    (tileInput oddGroup 50 22 oddTile226Idx) := by
  cega [fast]

/-- The column group indices of tile 227, in slots of `7` bits. -/
def oddTile227Idx : ℕ :=
  0x3c70d182c509101c305

/-- The certified block outputs of tile 227, precomputed (`precomputed%`). -/
def oddTile227 : ℕ := precomputed% 69384 0x2eb8c0356f7aa4b5
  computed_nat% (tileCert 30 10 52032 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 11 oddTile227Idx))

/-- The stored odd tile `227` equals `tileCert` for row group `51`. Its column list
`oddTile227Idx` has length `11` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `52032` bits. -/
theorem oddTile227_eq : oddTile227 = tileCert 30 10 52032 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 11 oddTile227Idx) := by
  cega [fast]

/-- The column group indices of tile 228, in slots of `7` bits. -/
def oddTile228Idx : ℕ :=
  0x78e9c3668c982e58a942648890

/-- The certified block outputs of tile 228, precomputed (`precomputed%`). -/
def oddTile228 : ℕ := precomputed% 62760 0xd3190cde919cf7df
  computed_nat% (tileCert 30 10 34752 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 15 oddTile228Idx))

/-- The stored odd tile `228` equals `tileCert` for row group `51`. Its column list
`oddTile228Idx` has length `15` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `34752` bits. -/
theorem oddTile228_eq : oddTile228 = tileCert 30 10 34752 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 15 oddTile228Idx) := by
  cega [fast]

/-- The column group indices of tile 229, in slots of `7` bits. -/
def oddTile229Idx : ℕ :=
  0x1bb66ad19af5cb562b54a54274c95223448501f

/-- The certified block outputs of tile 229, precomputed (`precomputed%`). -/
def oddTile229 : ℕ := precomputed% 147408 0x0c4c5fe9613ca2d7
  computed_nat% (tileCert 30 10 53952 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 22 oddTile229Idx))

/-- The stored odd tile `229` equals `tileCert` for row group `51`. Its column list
`oddTile229Idx` has length `22` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `53952` bits. -/
theorem oddTile229_eq : oddTile229 = tileCert 30 10 53952 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 22 oddTile229Idx) := by
  cega [fast]

/-- The column group indices of tile 230, in slots of `7` bits. -/
def oddTile230Idx : ℕ :=
  0x2ad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb8

/-- The certified block outputs of tile 230, precomputed (`precomputed%`). -/
def oddTile230 : ℕ := precomputed% 161760 0xbeb2f07869bacc4c
  computed_nat% (tileCert 30 10 44352 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 30 oddTile230Idx))

/-- The stored odd tile `230` equals `tileCert` for row group `51`. Its column list
`oddTile230Idx` has length `30` in `7`-bit slots; the stride is `30`, the halving
depth `10` and the block width `44352` bits. -/
theorem oddTile230_eq : oddTile230 = tileCert 30 10 44352 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 30 oddTile230Idx) := by
  cega [fast]

/-- The column group indices of tile 231, in slots of `7` bits. -/
def oddTile231Idx : ℕ :=
  0x5ebb72ddab362bd6

/-- The certified block outputs of tile 231, precomputed (`precomputed%`). -/
def oddTile231 : ℕ := precomputed% 6216 0x33754f20848af67d
  computed_nat% (tileCert 30 7 5952 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 9 oddTile231Idx))

/-- The stored odd tile `231` equals `tileCert` for row group `51`. Its column list
`oddTile231Idx` has length `9` in `7`-bit slots; the stride is `30`, the halving
depth `7` and the block width `5952` bits. -/
theorem oddTile231_eq : oddTile231 = tileCert 30 7 5952 oddNodeRowE (oddGroup 51)
    (tileInput oddGroup 51 9 oddTile231Idx) := by
  cega [fast]

/-- The column group indices of tile 232, in slots of `7` bits. -/
def oddTile232Idx : ℕ :=
  0x4078e1a3058a1220386

/-- The certified block outputs of tile 232, precomputed (`precomputed%`). -/
def oddTile232 : ℕ := precomputed% 64760 0x9f5bbd3e7e5253f2
  computed_nat% (tileCert 29 10 48448 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 11 oddTile232Idx))

/-- The stored odd tile `232` equals `tileCert` for row group `52`. Its column list
`oddTile232Idx` has length `11` in `7`-bit slots; the stride is `29`, the halving
depth `10` and the block width `48448` bits. -/
theorem oddTile232_eq : oddTile232 = tileCert 29 10 48448 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 11 oddTile232Idx) := by
  cega [fast]

/-- The column group indices of tile 233, in slots of `7` bits. -/
def oddTile233Idx : ℕ :=
  0x7cf1d386cd19305cb15284c911

/-- The certified block outputs of tile 233, precomputed (`precomputed%`). -/
def oddTile233 : ℕ := precomputed% 57200 0x66bcc0e1f40a5131
  computed_nat% (tileCert 29 9 31744 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 15 oddTile233Idx))

/-- The stored odd tile `233` equals `tileCert` for row group `52`. Its column list
`oddTile233Idx` has length `15` in `7`-bit slots; the stride is `29`, the halving
depth `9` and the block width `31744` bits. -/
theorem oddTile233_eq : oddTile233 = tileCert 29 9 31744 oddNodeRowE (oddGroup 52)
    (tileInput oddGroup 52 15 oddTile233Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
