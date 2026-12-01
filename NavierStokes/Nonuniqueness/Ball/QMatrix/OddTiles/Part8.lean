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
# Tiles 91 to 102 of the odd compensation pairing

The blocks of row groups 9 to 11 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 91, in slots of `7` bits. -/
def oddTile91Idx : ℕ :=
  0x12a4c88f1a2c4870a0c07ef9ebc

/-- The certified block outputs of tile 91, precomputed (`precomputed%`). -/
def oddTile91 : ℕ := precomputed% 58360 0x0713ccc82c626377
  computed_nat% (tileCert 25 9 32192 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 15 oddTile91Idx))

/-- The stored odd tile `91` equals `tileCert` for row group `9`. Its column list
`oddTile91Idx` has length `15` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `32192` bits. -/
theorem oddTile91_eq : oddTile91 = tileCert 25 9 32192 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 15 oddTile91Idx) := by
  cega [fast]

/-- The column group indices of tile 92, in slots of `7` bits. -/
def oddTile92Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f9d3664b

/-- The certified block outputs of tile 92, precomputed (`precomputed%`). -/
def oddTile92 : ℕ := precomputed% 34880 0xf175a90fb9a6b9fd
  computed_nat% (tileCert 25 8 14592 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 20 oddTile92Idx))

/-- The stored odd tile `92` equals `tileCert` for row group `9`. Its column list
`oddTile92Idx` has length `20` in `7`-bit slots; the stride is `25`, the halving
depth `8` and the block width `14592` bits. -/
theorem oddTile92_eq : oddTile92 = tileCert 25 8 14592 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 20 oddTile92Idx) := by
  cega [fast]

/-- The column group indices of tile 93, in slots of `7` bits. -/
def oddTile93Idx : ℕ :=
  0x78e1a3058a

/-- The certified block outputs of tile 93, precomputed (`precomputed%`). -/
def oddTile93 : ℕ := precomputed% 26744 0x30af88f7bfa92f2a
  computed_nat% (tileCert 25 10 36992 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 6 oddTile93Idx))

/-- The stored odd tile `93` equals `tileCert` for row group `10`. Its column list
`oddTile93Idx` has length `6` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem oddTile93_eq : oddTile93 = tileCert 25 10 36992 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 6 oddTile93Idx) := by
  cega [fast]

/-- The column group indices of tile 94, in slots of `7` bits. -/
def oddTile94Idx : ℕ :=
  0x58a942648890

/-- The certified block outputs of tile 94, precomputed (`precomputed%`). -/
def oddTile94 : ℕ := precomputed% 24368 0xaea81298ba5dde81
  computed_nat% (tileCert 25 9 28992 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 7 oddTile94Idx))

/-- The stored odd tile `94` equals `tileCert` for row group `10`. Its column list
`oddTile94Idx` has length `7` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `28992` bits. -/
theorem oddTile94_eq : oddTile94 = tileCert 25 9 28992 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 7 oddTile94Idx) := by
  cega [fast]

/-- The column group indices of tile 95, in slots of `7` bits. -/
def oddTile95Idx : ℕ :=
  0x1f3c74e1b3464c17

/-- The certified block outputs of tile 95, precomputed (`precomputed%`). -/
def oddTile95 : ℕ := precomputed% 20816 0x5c612578b42efc13
  computed_nat% (tileCert 25 9 19392 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 9 oddTile95Idx))

/-- The stored odd tile `95` equals `tileCert` for row group `10`. Its column list
`oddTile95Idx` has length `9` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `19392` bits. -/
theorem oddTile95_eq : oddTile95 = tileCert 25 9 19392 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 9 oddTile95Idx) := by
  cega [fast]

/-- The column group indices of tile 96, in slots of `7` bits. -/
def oddTile96Idx : ℕ :=
  0xa94a84e992a446890a0

/-- The certified block outputs of tile 96, precomputed (`precomputed%`). -/
def oddTile96 : ℕ := precomputed% 14664 0x4345adac9b71182a
  computed_nat% (tileCert 25 8 11392 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 11 oddTile96Idx))

/-- The stored odd tile `96` equals `tileCert` for row group `10`. Its column list
`oddTile96Idx` has length `11` in `7`-bit slots; the stride is `25`, the halving
depth `8` and the block width `11392` bits. -/
theorem oddTile96_eq : oddTile96 = tileCert 25 8 11392 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 11 oddTile96Idx) := by
  cega [fast]

/-- The column group indices of tile 97, in slots of `7` bits. -/
def oddTile97Idx : ℕ :=
  0x3f7cf5e3b74e5c2f5cb562b

/-- The certified block outputs of tile 97, precomputed (`precomputed%`). -/
def oddTile97 : ℕ := precomputed% 59112 0xbcfd594f63463f44
  computed_nat% (tileCert 25 10 36992 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 13 oddTile97Idx))

/-- The stored odd tile `97` equals `tileCert` for row group `10`. Its column list
`oddTile97Idx` has length `13` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem oddTile97_eq : oddTile97 = tileCert 25 10 36992 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 13 oddTile97Idx) := by
  cega [fast]

/-- The column group indices of tile 98, in slots of `7` bits. -/
def oddTile98Idx : ℕ :=
  0x509f3a6cc972a4c88f1a2c4870a0c0

/-- The certified block outputs of tile 98, precomputed (`precomputed%`). -/
def oddTile98 : ℕ := precomputed% 56008 0x5a5550431c6c1745
  computed_nat% (tileCert 25 9 27392 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 17 oddTile98Idx))

/-- The stored odd tile `98` equals `tileCert` for row group `10`. Its column list
`oddTile98Idx` has length `17` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `27392` bits. -/
theorem oddTile98_eq : oddTile98 = tileCert 25 9 27392 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 17 oddTile98Idx) := by
  cega [fast]

/-- The column group indices of tile 99, in slots of `7` bits. -/
def oddTile99Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 99, precomputed (`precomputed%`). -/
def oddTile99 : ℕ := precomputed% 16136 0x5dcbea63d1129484
  computed_nat% (tileCert 25 8 9792 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 14 oddTile99Idx))

/-- The stored odd tile `99` equals `tileCert` for row group `10`. Its column list
`oddTile99Idx` has length `14` in `7`-bit slots; the stride is `25`, the halving
depth `8` and the block width `9792` bits. -/
theorem oddTile99_eq : oddTile99 = tileCert 25 8 9792 oddNodeRowE (oddGroup 10)
    (tileInput oddGroup 10 14 oddTile99Idx) := by
  cega [fast]

/-- The column group indices of tile 100, in slots of `7` bits. -/
def oddTile100Idx : ℕ :=
  0x80f1c3460b

/-- The certified block outputs of tile 100, precomputed (`precomputed%`). -/
def oddTile100 : ℕ := precomputed% 24720 0x2cc74c2bb817f922
  computed_nat% (tileCert 24 10 33984 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 6 oddTile100Idx))

/-- The stored odd tile `100` equals `tileCert` for row group `11`. Its column list
`oddTile100Idx` has length `6` in `7`-bit slots; the stride is `24`, the halving
depth `10` and the block width `33984` bits. -/
theorem oddTile100_eq : oddTile100 = tileCert 24 10 33984 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 6 oddTile100Idx) := by
  cega [fast]

/-- The column group indices of tile 101, in slots of `7` bits. -/
def oddTile101Idx : ℕ :=
  0x5cb15284c911

/-- The certified block outputs of tile 101, precomputed (`precomputed%`). -/
def oddTile101 : ℕ := precomputed% 22056 0xeaa1d2a58afe8bb6
  computed_nat% (tileCert 24 9 26304 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 7 oddTile101Idx))

/-- The stored odd tile `101` equals `tileCert` for row group `11`. Its column list
`oddTile101Idx` has length `7` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `26304` bits. -/
theorem oddTile101_eq : oddTile101 = tileCert 24 9 26304 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 7 oddTile101Idx) := by
  cega [fast]

/-- The column group indices of tile 102, in slots of `7` bits. -/
def oddTile102Idx : ℕ :=
  0x203e78e9c3668c98

/-- The certified block outputs of tile 102, precomputed (`precomputed%`). -/
def oddTile102 : ℕ := precomputed% 19992 0x837d8bbb0d1643dc
  computed_nat% (tileCert 24 9 18624 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 9 oddTile102Idx))

/-- The stored odd tile `102` equals `tileCert` for row group `11`. Its column list
`oddTile102Idx` has length `9` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `18624` bits. -/
theorem oddTile102_eq : oddTile102 = tileCert 24 9 18624 oddNodeRowE (oddGroup 11)
    (tileInput oddGroup 11 9 oddTile102Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
