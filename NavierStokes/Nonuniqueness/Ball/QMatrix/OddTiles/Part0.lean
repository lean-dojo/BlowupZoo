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
# Tiles 0 to 10 of the odd compensation pairing

The blocks of row group 0 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 0, in slots of `7` bits. -/
def oddTile0Idx : ℕ :=
  0x608080

/-- The certified block outputs of tile 0, precomputed (`precomputed%`). -/
def oddTile0 : ℕ := precomputed% 34096 0xcd8f5a7dd534ca89
  computed_nat% (tileCert 34 11 69824 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 4 oddTile0Idx))

/-- The stored odd tile `0` equals `tileCert` for row group `0`. Its column list
`oddTile0Idx` has length `4` in `7`-bit slots; the stride is `34`, the halving
depth `11` and the block width `69824` bits. -/
theorem oddTile0_eq : oddTile0 = tileCert 34 11 69824 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 4 oddTile0Idx) := by
  cega [fast]

/-- The column group indices of tile 1, in slots of `7` bits. -/
def oddTile1Idx : ℕ :=
  0xe18284

/-- The certified block outputs of tile 1, precomputed (`precomputed%`). -/
def oddTile1 : ℕ := precomputed% 29744 0xf5f72e7eb124a3ce
  computed_nat% (tileCert 34 10 61120 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 4 oddTile1Idx))

/-- The stored odd tile `1` equals `tileCert` for row group `0`. Its column list
`oddTile1Idx` has length `4` in `7`-bit slots; the stride is `34`, the halving
depth `10` and the block width `61120` bits. -/
theorem oddTile1_eq : oddTile1 = tileCert 34 10 61120 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 4 oddTile1Idx) := by
  cega [fast]

/-- The column group indices of tile 2, in slots of `7` bits. -/
def oddTile2Idx : ℕ :=
  0xc1628488

/-- The certified block outputs of tile 2, precomputed (`precomputed%`). -/
def oddTile2 : ℕ := precomputed% 31944 0xd09cd26b986861b1
  computed_nat% (tileCert 34 10 52416 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 5 oddTile2Idx))

/-- The stored odd tile `2` equals `tileCert` for row group `0`. Its column list
`oddTile2Idx` has length `5` in `7`-bit slots; the stride is `34`, the halving
depth `10` and the block width `52416` bits. -/
theorem oddTile2_eq : oddTile2 = tileCert 34 10 52416 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 5 oddTile2Idx) := by
  cega [fast]

/-- The column group indices of tile 3, in slots of `7` bits. -/
def oddTile3Idx : ℕ :=
  0x11203c70d

/-- The certified block outputs of tile 3, precomputed (`precomputed%`). -/
def oddTile3 : ℕ := precomputed% 26504 0x232d14e8e6f5d763
  computed_nat% (tileCert 34 10 43712 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 5 oddTile3Idx))

/-- The stored odd tile `3` equals `tileCert` for row group `0`. Its column list
`oddTile3Idx` has length `5` in `7`-bit slots; the stride is `34`, the halving
depth `10` and the block width `43712` bits. -/
theorem oddTile3_eq : oddTile3 = tileCert 34 10 43712 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 5 oddTile3Idx) := by
  cega [fast]

/-- The column group indices of tile 4, in slots of `7` bits. -/
def oddTile4Idx : ℕ :=
  0xb962a50992

/-- The certified block outputs of tile 4, precomputed (`precomputed%`). -/
def oddTile4 : ℕ := precomputed% 25168 0x20f333cae59c4fc4
  computed_nat% (tileCert 34 10 35008 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 6 oddTile4Idx))

/-- The stored odd tile `4` equals `tileCert` for row group `0`. Its column list
`oddTile4Idx` has length `6` in `7`-bit slots; the stride is `34`, the halving
depth `10` and the block width `35008` bits. -/
theorem oddTile4_eq : oddTile4 = tileCert 34 10 35008 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 6 oddTile4Idx) := by
  cega [fast]

/-- The column group indices of tile 5, in slots of `7` bits. -/
def oddTile5Idx : ℕ :=
  0x3e78e9c3668c98

/-- The certified block outputs of tile 5, precomputed (`precomputed%`). -/
def oddTile5 : ℕ := precomputed% 24944 0x2fa4340865b446e9
  computed_nat% (tileCert 34 9 26304 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 8 oddTile5Idx))

/-- The stored odd tile `5` equals `tileCert` for row group `0`. Its column list
`oddTile5Idx` has length `8` in `7`-bit slots; the stride is `34`, the halving
depth `9` and the block width `26304` bits. -/
theorem oddTile5_eq : oddTile5 = tileCert 34 9 26304 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 8 oddTile5Idx) := by
  cega [fast]

/-- The column group indices of tile 6, in slots of `7` bits. -/
def oddTile6Idx : ℕ :=
  0x14a84e992a446890a0

/-- The certified block outputs of tile 6, precomputed (`precomputed%`). -/
def oddTile6 : ℕ := precomputed% 17920 0x0bf1df73fcaf4673
  computed_nat% (tileCert 34 8 15424 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 10 oddTile6Idx))

/-- The stored odd tile `6` equals `tileCert` for row group `0`. Its column list
`oddTile6Idx` has length `10` in `7`-bit slots; the stride is `34`, the halving
depth `8` and the block width `15424` bits. -/
theorem oddTile6_eq : oddTile6 = tileCert 34 8 15424 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 10 oddTile6Idx) := by
  cega [fast]

/-- The column group indices of tile 7, in slots of `7` bits. -/
def oddTile7Idx : ℕ :=
  0x19b262c17ae5ab15aa

/-- The certified block outputs of tile 7, precomputed (`precomputed%`). -/
def oddTile7 : ℕ := precomputed% 83744 0x7459959b6bb4ffa3
  computed_nat% (tileCert 34 11 67648 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 10 oddTile7Idx))

/-- The stored odd tile `7` equals `tileCert` for row group `0`. Its column list
`oddTile7Idx` has length `10` in `7`-bit slots; the stride is `34`, the halving
depth `11` and the block width `67648` bits. -/
theorem oddTile7_eq : oddTile7 = tileCert 34 11 67648 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 10 oddTile7Idx) := by
  cega [fast]

/-- The column group indices of tile 8, in slots of `7` bits. -/
def oddTile8Idx : ℕ :=
  0x1ebc76e9cb86ed9ab4

/-- The certified block outputs of tile 8, precomputed (`precomputed%`). -/
def oddTile8 : ℕ := precomputed% 71504 0x7fa51348fe21d38a
  computed_nat% (tileCert 34 10 58944 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 10 oddTile8Idx))

/-- The stored odd tile `8` equals `tileCert` for row group `0`. Its column list
`oddTile8Idx` has length `10` in `7`-bit slots; the stride is `34`, the halving
depth `10` and the block width `58944` bits. -/
theorem oddTile8_eq : oddTile8 = tileCert 34 10 58944 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 10 oddTile8Idx) := by
  cega [fast]

/-- The column group indices of tile 9, in slots of `7` bits. -/
def oddTile9Idx : ℕ :=
  0x4a93223c68b121c28301fbe

/-- The certified block outputs of tile 9, precomputed (`precomputed%`). -/
def oddTile9 : ℕ := precomputed% 61784 0xd83bd8f86c60f9fc
  computed_nat% (tileCert 34 10 39360 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 13 oddTile9Idx))

/-- The stored odd tile `9` equals `tileCert` for row group `0`. Its column list
`oddTile9Idx` has length `13` in `7`-bit slots; the stride is `34`, the halving
depth `10` and the block width `39360` bits. -/
theorem oddTile9_eq : oddTile9 = tileCert 34 10 39360 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 13 oddTile9Idx) := by
  cega [fast]

/-- The column group indices of tile 10, in slots of `7` bits. -/
def oddTile10Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f9d3664b

/-- The certified block outputs of tile 10, precomputed (`precomputed%`). -/
def oddTile10 : ℕ := precomputed% 47264 0xebf7b3512db7df91
  computed_nat% (tileCert 34 9 19776 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 20 oddTile10Idx))

/-- The stored odd tile `10` equals `tileCert` for row group `0`. Its column list
`oddTile10Idx` has length `20` in `7`-bit slots; the stride is `34`, the halving
depth `9` and the block width `19776` bits. -/
theorem oddTile10_eq : oddTile10 = tileCert 34 9 19776 oddNodeRowE (oddGroup 0)
    (tileInput oddGroup 0 20 oddTile10Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
