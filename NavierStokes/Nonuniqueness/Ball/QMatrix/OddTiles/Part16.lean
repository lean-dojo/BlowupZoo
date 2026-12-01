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
# Tiles 192 to 211 of the odd compensation pairing

The blocks of row groups 33 to 47 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 192, in slots of `7` bits. -/
def oddTile192Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54682f

/-- The certified block outputs of tile 192, precomputed (`precomputed%`). -/
def oddTile192 : ℕ := precomputed% 6208 0x48fe2484dbd81c09
  computed_nat% (tileCert 8 6 3264 oddNodeRowE (oddGroup 33)
    (tileInput oddGroup 33 16 oddTile192Idx))

/-- The stored odd tile `192` equals `tileCert` for row group `33`. Its column list
`oddTile192Idx` has length `16` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile192_eq : oddTile192 = tileCert 8 6 3264 oddNodeRowE (oddGroup 33)
    (tileInput oddGroup 33 16 oddTile192Idx) := by
  cega [fast]

/-- The column group indices of tile 193, in slots of `7` bits. -/
def oddTile193Idx : ℕ :=
  0x17ae5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 193, precomputed (`precomputed%`). -/
def oddTile193 : ℕ := precomputed% 5392 0x8ab9d6ef7388e9f0
  computed_nat% (tileCert 8 6 3264 oddNodeRowE (oddGroup 34)
    (tileInput oddGroup 34 14 oddTile193Idx))

/-- The stored odd tile `193` equals `tileCert` for row group `34`. Its column list
`oddTile193Idx` has length `14` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile193_eq : oddTile193 = tileCert 8 6 3264 oddNodeRowE (oddGroup 34)
    (tileInput oddGroup 34 14 oddTile193Idx) := by
  cega [fast]

/-- The column group indices of tile 194, in slots of `7` bits. -/
def oddTile194Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d0

/-- The certified block outputs of tile 194, precomputed (`precomputed%`). -/
def oddTile194 : ℕ := precomputed% 5800 0x544133940650d832
  computed_nat% (tileCert 8 6 3264 oddNodeRowE (oddGroup 34)
    (tileInput oddGroup 34 15 oddTile194Idx))

/-- The stored odd tile `194` equals `tileCert` for row group `34`. Its column list
`oddTile194Idx` has length `15` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile194_eq : oddTile194 = tileCert 8 6 3264 oddNodeRowE (oddGroup 34)
    (tileInput oddGroup 34 15 oddTile194Idx) := by
  cega [fast]

/-- The column group indices of tile 195, in slots of `7` bits. -/
def oddTile195Idx : ℕ :=
  0x14e92f5cb562b54a54274c95223

/-- The certified block outputs of tile 195, precomputed (`precomputed%`). -/
def oddTile195 : ℕ := precomputed% 4560 0xb1ad129c1a5c04cc
  computed_nat% (tileCert 7 6 2432 oddNodeRowE (oddGroup 35)
    (tileInput oddGroup 35 15 oddTile195Idx))

/-- The stored odd tile `195` equals `tileCert` for row group `35`. Its column list
`oddTile195Idx` has length `15` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem oddTile195_eq : oddTile195 = tileCert 7 6 2432 oddNodeRowE (oddGroup 35)
    (tileInput oddGroup 35 15 oddTile195Idx) := by
  cega [fast]

/-- The column group indices of tile 196, in slots of `7` bits. -/
def oddTile196Idx : ℕ :=
  0x17aedcb76acd8af5aad4

/-- The certified block outputs of tile 196, precomputed (`precomputed%`). -/
def oddTile196 : ℕ := precomputed% 2560 0xddb303d87c564c3f
  computed_nat% (tileCert 7 5 1984 oddNodeRowE (oddGroup 35)
    (tileInput oddGroup 35 11 oddTile196Idx))

/-- The stored odd tile `196` equals `tileCert` for row group `35`. Its column list
`oddTile196Idx` has length `11` in `7`-bit slots; the stride is `7`, the halving
depth `5` and the block width `1984` bits. -/
theorem oddTile196_eq : oddTile196 = tileCert 7 5 1984 oddNodeRowE (oddGroup 35)
    (tileInput oddGroup 35 11 oddTile196Idx) := by
  cega [fast]

/-- The column group indices of tile 197, in slots of `7` bits. -/
def oddTile197Idx : ℕ :=
  0xab529d25eb96ac56a94a84e992a4

/-- The certified block outputs of tile 197, precomputed (`precomputed%`). -/
def oddTile197 : ℕ := precomputed% 4808 0x23d82ba753979cf7
  computed_nat% (tileCert 7 6 2432 oddNodeRowE (oddGroup 36)
    (tileInput oddGroup 36 16 oddTile197Idx))

/-- The stored odd tile `197` equals `tileCert` for row group `36`. Its column list
`oddTile197Idx` has length `16` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem oddTile197_eq : oddTile197 = tileCert 7 6 2432 oddNodeRowE (oddGroup 36)
    (tileInput oddGroup 36 16 oddTile197Idx) := by
  cega [fast]

/-- The column group indices of tile 198, in slots of `7` bits. -/
def oddTile198Idx : ℕ :=
  0x5ebb72ddab362bd6

/-- The certified block outputs of tile 198, precomputed (`precomputed%`). -/
def oddTile198 : ℕ := precomputed% 1616 0xffb4feed738b225d
  computed_nat% (tileCert 7 5 1536 oddNodeRowE (oddGroup 36)
    (tileInput oddGroup 36 9 oddTile198Idx))

/-- The stored odd tile `198` equals `tileCert` for row group `36`. Its column list
`oddTile198Idx` has length `9` in `7`-bit slots; the stride is `7`, the halving
depth `5` and the block width `1536` bits. -/
theorem oddTile198_eq : oddTile198 = tileCert 7 5 1536 oddNodeRowE (oddGroup 36)
    (tileInput oddGroup 36 9 oddTile198Idx) := by
  cega [fast]

/-- The column group indices of tile 199, in slots of `7` bits. -/
def oddTile199Idx : ℕ :=
  0x59b15eb55a8bd72d58ad529509d325

/-- The certified block outputs of tile 199, precomputed (`precomputed%`). -/
def oddTile199 : ℕ := precomputed% 3576 0x213c0fcc982eaf0f
  computed_nat% (tileCert 6 5 1728 oddNodeRowE (oddGroup 37)
    (tileInput oddGroup 37 17 oddTile199Idx))

/-- The stored odd tile `199` equals `tileCert` for row group `37`. Its column list
`oddTile199Idx` has length `17` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem oddTile199_eq : oddTile199 = tileCert 6 5 1728 oddNodeRowE (oddGroup 37)
    (tileInput oddGroup 37 17 oddTile199Idx) := by
  cega [fast]

/-- The column group indices of tile 200, in slots of `7` bits. -/
def oddTile200Idx : ℕ :=
  0x5ebb72dda

/-- The certified block outputs of tile 200, precomputed (`precomputed%`). -/
def oddTile200 : ℕ := precomputed% 552 0x7c22fb9122a8af3d
  computed_nat% (tileCert 6 4 960 oddNodeRowE (oddGroup 37)
    (tileInput oddGroup 37 5 oddTile200Idx))

/-- The stored odd tile `200` equals `tileCert` for row group `37`. Its column list
`oddTile200Idx` has length `5` in `7`-bit slots; the stride is `6`, the halving
depth `4` and the block width `960` bits. -/
theorem oddTile200_eq : oddTile200 = tileCert 6 4 960 oddNodeRowE (oddGroup 37)
    (tileInput oddGroup 37 5 oddTile200Idx) := by
  cega [fast]

/-- The column group indices of tile 201, in slots of `7` bits. -/
def oddTile201Idx : ℕ :=
  0x172ddab362bd6ab517ae5ab15aa52a13a6

/-- The certified block outputs of tile 201, precomputed (`precomputed%`). -/
def oddTile201 : ℕ := precomputed% 3960 0x6f65499db6ac0902
  computed_nat% (tileCert 6 5 1728 oddNodeRowE (oddGroup 38)
    (tileInput oddGroup 38 19 oddTile201Idx))

/-- The stored odd tile `201` equals `tileCert` for row group `38`. Its column list
`oddTile201Idx` has length `19` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem oddTile201_eq : oddTile201 = tileCert 6 5 1728 oddNodeRowE (oddGroup 38)
    (tileInput oddGroup 38 19 oddTile201Idx) := by
  cega [fast]

/-- The column group indices of tile 202, in slots of `7` bits. -/
def oddTile202Idx : ℕ :=
  0x2f5d

/-- The certified block outputs of tile 202, precomputed (`precomputed%`). -/
def oddTile202 : ℕ := precomputed% 144 0xc995c6b0754373d6
  computed_nat% (tileCert 6 3 576 oddNodeRowE (oddGroup 38)
    (tileInput oddGroup 38 2 oddTile202Idx))

/-- The stored odd tile `202` equals `tileCert` for row group `38`. Its column list
`oddTile202Idx` has length `2` in `7`-bit slots; the stride is `6`, the halving
depth `3` and the block width `576` bits. -/
theorem oddTile202_eq : oddTile202 = tileCert 6 3 576 oddNodeRowE (oddGroup 38)
    (tileInput oddGroup 38 2 oddTile202Idx) := by
  cega [fast]

/-- The column group indices of tile 203, in slots of `7` bits. -/
def oddTile203Idx : ℕ :=
  0x2f5db96ed59b15eb2f5cb562b54a5427

/-- The certified block outputs of tile 203, precomputed (`precomputed%`). -/
def oddTile203 : ℕ := precomputed% 2512 0xcd2dbb2c395aaf58
  computed_nat% (tileCert 5 4 1152 oddNodeRowE (oddGroup 39)
    (tileInput oddGroup 39 18 oddTile203Idx))

/-- The stored odd tile `203` equals `tileCert` for row group `39`. Its column list
`oddTile203Idx` has length `18` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem oddTile203_eq : oddTile203 = tileCert 5 4 1152 oddNodeRowE (oddGroup 39)
    (tileInput oddGroup 39 18 oddTile203Idx) := by
  cega [fast]

/-- The column group indices of tile 204, in slots of `7` bits. -/
def oddTile204Idx : ℕ :=
  0x5ebb72ddab362bd65eb96ac56a94a8

/-- The certified block outputs of tile 204, precomputed (`precomputed%`). -/
def oddTile204 : ℕ := precomputed% 2368 0x6c34778984e1b1a5
  computed_nat% (tileCert 5 4 1152 oddNodeRowE (oddGroup 40)
    (tileInput oddGroup 40 17 oddTile204Idx))

/-- The stored odd tile `204` equals `tileCert` for row group `40`. Its column list
`oddTile204Idx` has length `17` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem oddTile204_eq : oddTile204 = tileCert 5 4 1152 oddNodeRowE (oddGroup 40)
    (tileInput oddGroup 40 17 oddTile204Idx) := by
  cega [fast]

/-- The column group indices of tile 205, in slots of `7` bits. -/
def oddTile205Idx : ℕ :=
  0x2f5db96ed59b0bd72d58ad529

/-- The certified block outputs of tile 205, precomputed (`precomputed%`). -/
def oddTile205 : ℕ := precomputed% 1200 0x8067c0a3c5e8ee00
  computed_nat% (tileCert 4 3 704 oddNodeRowE (oddGroup 41)
    (tileInput oddGroup 41 14 oddTile205Idx))

/-- The stored odd tile `205` equals `tileCert` for row group `41`. Its column list
`oddTile205Idx` has length `14` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem oddTile205_eq : oddTile205 = tileCert 4 3 704 oddNodeRowE (oddGroup 41)
    (tileInput oddGroup 41 14 oddTile205Idx) := by
  cega [fast]

/-- The column group indices of tile 206, in slots of `7` bits. -/
def oddTile206Idx : ℕ :=
  0x5ebb72ddab3617ae5ab15aa

/-- The certified block outputs of tile 206, precomputed (`precomputed%`). -/
def oddTile206 : ℕ := precomputed% 1112 0xc7f8161f8e0c568a
  computed_nat% (tileCert 4 3 704 oddNodeRowE (oddGroup 42)
    (tileInput oddGroup 42 13 oddTile206Idx))

/-- The stored odd tile `206` equals `tileCert` for row group `42`. Its column list
`oddTile206Idx` has length `13` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem oddTile206_eq : oddTile206 = tileCert 4 3 704 oddNodeRowE (oddGroup 42)
    (tileInput oddGroup 42 13 oddTile206Idx) := by
  cega [fast]

/-- The column group indices of tile 207, in slots of `7` bits. -/
def oddTile207Idx : ℕ :=
  0xbd76e5bb566c2f5cb562b

/-- The certified block outputs of tile 207, precomputed (`precomputed%`). -/
def oddTile207 : ℕ := precomputed% 1024 0xadbc0ed18d10628c
  computed_nat% (tileCert 4 3 704 oddNodeRowE (oddGroup 43)
    (tileInput oddGroup 43 12 oddTile207Idx))

/-- The stored odd tile `207` equals `tileCert` for row group `43`. Its column list
`oddTile207Idx` has length `12` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem oddTile207_eq : oddTile207 = tileCert 4 3 704 oddNodeRowE (oddGroup 43)
    (tileInput oddGroup 43 12 oddTile207Idx) := by
  cega [fast]

/-- The column group indices of tile 208, in slots of `7` bits. -/
def oddTile208Idx : ℕ :=
  0xbd76e5b5eb96ac

/-- The certified block outputs of tile 208, precomputed (`precomputed%`). -/
def oddTile208 : ℕ := precomputed% 384 0xcefaab54e6603bf6
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 44)
    (tileInput oddGroup 44 8 oddTile208Idx))

/-- The stored odd tile `208` equals `tileCert` for row group `44`. Its column list
`oddTile208Idx` has length `8` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile208_eq : oddTile208 = tileCert 3 2 384 oddNodeRowE (oddGroup 44)
    (tileInput oddGroup 44 8 oddTile208Idx) := by
  cega [fast]

/-- The column group indices of tile 209, in slots of `7` bits. -/
def oddTile209Idx : ℕ :=
  0x17aedcb6bd72d

/-- The certified block outputs of tile 209, precomputed (`precomputed%`). -/
def oddTile209 : ℕ := precomputed% 336 0xcd38383ddaaef68f
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 45)
    (tileInput oddGroup 45 7 oddTile209Idx))

/-- The stored odd tile `209` equals `tileCert` for row group `45`. Its column list
`oddTile209Idx` has length `7` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile209_eq : oddTile209 = tileCert 3 2 384 oddNodeRowE (oddGroup 45)
    (tileInput oddGroup 45 7 oddTile209Idx) := by
  cega [fast]

/-- The column group indices of tile 210, in slots of `7` bits. -/
def oddTile210Idx : ℕ :=
  0x2f5db96d7ae

/-- The certified block outputs of tile 210, precomputed (`precomputed%`). -/
def oddTile210 : ℕ := precomputed% 288 0x429fc315d58e9027
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 46)
    (tileInput oddGroup 46 6 oddTile210Idx))

/-- The stored odd tile `210` equals `tileCert` for row group `46`. Its column list
`oddTile210Idx` has length `6` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile210_eq : oddTile210 = tileCert 3 2 384 oddNodeRowE (oddGroup 46)
    (tileInput oddGroup 46 6 oddTile210Idx) := by
  cega [fast]

/-- The column group indices of tile 211, in slots of `7` bits. -/
def oddTile211Idx : ℕ :=
  0x5ebb72daf

/-- The certified block outputs of tile 211, precomputed (`precomputed%`). -/
def oddTile211 : ℕ := precomputed% 240 0x8a559e709da05072
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 47)
    (tileInput oddGroup 47 5 oddTile211Idx))

/-- The stored odd tile `211` equals `tileCert` for row group `47`. Its column list
`oddTile211Idx` has length `5` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile211_eq : oddTile211 = tileCert 3 2 384 oddNodeRowE (oddGroup 47)
    (tileInput oddGroup 47 5 oddTile211Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
