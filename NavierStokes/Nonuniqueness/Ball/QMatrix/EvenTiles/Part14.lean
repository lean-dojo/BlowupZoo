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
# Tiles 167 to 180 of the even compensation pairing

The blocks of row groups 25 to 30 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 167, in slots of `7` bits. -/
def evenTile167Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3427ce9b325ca

/-- The certified block outputs of tile 167, precomputed (`precomputed%`). -/
def evenTile167 : ℕ := precomputed% 22472 0x2c0ba65a2d5f88fa
  computed_nat% (tileCert 13 8 8512 evenNodeRowE (evenGroup 25)
    (tileInput evenGroup 25 22 evenTile167Idx))

/-- The stored even tile `167` equals `tileCert` for row group `25`. Its column list
`evenTile167Idx` has length `22` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `8512` bits. -/
theorem evenTile167_eq : evenTile167 = tileCert 13 8 8512 evenNodeRowE (evenGroup 25)
    (tileInput evenGroup 25 22 evenTile167Idx) := by
  cega [fast]

/-- The column group indices of tile 168, in slots of `7` bits. -/
def evenTile168Idx : ℕ :=
  0x4a911a24280f9e3a70d9a

/-- The certified block outputs of tile 168, precomputed (`precomputed%`). -/
def evenTile168 : ℕ := precomputed% 11232 0x2662b229366e39b0
  computed_nat% (tileCert 12 7 7872 evenNodeRowE (evenGroup 26)
    (tileInput evenGroup 26 12 evenTile168Idx))

/-- The stored even tile `168` equals `tileCert` for row group `26`. Its column list
`evenTile168Idx` has length `12` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile168_eq : evenTile168 = tileCert 12 7 7872 evenNodeRowE (evenGroup 26)
    (tileInput evenGroup 26 12 evenTile168Idx) := by
  cega [fast]

/-- The column group indices of tile 169, in slots of `7` bits. -/
def evenTile169Idx : ℕ :=
  0x9f3a6cc97297ae5ab15aa52a13a6

/-- The certified block outputs of tile 169, precomputed (`precomputed%`). -/
def evenTile169 : ℕ := precomputed% 15456 0xc455f34ea437468f
  computed_nat% (tileCert 12 7 7872 evenNodeRowE (evenGroup 26)
    (tileInput evenGroup 26 16 evenTile169Idx))

/-- The stored even tile `169` equals `tileCert` for row group `26`. Its column list
`evenTile169Idx` has length `16` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem evenTile169_eq : evenTile169 = tileCert 12 7 7872 evenNodeRowE (evenGroup 26)
    (tileInput evenGroup 26 16 evenTile169Idx) := by
  cega [fast]

/-- The column group indices of tile 170, in slots of `7` bits. -/
def evenTile170Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d0

/-- The certified block outputs of tile 170, precomputed (`precomputed%`). -/
def evenTile170 : ℕ := precomputed% 9120 0xe963b81e9a083b05
  computed_nat% (tileCert 12 7 4800 evenNodeRowE (evenGroup 26)
    (tileInput evenGroup 26 16 evenTile170Idx))

/-- The stored even tile `170` equals `tileCert` for row group `26`. Its column list
`evenTile170Idx` has length `16` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `4800` bits. -/
theorem evenTile170_eq : evenTile170 = tileCert 12 7 4800 evenNodeRowE (evenGroup 26)
    (tileInput evenGroup 26 16 evenTile170Idx) := by
  cega [fast]

/-- The column group indices of tile 171, in slots of `7` bits. -/
def evenTile171Idx : ℕ :=
  0x4c95223448501f3c74e1b

/-- The certified block outputs of tile 171, precomputed (`precomputed%`). -/
def evenTile171 : ℕ := precomputed% 9264 0xea97e36dc3434667
  computed_nat% (tileCert 11 7 6528 evenNodeRowE (evenGroup 27)
    (tileInput evenGroup 27 12 evenTile171Idx))

/-- The stored even tile `171` equals `tileCert` for row group `27`. Its column list
`evenTile171Idx` has length `12` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem evenTile171_eq : evenTile171 = tileCert 11 7 6528 evenNodeRowE (evenGroup 27)
    (tileInput evenGroup 27 12 evenTile171Idx) := by
  cega [fast]

/-- The column group indices of tile 172, in slots of `7` bits. -/
def evenTile172Idx : ℕ :=
  0x29d2a3427ce9b325af5cb562b54a5427

/-- The certified block outputs of tile 172, precomputed (`precomputed%`). -/
def evenTile172 : ℕ := precomputed% 14336 0x3d8474527ac46924
  computed_nat% (tileCert 11 7 6528 evenNodeRowE (evenGroup 27)
    (tileInput evenGroup 27 18 evenTile172Idx))

/-- The stored even tile `172` equals `tileCert` for row group `27`. Its column list
`evenTile172Idx` has length `18` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem evenTile172_eq : evenTile172 = tileCert 11 7 6528 evenNodeRowE (evenGroup 27)
    (tileInput evenGroup 27 18 evenTile172Idx) := by
  cega [fast]

/-- The column group indices of tile 173, in slots of `7` bits. -/
def evenTile173Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4

/-- The certified block outputs of tile 173, precomputed (`precomputed%`). -/
def evenTile173 : ℕ := precomputed% 4248 0x91d444d738306605
  computed_nat% (tileCert 11 6 3008 evenNodeRowE (evenGroup 27)
    (tileInput evenGroup 27 12 evenTile173Idx))

/-- The stored even tile `173` equals `tileCert` for row group `27`. Its column list
`evenTile173Idx` has length `12` in `7`-bit slots; the stride is `11`, the halving
depth `6` and the block width `3008` bits. -/
theorem evenTile173_eq : evenTile173 = tileCert 11 6 3008 evenNodeRowE (evenGroup 27)
    (tileInput evenGroup 27 12 evenTile173Idx) := by
  cega [fast]

/-- The column group indices of tile 174, in slots of `7` bits. -/
def evenTile174Idx : ℕ :=
  0x4e992a446890a03e78e9c

/-- The certified block outputs of tile 174, precomputed (`precomputed%`). -/
def evenTile174 : ℕ := precomputed% 9264 0x8f82d2737fa86523
  computed_nat% (tileCert 11 7 6528 evenNodeRowE (evenGroup 28)
    (tileInput evenGroup 28 12 evenTile174Idx))

/-- The stored even tile `174` equals `tileCert` for row group `28`. Its column list
`evenTile174Idx` has length `12` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem evenTile174_eq : evenTile174 = tileCert 11 7 6528 evenNodeRowE (evenGroup 28)
    (tileInput evenGroup 28 12 evenTile174Idx) := by
  cega [fast]

/-- The column group indices of tile 175, in slots of `7` bits. -/
def evenTile175Idx : ℕ :=
  0x156a53a54684f9d3664b5eb96ac56a94a8

/-- The certified block outputs of tile 175, precomputed (`precomputed%`). -/
def evenTile175 : ℕ := precomputed% 15064 0xdc69bc51d1703932
  computed_nat% (tileCert 11 7 6528 evenNodeRowE (evenGroup 28)
    (tileInput evenGroup 28 19 evenTile175Idx))

/-- The stored even tile `175` equals `tileCert` for row group `28`. Its column list
`evenTile175Idx` has length `19` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem evenTile175_eq : evenTile175 = tileCert 11 7 6528 evenNodeRowE (evenGroup 28)
    (tileInput evenGroup 28 19 evenTile175Idx) := by
  cega [fast]

/-- The column group indices of tile 176, in slots of `7` bits. -/
def evenTile176Idx : ℕ :=
  0x2fdebb72ddab362bd6

/-- The certified block outputs of tile 176, precomputed (`precomputed%`). -/
def evenTile176 : ℕ := precomputed% 2704 0x176b1bd811e8fb97
  computed_nat% (tileCert 11 6 2304 evenNodeRowE (evenGroup 28)
    (tileInput evenGroup 28 10 evenTile176Idx))

/-- The stored even tile `176` equals `tileCert` for row group `28`. Its column list
`evenTile176Idx` has length `10` in `7`-bit slots; the stride is `11`, the halving
depth `6` and the block width `2304` bits. -/
theorem evenTile176_eq : evenTile176 = tileCert 11 6 2304 evenNodeRowE (evenGroup 28)
    (tileInput evenGroup 28 10 evenTile176Idx) := by
  cega [fast]

/-- The column group indices of tile 177, in slots of `7` bits. -/
def evenTile177Idx : ℕ :=
  0x29509d325488d121407cf1d

/-- The certified block outputs of tile 177, precomputed (`precomputed%`). -/
def evenTile177 : ℕ := precomputed% 8152 0xad3a57c5c76b1a50
  computed_nat% (tileCert 10 7 5312 evenNodeRowE (evenGroup 29)
    (tileInput evenGroup 29 13 evenTile177Idx))

/-- The stored even tile `177` equals `tileCert` for row group `29`. Its column list
`evenTile177Idx` has length `13` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem evenTile177_eq : evenTile177 = tileCert 10 7 5312 evenNodeRowE (evenGroup 29)
    (tileInput evenGroup 29 13 evenTile177Idx) := by
  cega [fast]

/-- The column group indices of tile 178, in slots of `7` bits. -/
def evenTile178Idx : ℕ :=
  0x5bb566c57ad56a53a54684f9d357ae5ab15aa

/-- The certified block outputs of tile 178, precomputed (`precomputed%`). -/
def evenTile178 : ℕ := precomputed% 13464 0xb315c2886eb27648
  computed_nat% (tileCert 10 7 5312 evenNodeRowE (evenGroup 29)
    (tileInput evenGroup 29 21 evenTile178Idx))

/-- The stored even tile `178` equals `tileCert` for row group `29`. Its column list
`evenTile178Idx` has length `21` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem evenTile178_eq : evenTile178 = tileCert 10 7 5312 evenNodeRowE (evenGroup 29)
    (tileInput evenGroup 29 21 evenTile178Idx) := by
  cega [fast]

/-- The column group indices of tile 179, in slots of `7` bits. -/
def evenTile179Idx : ℕ :=
  0xbf7aedc

/-- The certified block outputs of tile 179, precomputed (`precomputed%`). -/
def evenTile179 : ℕ := precomputed% 416 0x1057e98ffe28c376
  computed_nat% (tileCert 10 4 832 evenNodeRowE (evenGroup 29)
    (tileInput evenGroup 29 4 evenTile179Idx))

/-- The stored even tile `179` equals `tileCert` for row group `29`. Its column list
`evenTile179Idx` has length `4` in `7`-bit slots; the stride is `10`, the halving
depth `4` and the block width `832` bits. -/
theorem evenTile179_eq : evenTile179 = tileCert 10 4 832 evenNodeRowE (evenGroup 29)
    (tileInput evenGroup 29 4 evenTile179Idx) := by
  cega [fast]

/-- The column group indices of tile 180, in slots of `7` bits. -/
def evenTile180Idx : ℕ :=
  0x2a52a13a64a911a24280f9e

/-- The certified block outputs of tile 180, precomputed (`precomputed%`). -/
def evenTile180 : ℕ := precomputed% 8152 0xa403b305945dbe56
  computed_nat% (tileCert 10 7 5312 evenNodeRowE (evenGroup 30)
    (tileInput evenGroup 30 13 evenTile180Idx))

/-- The stored even tile `180` equals `tileCert` for row group `30`. Its column list
`evenTile180Idx` has length `13` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem evenTile180_eq : evenTile180 = tileCert 10 7 5312 evenNodeRowE (evenGroup 30)
    (tileInput evenGroup 30 13 evenTile180Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
