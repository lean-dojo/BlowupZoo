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
# Tiles 177 to 191 of the odd compensation pairing

The blocks of row groups 27 to 33 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 177, in slots of `7` bits. -/
def oddTile177Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951

/-- The certified block outputs of tile 177, precomputed (`precomputed%`). -/
def oddTile177 : ℕ := precomputed% 7920 0x19d9cfea5f36087f
  computed_nat% (tileCert 12 7 4800 oddNodeRowE (oddGroup 27)
    (tileInput oddGroup 27 14 oddTile177Idx))

/-- The stored odd tile `177` equals `tileCert` for row group `27`. Its column list
`oddTile177Idx` has length `14` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `4800` bits. -/
theorem oddTile177_eq : oddTile177 = tileCert 12 7 4800 oddNodeRowE (oddGroup 27)
    (tileInput oddGroup 27 14 oddTile177Idx) := by
  cega [fast]

/-- The column group indices of tile 178, in slots of `7` bits. -/
def oddTile178Idx : ℕ :=
  0x4e992a446890a03e78e9c

/-- The certified block outputs of tile 178, precomputed (`precomputed%`). -/
def oddTile178 : ℕ := precomputed% 9264 0x683473257a159ceb
  computed_nat% (tileCert 11 7 6528 oddNodeRowE (oddGroup 28)
    (tileInput oddGroup 28 12 oddTile178Idx))

/-- The stored odd tile `178` equals `tileCert` for row group `28`. Its column list
`oddTile178Idx` has length `12` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem oddTile178_eq : oddTile178 = tileCert 11 7 6528 oddNodeRowE (oddGroup 28)
    (tileInput oddGroup 28 12 oddTile178Idx) := by
  cega [fast]

/-- The column group indices of tile 179, in slots of `7` bits. -/
def oddTile179Idx : ℕ :=
  0x156a53a54684f9d3664b5eb96ac56a94a8

/-- The certified block outputs of tile 179, precomputed (`precomputed%`). -/
def oddTile179 : ℕ := precomputed% 15064 0x1c3ce079158c5456
  computed_nat% (tileCert 11 7 6528 oddNodeRowE (oddGroup 28)
    (tileInput oddGroup 28 19 oddTile179Idx))

/-- The stored odd tile `179` equals `tileCert` for row group `28`. Its column list
`oddTile179Idx` has length `19` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem oddTile179_eq : oddTile179 = tileCert 11 7 6528 oddNodeRowE (oddGroup 28)
    (tileInput oddGroup 28 19 oddTile179Idx) := by
  cega [fast]

/-- The column group indices of tile 180, in slots of `7` bits. -/
def oddTile180Idx : ℕ :=
  0x5ebb72ddab362bd6

/-- The certified block outputs of tile 180, precomputed (`precomputed%`). -/
def oddTile180 : ℕ := precomputed% 2416 0xd3547c5b2d316163
  computed_nat% (tileCert 11 6 2304 oddNodeRowE (oddGroup 28)
    (tileInput oddGroup 28 9 oddTile180Idx))

/-- The stored odd tile `180` equals `tileCert` for row group `28`. Its column list
`oddTile180Idx` has length `9` in `7`-bit slots; the stride is `11`, the halving
depth `6` and the block width `2304` bits. -/
theorem oddTile180_eq : oddTile180 = tileCert 11 6 2304 oddNodeRowE (oddGroup 28)
    (tileInput oddGroup 28 9 oddTile180Idx) := by
  cega [fast]

/-- The column group indices of tile 181, in slots of `7` bits. -/
def oddTile181Idx : ℕ :=
  0x509d325488d121407cf1d

/-- The certified block outputs of tile 181, precomputed (`precomputed%`). -/
def oddTile181 : ℕ := precomputed% 9264 0x33e8c34114933fe6
  computed_nat% (tileCert 11 7 6528 oddNodeRowE (oddGroup 29)
    (tileInput oddGroup 29 12 oddTile181Idx))

/-- The stored odd tile `181` equals `tileCert` for row group `29`. Its column list
`oddTile181Idx` has length `12` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem oddTile181_eq : oddTile181 = tileCert 11 7 6528 oddNodeRowE (oddGroup 29)
    (tileInput oddGroup 29 12 oddTile181Idx) := by
  cega [fast]

/-- The column group indices of tile 182, in slots of `7` bits. -/
def oddTile182Idx : ℕ :=
  0xaf5aad4a74a8d09f3a6cc96bd72d58ad529

/-- The certified block outputs of tile 182, precomputed (`precomputed%`). -/
def oddTile182 : ℕ := precomputed% 15792 0x31935b1a6cb86b63
  computed_nat% (tileCert 11 7 6528 oddNodeRowE (oddGroup 29)
    (tileInput oddGroup 29 20 oddTile182Idx))

/-- The stored odd tile `182` equals `tileCert` for row group `29`. Its column list
`oddTile182Idx` has length `20` in `7`-bit slots; the stride is `11`, the halving
depth `7` and the block width `6528` bits. -/
theorem oddTile182_eq : oddTile182 = tileCert 11 7 6528 oddNodeRowE (oddGroup 29)
    (tileInput oddGroup 29 20 oddTile182Idx) := by
  cega [fast]

/-- The column group indices of tile 183, in slots of `7` bits. -/
def oddTile183Idx : ℕ :=
  0x17aedcb76acd8

/-- The certified block outputs of tile 183, precomputed (`precomputed%`). -/
def oddTile183 : ℕ := precomputed% 1312 0xecdf129d716081cc
  computed_nat% (tileCert 11 5 1600 oddNodeRowE (oddGroup 29)
    (tileInput oddGroup 29 7 oddTile183Idx))

/-- The stored odd tile `183` equals `tileCert` for row group `29`. Its column list
`oddTile183Idx` has length `7` in `7`-bit slots; the stride is `11`, the halving
depth `5` and the block width `1600` bits. -/
theorem oddTile183_eq : oddTile183 = tileCert 11 5 1600 oddNodeRowE (oddGroup 29)
    (tileInput oddGroup 29 7 oddTile183Idx) := by
  cega [fast]

/-- The column group indices of tile 184, in slots of `7` bits. -/
def oddTile184Idx : ℕ :=
  0x2a52a13a64a911a24280f9e

/-- The certified block outputs of tile 184, precomputed (`precomputed%`). -/
def oddTile184 : ℕ := precomputed% 8152 0x4e184a1c74c661f1
  computed_nat% (tileCert 10 7 5312 oddNodeRowE (oddGroup 30)
    (tileInput oddGroup 30 13 oddTile184Idx))

/-- The stored odd tile `184` equals `tileCert` for row group `30`. Its column list
`oddTile184Idx` has length `13` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem oddTile184_eq : oddTile184 = tileCert 10 7 5312 oddNodeRowE (oddGroup 30)
    (tileInput oddGroup 30 13 oddTile184Idx) := by
  cega [fast]

/-- The column group indices of tile 185, in slots of `7` bits. -/
def oddTile185Idx : ℕ :=
  0x2e5bb566c57ad56a53a54684f9d3662f5cb562b

/-- The certified block outputs of tile 185, precomputed (`precomputed%`). -/
def oddTile185 : ℕ := precomputed% 14048 0xcbdb094b7bbadaba
  computed_nat% (tileCert 10 7 5312 oddNodeRowE (oddGroup 30)
    (tileInput oddGroup 30 22 oddTile185Idx))

/-- The stored odd tile `185` equals `tileCert` for row group `30`. Its column list
`oddTile185Idx` has length `22` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem oddTile185_eq : oddTile185 = tileCert 10 7 5312 oddNodeRowE (oddGroup 30)
    (tileInput oddGroup 30 22 oddTile185Idx) := by
  cega [fast]

/-- The column group indices of tile 186, in slots of `7` bits. -/
def oddTile186Idx : ℕ :=
  0x2f5d

/-- The certified block outputs of tile 186, precomputed (`precomputed%`). -/
def oddTile186 : ℕ := precomputed% 208 0x4276ad89afc34be8
  computed_nat% (tileCert 10 4 832 oddNodeRowE (oddGroup 30)
    (tileInput oddGroup 30 2 oddTile186Idx))

/-- The stored odd tile `186` equals `tileCert` for row group `30`. Its column list
`oddTile186Idx` has length `2` in `7`-bit slots; the stride is `10`, the halving
depth `4` and the block width `832` bits. -/
theorem oddTile186_eq : oddTile186 = tileCert 10 4 832 oddNodeRowE (oddGroup 30)
    (tileInput oddGroup 30 2 oddTile186Idx) := by
  cega [fast]

/-- The column group indices of tile 187, in slots of `7` bits. -/
def oddTile187Idx : ℕ :=
  0x2b54a54274c95223448501f

/-- The certified block outputs of tile 187, precomputed (`precomputed%`). -/
def oddTile187 : ℕ := precomputed% 6504 0x82df54df5db33e08
  computed_nat% (tileCert 9 6 4224 oddNodeRowE (oddGroup 31)
    (tileInput oddGroup 31 13 oddTile187Idx))

/-- The stored odd tile `187` equals `tileCert` for row group `31`. Its column list
`oddTile187Idx` has length `13` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem oddTile187_eq : oddTile187 = tileCert 9 6 4224 oddNodeRowE (oddGroup 31)
    (tileInput oddGroup 31 13 oddTile187Idx) := by
  cega [fast]

/-- The column group indices of tile 188, in slots of `7` bits. -/
def oddTile188Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce5eb96ac

/-- The certified block outputs of tile 188, precomputed (`precomputed%`). -/
def oddTile188 : ℕ := precomputed% 10656 0x98d81bd6356a1834
  computed_nat% (tileCert 9 6 4224 oddNodeRowE (oddGroup 31)
    (tileInput oddGroup 31 21 oddTile188Idx))

/-- The stored odd tile `188` equals `tileCert` for row group `31`. Its column list
`oddTile188Idx` has length `21` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem oddTile188_eq : oddTile188 = tileCert 9 6 4224 oddNodeRowE (oddGroup 31)
    (tileInput oddGroup 31 21 oddTile188Idx) := by
  cega [fast]

/-- The column group indices of tile 189, in slots of `7` bits. -/
def oddTile189Idx : ℕ :=
  0x2c56a94a84e992a446890a0

/-- The certified block outputs of tile 189, precomputed (`precomputed%`). -/
def oddTile189 : ℕ := precomputed% 6432 0x2f2963fdfc9f2aff
  computed_nat% (tileCert 9 6 4224 oddNodeRowE (oddGroup 32)
    (tileInput oddGroup 32 13 oddTile189Idx))

/-- The stored odd tile `189` equals `tileCert` for row group `32`. Its column list
`oddTile189Idx` has length `13` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem oddTile189_eq : oddTile189 = tileCert 9 6 4224 oddNodeRowE (oddGroup 32)
    (tileInput oddGroup 32 13 oddTile189Idx) := by
  cega [fast]

/-- The column group indices of tile 190, in slots of `7` bits. -/
def oddTile190Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f9cbd72d

/-- The certified block outputs of tile 190, precomputed (`precomputed%`). -/
def oddTile190 : ℕ := precomputed% 10128 0xf272ed8b28102f01
  computed_nat% (tileCert 9 6 4224 oddNodeRowE (oddGroup 32)
    (tileInput oddGroup 32 20 oddTile190Idx))

/-- The stored odd tile `190` equals `tileCert` for row group `32`. Its column list
`oddTile190Idx` has length `20` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem oddTile190_eq : oddTile190 = tileCert 9 6 4224 oddNodeRowE (oddGroup 32)
    (tileInput oddGroup 32 20 oddTile190Idx) := by
  cega [fast]

/-- The column group indices of tile 191, in slots of `7` bits. -/
def oddTile191Idx : ℕ :=
  0x172d58ad529509d325488d121

/-- The certified block outputs of tile 191, precomputed (`precomputed%`). -/
def oddTile191 : ℕ := precomputed% 5392 0x5f9bc80fabd57d6a
  computed_nat% (tileCert 8 6 3264 oddNodeRowE (oddGroup 33)
    (tileInput oddGroup 33 14 oddTile191Idx))

/-- The stored odd tile `191` equals `tileCert` for row group `33`. Its column list
`oddTile191Idx` has length `14` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem oddTile191_eq : oddTile191 = tileCert 8 6 3264 oddNodeRowE (oddGroup 33)
    (tileInput oddGroup 33 14 oddTile191Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
