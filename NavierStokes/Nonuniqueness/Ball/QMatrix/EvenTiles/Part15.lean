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
# Tiles 181 to 196 of the even compensation pairing

The blocks of row groups 30 to 37 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 181, in slots of `7` bits. -/
def evenTile181Idx : ℕ :=
  0x2edcb76acd8af5aad4a74a8d09f3a6af5cb562b

/-- The certified block outputs of tile 181, precomputed (`precomputed%`). -/
def evenTile181 : ℕ := precomputed% 14048 0xe5a4ce40043a4653
  computed_nat% (tileCert 10 7 5312 evenNodeRowE (evenGroup 30)
    (tileInput evenGroup 30 22 evenTile181Idx))

/-- The stored even tile `181` equals `tileCert` for row group `30`. Its column list
`evenTile181Idx` has length `22` in `7`-bit slots; the stride is `10`, the halving
depth `7` and the block width `5312` bits. -/
theorem evenTile181_eq : evenTile181 = tileCert 10 7 5312 evenNodeRowE (evenGroup 30)
    (tileInput evenGroup 30 22 evenTile181Idx) := by
  cega [fast]

/-- The column group indices of tile 182, in slots of `7` bits. -/
def evenTile182Idx : ℕ :=
  0x2fde

/-- The certified block outputs of tile 182, precomputed (`precomputed%`). -/
def evenTile182 : ℕ := precomputed% 208 0xf7e50ecc59d056a3
  computed_nat% (tileCert 10 4 832 evenNodeRowE (evenGroup 30)
    (tileInput evenGroup 30 2 evenTile182Idx))

/-- The stored even tile `182` equals `tileCert` for row group `30`. Its column list
`evenTile182Idx` has length `2` in `7`-bit slots; the stride is `10`, the halving
depth `4` and the block width `832` bits. -/
theorem evenTile182_eq : evenTile182 = tileCert 10 4 832 evenNodeRowE (evenGroup 30)
    (tileInput evenGroup 30 2 evenTile182Idx) := by
  cega [fast]

/-- The column group indices of tile 183, in slots of `7` bits. -/
def evenTile183Idx : ℕ :=
  0x2b54a54274c95223448501f

/-- The certified block outputs of tile 183, precomputed (`precomputed%`). -/
def evenTile183 : ℕ := precomputed% 6432 0x19e188af85b09322
  computed_nat% (tileCert 9 6 4224 evenNodeRowE (evenGroup 31)
    (tileInput evenGroup 31 13 evenTile183Idx))

/-- The stored even tile `183` equals `tileCert` for row group `31`. Its column list
`evenTile183Idx` has length `13` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem evenTile183_eq : evenTile183 = tileCert 9 6 4224 evenNodeRowE (evenGroup 31)
    (tileInput evenGroup 31 13 evenTile183Idx) := by
  cega [fast]

/-- The column group indices of tile 184, in slots of `7` bits. -/
def evenTile184Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54684f5eb96ac

/-- The certified block outputs of tile 184, precomputed (`precomputed%`). -/
def evenTile184 : ℕ := precomputed% 10656 0xc01c8652d96a4438
  computed_nat% (tileCert 9 6 4224 evenNodeRowE (evenGroup 31)
    (tileInput evenGroup 31 21 evenTile184Idx))

/-- The stored even tile `184` equals `tileCert` for row group `31`. Its column list
`evenTile184Idx` has length `21` in `7`-bit slots; the stride is `9`, the halving
depth `6` and the block width `4224` bits. -/
theorem evenTile184_eq : evenTile184 = tileCert 9 6 4224 evenNodeRowE (evenGroup 31)
    (tileInput evenGroup 31 21 evenTile184Idx) := by
  cega [fast]

/-- The column group indices of tile 185, in slots of `7` bits. -/
def evenTile185Idx : ℕ :=
  0x16ac56a94a84e992a446890a0

/-- The certified block outputs of tile 185, precomputed (`precomputed%`). -/
def evenTile185 : ℕ := precomputed% 5392 0xf8e10f8b34931cab
  computed_nat% (tileCert 8 6 3264 evenNodeRowE (evenGroup 32)
    (tileInput evenGroup 32 14 evenTile185Idx))

/-- The stored even tile `185` equals `tileCert` for row group `32`. Its column list
`evenTile185Idx` has length `14` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem evenTile185_eq : evenTile185 = tileCert 8 6 3264 evenNodeRowE (evenGroup 32)
    (tileInput evenGroup 32 14 evenTile185Idx) := by
  cega [fast]

/-- The column group indices of tile 186, in slots of `7` bits. -/
def evenTile186Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3417ae

/-- The certified block outputs of tile 186, precomputed (`precomputed%`). -/
def evenTile186 : ℕ := precomputed% 7024 0x77e0fcf86903a370
  computed_nat% (tileCert 8 6 3264 evenNodeRowE (evenGroup 32)
    (tileInput evenGroup 32 18 evenTile186Idx))

/-- The stored even tile `186` equals `tileCert` for row group `32`. Its column list
`evenTile186Idx` has length `18` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem evenTile186_eq : evenTile186 = tileCert 8 6 3264 evenNodeRowE (evenGroup 32)
    (tileInput evenGroup 32 18 evenTile186Idx) := by
  cega [fast]

/-- The column group indices of tile 187, in slots of `7` bits. -/
def evenTile187Idx : ℕ :=
  0x172d58ad529509d325488d121

/-- The certified block outputs of tile 187, precomputed (`precomputed%`). -/
def evenTile187 : ℕ := precomputed% 5392 0x65a32866ad6db1d2
  computed_nat% (tileCert 8 6 3264 evenNodeRowE (evenGroup 33)
    (tileInput evenGroup 33 14 evenTile187Idx))

/-- The stored even tile `187` equals `tileCert` for row group `33`. Its column list
`evenTile187Idx` has length `14` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem evenTile187_eq : evenTile187 = tileCert 8 6 3264 evenNodeRowE (evenGroup 33)
    (tileInput evenGroup 33 14 evenTile187Idx) := by
  cega [fast]

/-- The column group indices of tile 188, in slots of `7` bits. -/
def evenTile188Idx : ℕ :=
  0x5fbd76e5bb566c57ad56a53a54682f

/-- The certified block outputs of tile 188, precomputed (`precomputed%`). -/
def evenTile188 : ℕ := precomputed% 6616 0x16b0a7e464bcc5ab
  computed_nat% (tileCert 8 6 3264 evenNodeRowE (evenGroup 33)
    (tileInput evenGroup 33 17 evenTile188Idx))

/-- The stored even tile `188` equals `tileCert` for row group `33`. Its column list
`evenTile188Idx` has length `17` in `7`-bit slots; the stride is `8`, the halving
depth `6` and the block width `3264` bits. -/
theorem evenTile188_eq : evenTile188 = tileCert 8 6 3264 evenNodeRowE (evenGroup 33)
    (tileInput evenGroup 33 17 evenTile188Idx) := by
  cega [fast]

/-- The column group indices of tile 189, in slots of `7` bits. -/
def evenTile189Idx : ℕ :=
  0x17ae5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 189, precomputed (`precomputed%`). -/
def evenTile189 : ℕ := precomputed% 4032 0xd40117d43a74efe6
  computed_nat% (tileCert 7 6 2432 evenNodeRowE (evenGroup 34)
    (tileInput evenGroup 34 14 evenTile189Idx))

/-- The stored even tile `189` equals `tileCert` for row group `34`. Its column list
`evenTile189Idx` has length `14` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem evenTile189_eq : evenTile189 = tileCert 7 6 2432 evenNodeRowE (evenGroup 34)
    (tileInput evenGroup 34 14 evenTile189Idx) := by
  cega [fast]

/-- The column group indices of tile 190, in slots of `7` bits. -/
def evenTile190Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2

/-- The certified block outputs of tile 190, precomputed (`precomputed%`). -/
def evenTile190 : ℕ := precomputed% 4032 0x37747bf8903fa724
  computed_nat% (tileCert 7 6 2432 evenNodeRowE (evenGroup 34)
    (tileInput evenGroup 34 14 evenTile190Idx))

/-- The stored even tile `190` equals `tileCert` for row group `34`. Its column list
`evenTile190Idx` has length `14` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem evenTile190_eq : evenTile190 = tileCert 7 6 2432 evenNodeRowE (evenGroup 34)
    (tileInput evenGroup 34 14 evenTile190Idx) := by
  cega [fast]

/-- The column group indices of tile 191, in slots of `7` bits. -/
def evenTile191Idx : ℕ :=
  0x14e92f5cb562b54a54274c95223

/-- The certified block outputs of tile 191, precomputed (`precomputed%`). -/
def evenTile191 : ℕ := precomputed% 4560 0x115ffcaf6b2c61f9
  computed_nat% (tileCert 7 6 2432 evenNodeRowE (evenGroup 35)
    (tileInput evenGroup 35 15 evenTile191Idx))

/-- The stored even tile `191` equals `tileCert` for row group `35`. Its column list
`evenTile191Idx` has length `15` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem evenTile191_eq : evenTile191 = tileCert 7 6 2432 evenNodeRowE (evenGroup 35)
    (tileInput evenGroup 35 15 evenTile191Idx) := by
  cega [fast]

/-- The column group indices of tile 192, in slots of `7` bits. -/
def evenTile192Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4

/-- The certified block outputs of tile 192, precomputed (`precomputed%`). -/
def evenTile192 : ℕ := precomputed% 2808 0x3789537da4ae28ca
  computed_nat% (tileCert 7 5 1984 evenNodeRowE (evenGroup 35)
    (tileInput evenGroup 35 12 evenTile192Idx))

/-- The stored even tile `192` equals `tileCert` for row group `35`. Its column list
`evenTile192Idx` has length `12` in `7`-bit slots; the stride is `7`, the halving
depth `5` and the block width `1984` bits. -/
theorem evenTile192_eq : evenTile192 = tileCert 7 5 1984 evenNodeRowE (evenGroup 35)
    (tileInput evenGroup 35 12 evenTile192Idx) := by
  cega [fast]

/-- The column group indices of tile 193, in slots of `7` bits. -/
def evenTile193Idx : ℕ :=
  0xaf5aad45eb96ac56a94a84e992a4

/-- The certified block outputs of tile 193, precomputed (`precomputed%`). -/
def evenTile193 : ℕ := precomputed% 3408 0x59403a4cbde695e2
  computed_nat% (tileCert 6 5 1728 evenNodeRowE (evenGroup 36)
    (tileInput evenGroup 36 16 evenTile193Idx))

/-- The stored even tile `193` equals `tileCert` for row group `36`. Its column list
`evenTile193Idx` has length `16` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem evenTile193_eq : evenTile193 = tileCert 6 5 1728 evenNodeRowE (evenGroup 36)
    (tileInput evenGroup 36 16 evenTile193Idx) := by
  cega [fast]

/-- The column group indices of tile 194, in slots of `7` bits. -/
def evenTile194Idx : ℕ :=
  0xbf7aedcb76acd8

/-- The certified block outputs of tile 194, precomputed (`precomputed%`). -/
def evenTile194 : ℕ := precomputed% 1248 0x96775d47f7d73cef
  computed_nat% (tileCert 6 5 1344 evenNodeRowE (evenGroup 36)
    (tileInput evenGroup 36 8 evenTile194Idx))

/-- The stored even tile `194` equals `tileCert` for row group `36`. Its column list
`evenTile194Idx` has length `8` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1344` bits. -/
theorem evenTile194_eq : evenTile194 = tileCert 6 5 1344 evenNodeRowE (evenGroup 36)
    (tileInput evenGroup 36 8 evenTile194Idx) := by
  cega [fast]

/-- The column group indices of tile 195, in slots of `7` bits. -/
def evenTile195Idx : ℕ :=
  0x2d59b15eb55a8bd72d58ad529509d325

/-- The certified block outputs of tile 195, precomputed (`precomputed%`). -/
def evenTile195 : ℕ := precomputed% 3792 0x3093fabc06f98e6a
  computed_nat% (tileCert 6 5 1728 evenNodeRowE (evenGroup 37)
    (tileInput evenGroup 37 18 evenTile195Idx))

/-- The stored even tile `195` equals `tileCert` for row group `37`. Its column list
`evenTile195Idx` has length `18` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem evenTile195_eq : evenTile195 = tileCert 6 5 1728 evenNodeRowE (evenGroup 37)
    (tileInput evenGroup 37 18 evenTile195Idx) := by
  cega [fast]

/-- The column group indices of tile 196, in slots of `7` bits. -/
def evenTile196Idx : ℕ :=
  0x5fbd76e5b

/-- The certified block outputs of tile 196, precomputed (`precomputed%`). -/
def evenTile196 : ℕ := precomputed% 552 0xca03b1b2589515c8
  computed_nat% (tileCert 6 4 960 evenNodeRowE (evenGroup 37)
    (tileInput evenGroup 37 5 evenTile196Idx))

/-- The stored even tile `196` equals `tileCert` for row group `37`. Its column list
`evenTile196Idx` has length `5` in `7`-bit slots; the stride is `6`, the halving
depth `4` and the block width `960` bits. -/
theorem evenTile196_eq : evenTile196 = tileCert 6 4 960 evenNodeRowE (evenGroup 37)
    (tileInput evenGroup 37 5 evenTile196Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
