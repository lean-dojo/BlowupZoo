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
# Tiles 92 to 103 of the even compensation pairing

The blocks of row groups 10 to 11 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 92, in slots of `7` bits. -/
def evenTile92Idx : ℕ :=
  0x58a942648890

/-- The certified block outputs of tile 92, precomputed (`precomputed%`). -/
def evenTile92 : ℕ := precomputed% 22248 0xc17625c850bd629e
  computed_nat% (tileCert 24 9 26304 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 7 evenTile92Idx))

/-- The stored even tile `92` equals `tileCert` for row group `10`. Its column list
`evenTile92Idx` has length `7` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `26304` bits. -/
theorem evenTile92_eq : evenTile92 = tileCert 24 9 26304 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 7 evenTile92Idx) := by
  cega [fast]

/-- The column group indices of tile 93, in slots of `7` bits. -/
def evenTile93Idx : ℕ :=
  0x1f3c74e1b3464c17

/-- The certified block outputs of tile 93, precomputed (`precomputed%`). -/
def evenTile93 : ℕ := precomputed% 19992 0xd92408e2ceb31f9a
  computed_nat% (tileCert 24 9 18624 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 9 evenTile93Idx))

/-- The stored even tile `93` equals `tileCert` for row group `10`. Its column list
`evenTile93Idx` has length `9` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile93_eq : evenTile93 = tileCert 24 9 18624 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 9 evenTile93Idx) := by
  cega [fast]

/-- The column group indices of tile 94, in slots of `7` bits. -/
def evenTile94Idx : ℕ :=
  0xa94a84e992a446890a0

/-- The certified block outputs of tile 94, precomputed (`precomputed%`). -/
def evenTile94 : ℕ := precomputed% 12168 0xbc4a773c72009ecc
  computed_nat% (tileCert 24 8 9408 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 11 evenTile94Idx))

/-- The stored even tile `94` equals `tileCert` for row group `10`. Its column list
`evenTile94Idx` has length `11` in `7`-bit slots; the stride is `24`, the halving
depth `8` and the block width `9408` bits. -/
theorem evenTile94_eq : evenTile94 = tileCert 24 8 9408 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 11 evenTile94Idx) := by
  cega [fast]

/-- The column group indices of tile 95, in slots of `7` bits. -/
def evenTile95Idx : ℕ :=
  0x4180fdf3d78edd2f5cb562b

/-- The certified block outputs of tile 95, precomputed (`precomputed%`). -/
def evenTile95 : ℕ := precomputed% 54072 0x82512cc14c6358ee
  computed_nat% (tileCert 24 10 33984 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 13 evenTile95Idx))

/-- The stored even tile `95` equals `tileCert` for row group `10`. Its column list
`evenTile95Idx` has length `13` in `7`-bit slots; the stride is `24`, the halving
depth `10` and the block width `33984` bits. -/
theorem evenTile95_eq : evenTile95 = tileCert 24 10 33984 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 13 evenTile95Idx) := by
  cega [fast]

/-- The column group indices of tile 96, in slots of `7` bits. -/
def evenTile96Idx : ℕ :=
  0x29d2a3427ce9b325ca93223c68b121c2

/-- The certified block outputs of tile 96, precomputed (`precomputed%`). -/
def evenTile96 : ℕ := precomputed% 53616 0xca25629b5ca6949d
  computed_nat% (tileCert 24 9 24768 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 18 evenTile96Idx))

/-- The stored even tile `96` equals `tileCert` for row group `10`. Its column list
`evenTile96Idx` has length `18` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `24768` bits. -/
theorem evenTile96_eq : evenTile96 = tileCert 24 9 24768 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 18 evenTile96Idx) := by
  cega [fast]

/-- The column group indices of tile 97, in slots of `7` bits. -/
def evenTile97Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4

/-- The certified block outputs of tile 97, precomputed (`precomputed%`). -/
def evenTile97 : ℕ := precomputed% 8928 0xf33565cd33d72187
  computed_nat% (tileCert 24 7 6336 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 12 evenTile97Idx))

/-- The stored even tile `97` equals `tileCert` for row group `10`. Its column list
`evenTile97Idx` has length `12` in `7`-bit slots; the stride is `24`, the halving
depth `7` and the block width `6336` bits. -/
theorem evenTile97_eq : evenTile97 = tileCert 24 7 6336 evenNodeRowE (evenGroup 10)
    (tileInput evenGroup 10 12 evenTile97Idx) := by
  cega [fast]

/-- The column group indices of tile 98, in slots of `7` bits. -/
def evenTile98Idx : ℕ :=
  0x4480f1c3460b

/-- The certified block outputs of tile 98, precomputed (`precomputed%`). -/
def evenTile98 : ℕ := precomputed% 26296 0x813daaf587ba538f
  computed_nat% (tileCert 23 9 31104 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 7 evenTile98Idx))

/-- The stored even tile `98` equals `tileCert` for row group `11`. Its column list
`evenTile98Idx` has length `7` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `31104` bits. -/
theorem evenTile98_eq : evenTile98 = tileCert 23 9 31104 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 7 evenTile98Idx) := by
  cega [fast]

/-- The column group indices of tile 99, in slots of `7` bits. -/
def evenTile99Idx : ℕ :=
  0x3260b962a50992

/-- The certified block outputs of tile 99, precomputed (`precomputed%`). -/
def evenTile99 : ℕ := precomputed% 22824 0xf554ac792ecbc975
  computed_nat% (tileCert 23 9 23744 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 8 evenTile99Idx))

/-- The stored even tile `99` equals `tileCert` for row group `11`. Its column list
`evenTile99Idx` has length `8` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `23744` bits. -/
theorem evenTile99_eq : evenTile99 = tileCert 23 9 23744 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 8 evenTile99Idx) := by
  cega [fast]

/-- The column group indices of tile 100, in slots of `7` bits. -/
def evenTile100Idx : ℕ :=
  0x11a24280f9e3a70d9a

/-- The certified block outputs of tile 100, precomputed (`precomputed%`). -/
def evenTile100 : ℕ := precomputed% 17720 0x0f3343922e180997
  computed_nat% (tileCert 23 8 14912 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 10 evenTile100Idx))

/-- The stored even tile `100` equals `tileCert` for row group `11`. Its column list
`evenTile100Idx` has length `10` in `7`-bit slots; the stride is `23`, the halving
depth `8` and the block width `14912` bits. -/
theorem evenTile100_eq : evenTile100 = tileCert 23 8 14912 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 10 evenTile100Idx) := by
  cega [fast]

/-- The column group indices of tile 101, in slots of `7` bits. -/
def evenTile101Idx : ℕ :=
  0x5eb96ac56a94a84e992a4

/-- The certified block outputs of tile 101, precomputed (`precomputed%`). -/
def evenTile101 : ℕ := precomputed% 8568 0x64af4228f95c1daa
  computed_nat% (tileCert 23 7 6080 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 12 evenTile101Idx))

/-- The stored even tile `101` equals `tileCert` for row group `11`. Its column list
`evenTile101Idx` has length `12` in `7`-bit slots; the stride is `23`, the halving
depth `7` and the block width `6080` bits. -/
theorem evenTile101_eq : evenTile101 = tileCert 23 7 6080 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 12 evenTile101Idx) := by
  cega [fast]

/-- The column group indices of tile 102, in slots of `7` bits. -/
def evenTile102Idx : ℕ :=
  0x1264478d16243850603f7cf5e3b

/-- The certified block outputs of tile 102, precomputed (`precomputed%`). -/
def evenTile102 : ℕ := precomputed% 56480 0xff5cf43f31c5fc95
  computed_nat% (tileCert 23 9 31104 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 15 evenTile102Idx))

/-- The stored even tile `102` equals `tileCert` for row group `11`. Its column list
`evenTile102Idx` has length `15` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `31104` bits. -/
theorem evenTile102_eq : evenTile102 = tileCert 23 9 31104 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 15 evenTile102Idx) := by
  cega [fast]

/-- The column group indices of tile 103, in slots of `7` bits. -/
def evenTile103Idx : ℕ :=
  0x2fdebb72ddab362bd6ab529d2a3427ce9b325ca

/-- The certified block outputs of tile 103, precomputed (`precomputed%`). -/
def evenTile103 : ℕ := precomputed% 39352 0xd85125f9ce69bebe
  computed_nat% (tileCert 23 8 14912 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 22 evenTile103Idx))

/-- The stored even tile `103` equals `tileCert` for row group `11`. Its column list
`evenTile103Idx` has length `22` in `7`-bit slots; the stride is `23`, the halving
depth `8` and the block width `14912` bits. -/
theorem evenTile103_eq : evenTile103 = tileCert 23 8 14912 evenNodeRowE (evenGroup 11)
    (tileInput evenGroup 11 22 evenTile103Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
