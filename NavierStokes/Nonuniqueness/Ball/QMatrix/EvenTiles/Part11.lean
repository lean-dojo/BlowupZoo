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
# Tiles 128 to 139 of the even compensation pairing

The blocks of row groups 16 to 18 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 128, in slots of `7` bits. -/
def evenTile128Idx : ℕ :=
  0x10a03e78e9c3668c98

/-- The certified block outputs of tile 128, precomputed (`precomputed%`). -/
def evenTile128 : ℕ := precomputed% 16200 0x4afb528028ee1cf9
  computed_nat% (tileCert 19 8 13568 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 10 evenTile128Idx))

/-- The stored even tile `128` equals `tileCert` for row group `16`. Its column list
`evenTile128Idx` has length `10` in `7`-bit slots; the stride is `19`, the halving
depth `8` and the block width `13568` bits. -/
theorem evenTile128_eq : evenTile128 = tileCert 19 8 13568 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 10 evenTile128Idx) := by
  cega [fast]

/-- The column group indices of tile 129, in slots of `7` bits. -/
def evenTile129Idx : ℕ :=
  0x5ab15aa52a13a64a911a2

/-- The certified block outputs of tile 129, precomputed (`precomputed%`). -/
def evenTile129 : ℕ := precomputed% 8800 0x23e6743891126632
  computed_nat% (tileCert 19 7 6272 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 12 evenTile129Idx))

/-- The stored even tile `129` equals `tileCert` for row group `16`. Its column list
`evenTile129Idx` has length `12` in `7`-bit slots; the stride is `19`, the halving
depth `7` and the block width `6272` bits. -/
theorem evenTile129_eq : evenTile129 = tileCert 19 7 6272 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 12 evenTile129Idx) := by
  cega [fast]

/-- The column group indices of tile 130, in slots of `7` bits. -/
def evenTile130Idx : ℕ :=
  0x27ce9b325ca93223c68b121c283017ae

/-- The certified block outputs of tile 130, precomputed (`precomputed%`). -/
def evenTile130 : ℕ := precomputed% 45424 0xa1755f26c143362a
  computed_nat% (tileCert 19 9 20864 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 18 evenTile130Idx))

/-- The stored even tile `130` equals `tileCert` for row group `16`. Its column list
`evenTile130Idx` has length `18` in `7`-bit slots; the stride is `19`, the halving
depth `9` and the block width `20864` bits. -/
theorem evenTile130_eq : evenTile130 = tileCert 19 9 20864 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 18 evenTile130Idx) := by
  cega [fast]

/-- The column group indices of tile 131, in slots of `7` bits. -/
def evenTile131Idx : ℕ :=
  0xbf7aedcb76acd8af5aad4a74a8d0

/-- The certified block outputs of tile 131, precomputed (`precomputed%`). -/
def evenTile131 : ℕ := precomputed% 14216 0x5af5c7dd7d2345ac
  computed_nat% (tileCert 19 7 7488 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 16 evenTile131Idx))

/-- The stored even tile `131` equals `tileCert` for row group `16`. Its column list
`evenTile131Idx` has length `16` in `7`-bit slots; the stride is `19`, the halving
depth `7` and the block width `7488` bits. -/
theorem evenTile131_eq : evenTile131 = tileCert 19 7 7488 evenNodeRowE (evenGroup 16)
    (tileInput evenGroup 16 16 evenTile131Idx) := by
  cega [fast]

/-- The column group indices of tile 132, in slots of `7` bits. -/
def evenTile132Idx : ℕ :=
  0x19305cb15284c911

/-- The certified block outputs of tile 132, precomputed (`precomputed%`). -/
def evenTile132 : ℕ := precomputed% 20232 0x487b5d2be4e84468
  computed_nat% (tileCert 18 9 18624 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 9 evenTile132Idx))

/-- The stored even tile `132` equals `tileCert` for row group `17`. Its column list
`evenTile132Idx` has length `9` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile132_eq : evenTile132 = tileCert 18 9 18624 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 9 evenTile132Idx) := by
  cega [fast]

/-- The column group indices of tile 133, in slots of `7` bits. -/
def evenTile133Idx : ℕ :=
  0x911a24280f9e3a70d9a

/-- The certified block outputs of tile 133, precomputed (`precomputed%`). -/
def evenTile133 : ℕ := precomputed% 15240 0x2283180e2c4b6a24
  computed_nat% (tileCert 18 8 11712 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 11 evenTile133Idx))

/-- The stored even tile `133` equals `tileCert` for row group `17`. Its column list
`evenTile133Idx` has length `11` in `7`-bit slots; the stride is `18`, the halving
depth `8` and the block width `11712` bits. -/
theorem evenTile133_eq : evenTile133 = tileCert 18 8 11712 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 11 evenTile133Idx) := by
  cega [fast]

/-- The column group indices of tile 134, in slots of `7` bits. -/
def evenTile134Idx : ℕ :=
  0x21c282bd72d58ad529509d325

/-- The certified block outputs of tile 134, precomputed (`precomputed%`). -/
def evenTile134 : ℕ := precomputed% 32448 0x8cc029fe24a85a1c
  computed_nat% (tileCert 18 9 18624 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 14 evenTile134Idx))

/-- The stored even tile `134` equals `tileCert` for row group `17`. Its column list
`evenTile134Idx` has length `14` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile134_eq : evenTile134 = tileCert 18 9 18624 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 14 evenTile134Idx) := by
  cega [fast]

/-- The column group indices of tile 135, in slots of `7` bits. -/
def evenTile135Idx : ℕ :=
  0x58af5aad4a74a8d09f3a6cc972a4c88f1a2c4

/-- The certified block outputs of tile 135, precomputed (`precomputed%`). -/
def evenTile135 : ℕ := precomputed% 41256 0x78362c2ea638ca6c
  computed_nat% (tileCert 18 8 16320 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 21 evenTile135Idx))

/-- The stored even tile `135` equals `tileCert` for row group `17`. Its column list
`evenTile135Idx` has length `21` in `7`-bit slots; the stride is `18`, the halving
depth `8` and the block width `16320` bits. -/
theorem evenTile135_eq : evenTile135 = tileCert 18 8 16320 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 21 evenTile135Idx) := by
  cega [fast]

/-- The column group indices of tile 136, in slots of `7` bits. -/
def evenTile136Idx : ℕ :=
  0x17ef5db96ed59

/-- The certified block outputs of tile 136, precomputed (`precomputed%`). -/
def evenTile136 : ℕ := precomputed% 2040 0x5b8486e48347e4bc
  computed_nat% (tileCert 18 6 2496 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 7 evenTile136Idx))

/-- The stored even tile `136` equals `tileCert` for row group `17`. Its column list
`evenTile136Idx` has length `7` in `7`-bit slots; the stride is `18`, the halving
depth `6` and the block width `2496` bits. -/
theorem evenTile136_eq : evenTile136 = tileCert 18 6 2496 evenNodeRowE (evenGroup 17)
    (tileInput evenGroup 17 7 evenTile136Idx) := by
  cega [fast]

/-- The column group indices of tile 137, in slots of `7` bits. -/
def evenTile137Idx : ℕ :=
  0x1a3260b962a50992

/-- The certified block outputs of tile 137, precomputed (`precomputed%`). -/
def evenTile137 : ℕ := precomputed% 20088 0xb65588ce4abd3247
  computed_nat% (tileCert 18 9 18624 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 9 evenTile137Idx))

/-- The stored even tile `137` equals `tileCert` for row group `18`. Its column list
`evenTile137Idx` has length `9` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile137_eq : evenTile137 = tileCert 18 9 18624 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 9 evenTile137Idx) := by
  cega [fast]

/-- The column group indices of tile 138, in slots of `7` bits. -/
def evenTile138Idx : ℕ :=
  0x95223448501f3c74e1b

/-- The certified block outputs of tile 138, precomputed (`precomputed%`). -/
def evenTile138 : ℕ := precomputed% 13800 0xa5d8a8b1e587c09d
  computed_nat% (tileCert 18 8 10560 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 11 evenTile138Idx))

/-- The stored even tile `138` equals `tileCert` for row group `18`. Its column list
`evenTile138Idx` has length `11` in `7`-bit slots; the stride is `18`, the halving
depth `8` and the block width `10560` bits. -/
theorem evenTile138_eq : evenTile138 = tileCert 18 8 10560 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 11 evenTile138Idx) := by
  cega [fast]

/-- The column group indices of tile 139, in slots of `7` bits. -/
def evenTile139Idx : ℕ :=
  0x224385057ae5ab15aa52a13a6

/-- The certified block outputs of tile 139, precomputed (`precomputed%`). -/
def evenTile139 : ℕ := precomputed% 32304 0x6741e9145ace0ab2
  computed_nat% (tileCert 18 9 18624 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 14 evenTile139Idx))

/-- The stored even tile `139` equals `tileCert` for row group `18`. Its column list
`evenTile139Idx` has length `14` in `7`-bit slots; the stride is `18`, the halving
depth `9` and the block width `18624` bits. -/
theorem evenTile139_eq : evenTile139 = tileCert 18 9 18624 evenNodeRowE (evenGroup 18)
    (tileInput evenGroup 18 14 evenTile139Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
