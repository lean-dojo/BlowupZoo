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
# Tiles 250 to 259 of the even compensation pairing

The blocks of row groups 57 to 59 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 250, in slots of `7` bits. -/
def evenTile250Idx : ℕ :=
  0xb962a50992224078e1a3058a

/-- The certified block outputs of tile 250, precomputed (`precomputed%`). -/
def evenTile250 : ℕ := precomputed% 59936 0x1b4fa9aaefa39de1
  computed_nat% (tileCert 25 10 35392 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 14 evenTile250Idx))

/-- The stored even tile `250` equals `tileCert` for row group `57`. Its column list
`evenTile250Idx` has length `14` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `35392` bits. -/
theorem evenTile250_eq : evenTile250 = tileCert 25 10 35392 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 14 evenTile250Idx) := by
  cega [fast]

/-- The column group indices of tile 251, in slots of `7` bits. -/
def evenTile251Idx : ℕ :=
  0x2c56a94a84e992a446890a03e78e9c3668c98

/-- The certified block outputs of tile 251, precomputed (`precomputed%`). -/
def evenTile251 : ℕ := precomputed% 44704 0xfd6d7173ef39149e
  computed_nat% (tileCert 25 9 17792 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 21 evenTile251Idx))

/-- The stored even tile `251` equals `tileCert` for row group `57`. Its column list
`evenTile251Idx` has length `21` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `17792` bits. -/
theorem evenTile251_eq : evenTile251 = tileCert 25 9 17792 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 21 evenTile251Idx) := by
  cega [fast]

/-- The column group indices of tile 252, in slots of `7` bits. -/
def evenTile252Idx : ℕ :=
  0xab529d2a3427ce9b325ca93223c68b121c28301fbe7af1dba72bd72d

/-- The certified block outputs of tile 252, precomputed (`precomputed%`). -/
def evenTile252 : ℕ := precomputed% 144168 0x57c432780d79ba8b
  computed_nat% (tileCert 25 10 36992 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 32 evenTile252Idx))

/-- The stored even tile `252` equals `tileCert` for row group `57`. Its column list
`evenTile252Idx` has length `32` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem evenTile252_eq : evenTile252 = tileCert 25 10 36992 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 32 evenTile252Idx) := by
  cega [fast]

/-- The column group indices of tile 253, in slots of `7` bits. -/
def evenTile253Idx : ℕ :=
  0x2fdebb72ddab362bd6

/-- The certified block outputs of tile 253, precomputed (`precomputed%`). -/
def evenTile253 : ℕ := precomputed% 5840 0x5805b8832eacf290
  computed_nat% (tileCert 25 7 4992 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 10 evenTile253Idx))

/-- The stored even tile `253` equals `tileCert` for row group `57`. Its column list
`evenTile253Idx` has length `10` in `7`-bit slots; the stride is `25`, the halving
depth `7` and the block width `4992` bits. -/
theorem evenTile253_eq : evenTile253 = tileCert 25 7 4992 evenNodeRowE (evenGroup 57)
    (tileInput evenGroup 57 10 evenTile253Idx) := by
  cega [fast]

/-- The column group indices of tile 254, in slots of `7` bits. -/
def evenTile254Idx : ℕ :=
  0x64c172c54a13244480f1c3460b

/-- The certified block outputs of tile 254, precomputed (`precomputed%`). -/
def evenTile254 : ℕ := precomputed% 58920 0x0640adb219131c36
  computed_nat% (tileCert 24 9 32448 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 15 evenTile254Idx))

/-- The stored even tile `254` equals `tileCert` for row group `58`. Its column list
`evenTile254Idx` has length `15` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `32448` bits. -/
theorem evenTile254_eq : evenTile254 = tileCert 24 9 32448 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 15 evenTile254Idx) := by
  cega [fast]

/-- The column group indices of tile 255, in slots of `7` bits. -/
def evenTile255Idx : ℕ :=
  0x17ae5ab15aa52a13a64a911a24280f9e3a70d9a

/-- The certified block outputs of tile 255, precomputed (`precomputed%`). -/
def evenTile255 : ℕ := precomputed% 41040 0x59e40283e04d3f30
  computed_nat% (tileCert 24 8 15552 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 22 evenTile255Idx))

/-- The stored even tile `255` equals `tileCert` for row group `58`. Its column list
`evenTile255Idx` has length `22` in `7`-bit slots; the stride is `24`, the halving
depth `8` and the block width `15552` bits. -/
theorem evenTile255_eq : evenTile255 = tileCert 24 8 15552 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 22 evenTile255Idx) := by
  cega [fast]

/-- The column group indices of tile 256, in slots of `7` bits. -/
def evenTile256Idx : ℕ :=
  0xebb72ddab362bd6ab529d2a3427ce9b325ca93223c68b121c28301fbe7af1dba
    + 0x5 * 2 ^ 256

/-- The certified block outputs of tile 256, precomputed (`precomputed%`). -/
def evenTile256 : ℕ := precomputed% 153144 0xea316c412c4945c9
  computed_nat% (tileCert 24 10 33984 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 37 evenTile256Idx))

/-- The stored even tile `256` equals `tileCert` for row group `58`. Its column list
`evenTile256Idx` has length `37` in `7`-bit slots; the stride is `24`, the halving
depth `10` and the block width `33984` bits. -/
theorem evenTile256_eq : evenTile256 = tileCert 24 10 33984 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 37 evenTile256Idx) := by
  cega [fast]

/-- The column group indices of tile 257, in slots of `7` bits. -/
def evenTile257Idx : ℕ :=
  0x5f

/-- The certified block outputs of tile 257, precomputed (`precomputed%`). -/
def evenTile257 : ℕ := precomputed% 216 0xa029ec7ab973b442
  computed_nat% (tileCert 24 5 1728 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 1 evenTile257Idx))

/-- The stored even tile `257` equals `tileCert` for row group `58`. Its column list
`evenTile257Idx` has length `1` in `7`-bit slots; the stride is `24`, the halving
depth `5` and the block width `1728` bits. -/
theorem evenTile257_eq : evenTile257 = tileCert 24 5 1728 evenNodeRowE (evenGroup 58)
    (tileInput evenGroup 58 1 evenTile257Idx) := by
  cega [fast]

/-- The column group indices of tile 258, in slots of `7` bits. -/
def evenTile258Idx : ℕ :=
  0x68c982e58a9426488901e3868c

/-- The certified block outputs of tile 258, precomputed (`precomputed%`). -/
def evenTile258 : ℕ := precomputed% 53720 0x27f158e76c7e4d8f
  computed_nat% (tileCert 23 9 29632 evenNodeRowE (evenGroup 59)
    (tileInput evenGroup 59 15 evenTile258Idx))

/-- The stored even tile `258` equals `tileCert` for row group `59`. Its column list
`evenTile258Idx` has length `15` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `29632` bits. -/
theorem evenTile258_eq : evenTile258 = tileCert 23 9 29632 evenNodeRowE (evenGroup 59)
    (tileInput evenGroup 59 15 evenTile258Idx) := by
  cega [fast]

/-- The column group indices of tile 259, in slots of `7` bits. -/
def evenTile259Idx : ℕ :=
  0xf1daf5cb562b54a54274c95223448501f3c74e1b

/-- The certified block outputs of tile 259, precomputed (`precomputed%`). -/
def evenTile259 : ℕ := precomputed% 89240 0xf002c0894ec56018
  computed_nat% (tileCert 23 9 31104 evenNodeRowE (evenGroup 59)
    (tileInput evenGroup 59 23 evenTile259Idx))

/-- The stored even tile `259` equals `tileCert` for row group `59`. Its column list
`evenTile259Idx` has length `23` in `7`-bit slots; the stride is `23`, the halving
depth `9` and the block width `31104` bits. -/
theorem evenTile259_eq : evenTile259 = tileCert 23 9 31104 evenNodeRowE (evenGroup 59)
    (tileInput evenGroup 59 23 evenTile259Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
