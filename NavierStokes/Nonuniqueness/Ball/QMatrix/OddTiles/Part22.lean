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
# Tiles 251 to 259 of the odd compensation pairing

The blocks of row groups 56 to 58 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 251, in slots of `7` bits. -/
def oddTile251Idx : ℕ :=
  0xab529d2a3427ce9b325ca93223c68b121c28301fbe7af1dba72e17ae

/-- The certified block outputs of tile 251, precomputed (`precomputed%`). -/
def oddTile251 : ℕ := precomputed% 144168 0xe80d91f5587b7809
  computed_nat% (tileCert 25 10 36992 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 32 oddTile251Idx))

/-- The stored odd tile `251` equals `tileCert` for row group `56`. Its column list
`oddTile251Idx` has length `32` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem oddTile251_eq : oddTile251 = tileCert 25 10 36992 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 32 oddTile251Idx) := by
  cega [fast]

/-- The column group indices of tile 252, in slots of `7` bits. -/
def oddTile252Idx : ℕ :=
  0x5ebb72ddab362bd6

/-- The certified block outputs of tile 252, precomputed (`precomputed%`). -/
def oddTile252 : ℕ := precomputed% 5216 0xb717f09eec6987a3
  computed_nat% (tileCert 25 7 4992 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 9 oddTile252Idx))

/-- The stored odd tile `252` equals `tileCert` for row group `56`. Its column list
`oddTile252Idx` has length `9` in `7`-bit slots; the stride is `25`, the halving
depth `7` and the block width `4992` bits. -/
theorem oddTile252_eq : oddTile252 = tileCert 25 7 4992 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 9 oddTile252Idx) := by
  cega [fast]

/-- The column group indices of tile 253, in slots of `7` bits. -/
def oddTile253Idx : ℕ :=
  0xc172c54a13244480f1c3460b

/-- The certified block outputs of tile 253, precomputed (`precomputed%`). -/
def oddTile253 : ℕ := precomputed% 59936 0x2d4f9edd7eeb63be
  computed_nat% (tileCert 25 10 35392 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 14 oddTile253Idx))

/-- The stored odd tile `253` equals `tileCert` for row group `57`. Its column list
`oddTile253Idx` has length `14` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `35392` bits. -/
theorem oddTile253_eq : oddTile253 = tileCert 25 10 35392 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 14 oddTile253Idx) := by
  cega [fast]

/-- The column group indices of tile 254, in slots of `7` bits. -/
def oddTile254Idx : ℕ :=
  0x2d58ad529509d325488d121407cf1d386cd19

/-- The certified block outputs of tile 254, precomputed (`precomputed%`). -/
def oddTile254 : ℕ := precomputed% 44704 0x31f8bcf4cde1d303
  computed_nat% (tileCert 25 9 17792 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 21 oddTile254Idx))

/-- The stored odd tile `254` equals `tileCert` for row group `57`. Its column list
`oddTile254Idx` has length `21` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `17792` bits. -/
theorem oddTile254_eq : oddTile254 = tileCert 25 9 17792 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 21 oddTile254Idx) := by
  cega [fast]

/-- The column group indices of tile 255, in slots of `7` bits. -/
def oddTile255Idx : ℕ :=
  0x57ad56a53a54684f9d3664b95264478d16243850603f7cf5e3b74e57ae

/-- The certified block outputs of tile 255, precomputed (`precomputed%`). -/
def oddTile255 : ℕ := precomputed% 148592 0x90952f4ead22e10c
  computed_nat% (tileCert 25 10 36992 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 33 oddTile255Idx))

/-- The stored odd tile `255` equals `tileCert` for row group `57`. Its column list
`oddTile255Idx` has length `33` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem oddTile255_eq : oddTile255 = tileCert 25 10 36992 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 33 oddTile255Idx) := by
  cega [fast]

/-- The column group indices of tile 256, in slots of `7` bits. -/
def oddTile256Idx : ℕ :=
  0x17aedcb76acd8

/-- The certified block outputs of tile 256, precomputed (`precomputed%`). -/
def oddTile256 : ℕ := precomputed% 2768 0x7099c0fcf78b8dbe
  computed_nat% (tileCert 25 6 3392 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 7 oddTile256Idx))

/-- The stored odd tile `256` equals `tileCert` for row group `57`. Its column list
`oddTile256Idx` has length `7` in `7`-bit slots; the stride is `25`, the halving
depth `6` and the block width `3392` bits. -/
theorem oddTile256_eq : oddTile256 = tileCert 25 6 3392 oddNodeRowE (oddGroup 57)
    (tileInput oddGroup 57 7 oddTile256Idx) := by
  cega [fast]

/-- The column group indices of tile 257, in slots of `7` bits. -/
def oddTile257Idx : ℕ :=
  0x68c982e58a9426488901e3868c

/-- The certified block outputs of tile 257, precomputed (`precomputed%`). -/
def oddTile257 : ℕ := precomputed% 58728 0xc0cdef5918ca3ec2
  computed_nat% (tileCert 24 9 32448 oddNodeRowE (oddGroup 58)
    (tileInput oddGroup 58 15 oddTile257Idx))

/-- The stored odd tile `257` equals `tileCert` for row group `58`. Its column list
`oddTile257Idx` has length `15` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `32448` bits. -/
theorem oddTile257_eq : oddTile257 = tileCert 24 9 32448 oddNodeRowE (oddGroup 58)
    (tileInput oddGroup 58 15 oddTile257Idx) := by
  cega [fast]

/-- The column group indices of tile 258, in slots of `7` bits. -/
def oddTile258Idx : ℕ :=
  0xedd2f5cb562b54a54274c95223448501f3c74e1b

/-- The certified block outputs of tile 258, precomputed (`precomputed%`). -/
def oddTile258 : ℕ := precomputed% 97512 0x8732f504cb255100
  computed_nat% (tileCert 24 10 33984 oddNodeRowE (oddGroup 58)
    (tileInput oddGroup 58 23 oddTile258Idx))

/-- The stored odd tile `258` equals `tileCert` for row group `58`. Its column list
`oddTile258Idx` has length `23` in `7`-bit slots; the stride is `24`, the halving
depth `10` and the block width `33984` bits. -/
theorem oddTile258_eq : oddTile258 = tileCert 24 10 33984 oddNodeRowE (oddGroup 58)
    (tileInput oddGroup 58 23 oddTile258Idx) := by
  cega [fast]

/-- The column group indices of tile 259, in slots of `7` bits. -/
def oddTile259Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc

/-- The certified block outputs of tile 259, precomputed (`precomputed%`). -/
def oddTile259 : ℕ := precomputed% 131592 0xf4c5ff235530dae3
  computed_nat% (tileCert 24 9 30912 oddNodeRowE (oddGroup 58)
    (tileInput oddGroup 58 35 oddTile259Idx))

/-- The stored odd tile `259` equals `tileCert` for row group `58`. Its column list
`oddTile259Idx` has length `35` in `7`-bit slots; the stride is `24`, the halving
depth `9` and the block width `30912` bits. -/
theorem oddTile259_eq : oddTile259 = tileCert 24 9 30912 oddNodeRowE (oddGroup 58)
    (tileInput oddGroup 58 35 oddTile259Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
