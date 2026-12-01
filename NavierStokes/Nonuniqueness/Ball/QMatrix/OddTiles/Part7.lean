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
# Tiles 79 to 90 of the odd compensation pairing

The blocks of row groups 8 to 9 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 79, in slots of `7` bits. -/
def oddTile79Idx : ℕ :=
  0x50992224078e

/-- The certified block outputs of tile 79, precomputed (`precomputed%`). -/
def oddTile79 : ℕ := precomputed% 27000 0x321012c9b7159d2e
  computed_nat% (tileCert 26 9 31808 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 7 oddTile79Idx))

/-- The stored odd tile `79` equals `tileCert` for row group `8`. Its column list
`oddTile79Idx` has length `7` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `31808` bits. -/
theorem oddTile79_eq : oddTile79 = tileCert 26 9 31808 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 7 oddTile79Idx) := by
  cega [fast]

/-- The column group indices of tile 80, in slots of `7` bits. -/
def oddTile80Idx : ℕ :=
  0x386cd19305cb15

/-- The certified block outputs of tile 80, precomputed (`precomputed%`). -/
def oddTile80 : ℕ := precomputed% 22448 0x6d2d111158b63f4e
  computed_nat% (tileCert 26 9 23488 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 8 oddTile80Idx))

/-- The stored odd tile `80` equals `tileCert` for row group `8`. Its column list
`oddTile80Idx` has length `8` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `23488` bits. -/
theorem oddTile80_eq : oddTile80 = tileCert 26 9 23488 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 8 oddTile80Idx) := by
  cega [fast]

/-- The column group indices of tile 81, in slots of `7` bits. -/
def oddTile81Idx : ℕ :=
  0x1325488d121407cf1d

/-- The certified block outputs of tile 81, precomputed (`precomputed%`). -/
def oddTile81 : ℕ := precomputed% 17920 0x5cf9f20664dc3539
  computed_nat% (tileCert 26 8 15168 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 10 oddTile81Idx))

/-- The stored odd tile `81` equals `tileCert` for row group `8`. Its column list
`oddTile81Idx` has length `10` in `7`-bit slots; the stride is `26`, the halving
depth `8` and the block width `15168` bits. -/
theorem oddTile81_eq : oddTile81 = tileCert 26 8 15168 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 10 oddTile81Idx) := by
  cega [fast]

/-- The column group indices of tile 82, in slots of `7` bits. -/
def oddTile82Idx : ℕ :=
  0x72e1baf5cb562b54a5427

/-- The certified block outputs of tile 82, precomputed (`precomputed%`). -/
def oddTile82 : ℕ := precomputed% 59984 0x3a8096403d90aee5
  computed_nat% (tileCert 26 10 40128 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 12 oddTile82Idx))

/-- The stored odd tile `82` equals `tileCert` for row group `8`. Its column list
`oddTile82Idx` has length `12` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `40128` bits. -/
theorem oddTile82_eq : oddTile82 = tileCert 26 10 40128 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 12 oddTile82Idx) := by
  cega [fast]

/-- The column group indices of tile 83, in slots of `7` bits. -/
def oddTile83Idx : ℕ :=
  0x23c68b121c28301fbe7af1dba

/-- The certified block outputs of tile 83, precomputed (`precomputed%`). -/
def oddTile83 : ℕ := precomputed% 62320 0xdda51360cce2e688
  computed_nat% (tileCert 26 10 36800 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 14 oddTile83Idx))

/-- The stored odd tile `83` equals `tileCert` for row group `8`. Its column list
`oddTile83Idx` has length `14` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `36800` bits. -/
theorem oddTile83_eq : oddTile83 = tileCert 26 10 36800 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 14 oddTile83Idx) := by
  cega [fast]

/-- The column group indices of tile 84, in slots of `7` bits. -/
def oddTile84Idx : ℕ :=
  0x5cb76acd8af5aad4a74a8d09f3a6cc972a4c8

/-- The certified block outputs of tile 84, precomputed (`precomputed%`). -/
def oddTile84 : ℕ := precomputed% 46472 0xeb327cce56cff889
  computed_nat% (tileCert 26 9 18496 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 21 oddTile84Idx))

/-- The stored odd tile `84` equals `tileCert` for row group `8`. Its column list
`oddTile84Idx` has length `21` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `18496` bits. -/
theorem oddTile84_eq : oddTile84 = tileCert 26 9 18496 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 21 oddTile84Idx) := by
  cega [fast]

/-- The column group indices of tile 85, in slots of `7` bits. -/
def oddTile85Idx : ℕ :=
  0x2f5d

/-- The certified block outputs of tile 85, precomputed (`precomputed%`). -/
def oddTile85 : ℕ := precomputed% 464 0xb449720412bd4453
  computed_nat% (tileCert 26 5 1856 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 2 oddTile85Idx))

/-- The stored odd tile `85` equals `tileCert` for row group `8`. Its column list
`oddTile85Idx` has length `2` in `7`-bit slots; the stride is `26`, the halving
depth `5` and the block width `1856` bits. -/
theorem oddTile85_eq : oddTile85 = tileCert 26 5 1856 oddNodeRowE (oddGroup 8)
    (tileInput oddGroup 8 2 oddTile85Idx) := by
  cega [fast]

/-- The column group indices of tile 86, in slots of `7` bits. -/
def oddTile86Idx : ℕ :=
  0x70d182c509

/-- The certified block outputs of tile 86, precomputed (`precomputed%`). -/
def oddTile86 : ℕ := precomputed% 26944 0x078e06fc73c9852b
  computed_nat% (tileCert 25 10 36992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 6 oddTile86Idx))

/-- The stored odd tile `86` equals `tileCert` for row group `9`. Its column list
`oddTile86Idx` has length `6` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem oddTile86_eq : oddTile86 = tileCert 25 10 36992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 6 oddTile86Idx) := by
  cega [fast]

/-- The column group indices of tile 87, in slots of `7` bits. -/
def oddTile87Idx : ℕ :=
  0x54a13244480f

/-- The certified block outputs of tile 87, precomputed (`precomputed%`). -/
def oddTile87 : ℕ := precomputed% 24568 0xe2bb98c72294e706
  computed_nat% (tileCert 25 9 28992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 7 oddTile87Idx))

/-- The stored odd tile `87` equals `tileCert` for row group `9`. Its column list
`oddTile87Idx` has length `7` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `28992` bits. -/
theorem oddTile87_eq : oddTile87 = tileCert 25 9 28992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 7 oddTile87Idx) := by
  cega [fast]

/-- The column group indices of tile 88, in slots of `7` bits. -/
def oddTile88Idx : ℕ :=
  0x3a70d9a3260b96

/-- The certified block outputs of tile 88, precomputed (`precomputed%`). -/
def oddTile88 : ℕ := precomputed% 20192 0x8ae65988b019a92d
  computed_nat% (tileCert 25 9 20992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 8 oddTile88Idx))

/-- The stored odd tile `88` equals `tileCert` for row group `9`. Its column list
`oddTile88Idx` has length `8` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `20992` bits. -/
theorem oddTile88_eq : oddTile88 = tileCert 25 9 20992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 8 oddTile88Idx) := by
  cega [fast]

/-- The column group indices of tile 89, in slots of `7` bits. -/
def oddTile89Idx : ℕ :=
  0x13a64a911a24280f9e

/-- The certified block outputs of tile 89, precomputed (`precomputed%`). -/
def oddTile89 : ℕ := precomputed% 15240 0xb6e1f03e6f32d859
  computed_nat% (tileCert 25 8 12992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 10 oddTile89Idx))

/-- The stored odd tile `89` equals `tileCert` for row group `9`. Its column list
`oddTile89Idx` has length `10` in `7`-bit slots; the stride is `25`, the halving
depth `8` and the block width `12992` bits. -/
theorem oddTile89_eq : oddTile89 = tileCert 25 8 12992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 10 oddTile89Idx) := by
  cega [fast]

/-- The column group indices of tile 90, in slots of `7` bits. -/
def oddTile90Idx : ℕ :=
  0x76e9cb85eb96ac56a94a8

/-- The certified block outputs of tile 90, precomputed (`precomputed%`). -/
def oddTile90 : ℕ := precomputed% 55088 0x287d3c2d77f902f9
  computed_nat% (tileCert 25 10 36992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 12 oddTile90Idx))

/-- The stored odd tile `90` equals `tileCert` for row group `9`. Its column list
`oddTile90Idx` has length `12` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `36992` bits. -/
theorem oddTile90_eq : oddTile90 = tileCert 25 10 36992 oddNodeRowE (oddGroup 9)
    (tileInput oddGroup 9 12 oddTile90Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
