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
# Tiles 212 to 218 of the odd compensation pairing

The blocks of row groups 48 to 49 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 212, in slots of `7` bits. -/
def oddTile212Idx : ℕ :=
  0xa12203860a10182

/-- The certified block outputs of tile 212, precomputed (`precomputed%`). -/
def oddTile212 : ℕ := precomputed% 69648 0x4ed60767c1207b38
  computed_nat% (tileCert 33 10 63552 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 9 oddTile212Idx))

/-- The stored odd tile `212` equals `tileCert` for row group `48`. Its column list
`oddTile212Idx` has length `9` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `63552` bits. -/
theorem oddTile212_eq : oddTile212 = tileCert 33 10 63552 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 9 oddTile212Idx) := by
  cega [fast]

/-- The column group indices of tile 213, in slots of `7` bits. -/
def oddTile213Idx : ℕ :=
  0x2c54a13244480f1c3460b

/-- The certified block outputs of tile 213, precomputed (`precomputed%`). -/
def oddTile213 : ℕ := precomputed% 67608 0x05908f5f3656c61f
  computed_nat% (tileCert 33 10 46656 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 12 oddTile213Idx))

/-- The stored odd tile `213` equals `tileCert` for row group `48`. Its column list
`oddTile213Idx` has length `12` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `46656` bits. -/
theorem oddTile213_eq : oddTile213 = tileCert 33 10 46656 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 12 oddTile213Idx) := by
  cega [fast]

/-- The column group indices of tile 214, in slots of `7` bits. -/
def oddTile214Idx : ℕ :=
  0x14274c95223448501f3c74e1b3464c17

/-- The certified block outputs of tile 214, precomputed (`precomputed%`). -/
def oddTile214 : ℕ := precomputed% 55080 0xb3b47120bbad245a
  computed_nat% (tileCert 33 9 25536 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 18 oddTile214Idx))

/-- The stored odd tile `214` equals `tileCert` for row group `48`. Its column list
`oddTile214Idx` has length `18` in `7`-bit slots; the stride is `33`, the halving
depth `9` and the block width `25536` bits. -/
theorem oddTile214_eq : oddTile214 = tileCert 33 9 25536 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 18 oddTile214Idx) := by
  cega [fast]

/-- The column group indices of tile 215, in slots of `7` bits. -/
def oddTile215Idx : ℕ :=
  0x3d78edd3970ddb3568cd93160bd72d58ad529

/-- The certified block outputs of tile 215, precomputed (`precomputed%`). -/
def oddTile215 : ℕ := precomputed% 169200 0x2a4fce12dc6fe577
  computed_nat% (tileCert 33 10 65664 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 21 oddTile215Idx))

/-- The stored odd tile `215` equals `tileCert` for row group `48`. Its column list
`oddTile215Idx` has length `21` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `65664` bits. -/
theorem oddTile215_eq : oddTile215 = tileCert 33 10 65664 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 21 oddTile215Idx) := by
  cega [fast]

/-- The column group indices of tile 216, in slots of `7` bits. -/
def oddTile216Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce9b325ca93223c68b121c28301fbe

/-- The certified block outputs of tile 216, precomputed (`precomputed%`). -/
def oddTile216 : ℕ := precomputed% 153120 0x05586755206566cd
  computed_nat% (tileCert 33 10 38208 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 33 oddTile216Idx))

/-- The stored odd tile `216` equals `tileCert` for row group `48`. Its column list
`oddTile216Idx` has length `33` in `7`-bit slots; the stride is `33`, the halving
depth `10` and the block width `38208` bits. -/
theorem oddTile216_eq : oddTile216 = tileCert 33 10 38208 oddNodeRowE (oddGroup 48)
    (tileInput oddGroup 48 33 oddTile216Idx) := by
  cega [fast]

/-- The column group indices of tile 217, in slots of `7` bits. -/
def oddTile217Idx : ℕ :=
  0xb14244070c14203

/-- The certified block outputs of tile 217, precomputed (`precomputed%`). -/
def oddTile217 : ℕ := precomputed% 65240 0x4c4f33da1b2ae167
  computed_nat% (tileCert 32 10 59584 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 9 oddTile217Idx))

/-- The stored odd tile `217` equals `tileCert` for row group `49`. Its column list
`oddTile217Idx` has length `9` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `59584` bits. -/
theorem oddTile217_eq : oddTile217 = tileCert 32 10 59584 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 9 oddTile217Idx) := by
  cega [fast]

/-- The column group indices of tile 218, in slots of `7` bits. -/
def oddTile218Idx : ℕ :=
  0x2e58a9426488901e3868c

/-- The certified block outputs of tile 218, precomputed (`precomputed%`). -/
def oddTile218 : ℕ := precomputed% 62496 0x595472093f9c75e7
  computed_nat% (tileCert 32 10 43200 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 12 oddTile218Idx))

/-- The stored odd tile `218` equals `tileCert` for row group `49`. Its column list
`oddTile218Idx` has length `12` in `7`-bit slots; the stride is `32`, the halving
depth `10` and the block width `43200` bits. -/
theorem oddTile218_eq : oddTile218 = tileCert 32 10 43200 oddNodeRowE (oddGroup 49)
    (tileInput oddGroup 49 12 oddTile218Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
