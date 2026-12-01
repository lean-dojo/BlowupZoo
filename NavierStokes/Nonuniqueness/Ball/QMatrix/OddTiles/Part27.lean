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
# Tiles 307 to 318 of the odd compensation pairing

The blocks of row groups 83 to 94 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 307, in slots of `7` bits. -/
def oddTile307Idx : ℕ :=
  0x17aedcb76acd8af5aad4a6bd72d58ad529509d325

/-- The certified block outputs of tile 307, precomputed (`precomputed%`). -/
def oddTile307 : ℕ := precomputed% 6768 0x12d17ad918b7c17d
  computed_nat% (tileCert 7 6 2432 oddNodeRowE (oddGroup 83)
    (tileInput oddGroup 83 23 oddTile307Idx))

/-- The stored odd tile `307` equals `tileCert` for row group `83`. Its column list
`oddTile307Idx` has length `23` in `7`-bit slots; the stride is `7`, the halving
depth `6` and the block width `2432` bits. -/
theorem oddTile307_eq : oddTile307 = tileCert 7 6 2432 oddNodeRowE (oddGroup 83)
    (tileInput oddGroup 83 23 oddTile307Idx) := by
  cega [fast]

/-- The column group indices of tile 308, in slots of `7` bits. -/
def oddTile308Idx : ℕ :=
  0xbd76e5bb566c57ad56a2f5cb562b54a5427

/-- The certified block outputs of tile 308, precomputed (`precomputed%`). -/
def oddTile308 : ℕ := precomputed% 4176 0xdec9c49b359c732a
  computed_nat% (tileCert 6 5 1728 oddNodeRowE (oddGroup 84)
    (tileInput oddGroup 84 20 oddTile308Idx))

/-- The stored odd tile `308` equals `tileCert` for row group `84`. Its column list
`oddTile308Idx` has length `20` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem oddTile308_eq : oddTile308 = tileCert 6 5 1728 oddNodeRowE (oddGroup 84)
    (tileInput oddGroup 84 20 oddTile308Idx) := by
  cega [fast]

/-- The column group indices of tile 309, in slots of `7` bits. -/
def oddTile309Idx : ℕ :=
  0x17aedcb76acd8af5aaaf5cb562b54a5427

/-- The certified block outputs of tile 309, precomputed (`precomputed%`). -/
def oddTile309 : ℕ := precomputed% 3960 0xac6ac4716e91d80b
  computed_nat% (tileCert 6 5 1728 oddNodeRowE (oddGroup 85)
    (tileInput oddGroup 85 19 oddTile309Idx))

/-- The stored odd tile `309` equals `tileCert` for row group `85`. Its column list
`oddTile309Idx` has length `19` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem oddTile309_eq : oddTile309 = tileCert 6 5 1728 oddNodeRowE (oddGroup 85)
    (tileInput oddGroup 85 19 oddTile309Idx) := by
  cega [fast]

/-- The column group indices of tile 310, in slots of `7` bits. -/
def oddTile310Idx : ℕ :=
  0xbd76e5bb566c57acbd72d58ad529

/-- The certified block outputs of tile 310, precomputed (`precomputed%`). -/
def oddTile310 : ℕ := precomputed% 2224 0x2b3e63fe678f875e
  computed_nat% (tileCert 5 4 1152 oddNodeRowE (oddGroup 86)
    (tileInput oddGroup 86 16 oddTile310Idx))

/-- The stored odd tile `310` equals `tileCert` for row group `86`. Its column list
`oddTile310Idx` has length `16` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem oddTile310_eq : oddTile310 = tileCert 5 4 1152 oddNodeRowE (oddGroup 86)
    (tileInput oddGroup 86 16 oddTile310Idx) := by
  cega [fast]

/-- The column group indices of tile 311, in slots of `7` bits. -/
def oddTile311Idx : ℕ :=
  0x17aedcb76acd8aebd72d58ad529

/-- The certified block outputs of tile 311, precomputed (`precomputed%`). -/
def oddTile311 : ℕ := precomputed% 2080 0x1ac15e3caa75dea0
  computed_nat% (tileCert 5 4 1152 oddNodeRowE (oddGroup 87)
    (tileInput oddGroup 87 15 oddTile311Idx))

/-- The stored odd tile `311` equals `tileCert` for row group `87`. Its column list
`oddTile311Idx` has length `15` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem oddTile311_eq : oddTile311 = tileCert 5 4 1152 oddNodeRowE (oddGroup 87)
    (tileInput oddGroup 87 15 oddTile311Idx) := by
  cega [fast]

/-- The column group indices of tile 312, in slots of `7` bits. -/
def oddTile312Idx : ℕ :=
  0x17aedcb76acd85eb96ac

/-- The certified block outputs of tile 312, precomputed (`precomputed%`). -/
def oddTile312 : ℕ := precomputed% 936 0x687290c7adc0195d
  computed_nat% (tileCert 4 3 704 oddNodeRowE (oddGroup 88)
    (tileInput oddGroup 88 11 oddTile312Idx))

/-- The stored odd tile `312` equals `tileCert` for row group `88`. Its column list
`oddTile312Idx` has length `11` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem oddTile312_eq : oddTile312 = tileCert 4 3 704 oddNodeRowE (oddGroup 88)
    (tileInput oddGroup 88 11 oddTile312Idx) := by
  cega [fast]

/-- The column group indices of tile 313, in slots of `7` bits. -/
def oddTile313Idx : ℕ :=
  0x2f5db96ed595eb96ac

/-- The certified block outputs of tile 313, precomputed (`precomputed%`). -/
def oddTile313 : ℕ := precomputed% 848 0x432e8c89dad954c1
  computed_nat% (tileCert 4 3 704 oddNodeRowE (oddGroup 89)
    (tileInput oddGroup 89 10 oddTile313Idx))

/-- The stored odd tile `313` equals `tileCert` for row group `89`. Its column list
`oddTile313Idx` has length `10` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem oddTile313_eq : oddTile313 = tileCert 4 3 704 oddNodeRowE (oddGroup 89)
    (tileInput oddGroup 89 10 oddTile313Idx) := by
  cega [fast]

/-- The column group indices of tile 314, in slots of `7` bits. -/
def oddTile314Idx : ℕ :=
  0x5ebb72dda5eb96ac

/-- The certified block outputs of tile 314, precomputed (`precomputed%`). -/
def oddTile314 : ℕ := precomputed% 760 0x5223101ea74a3d7d
  computed_nat% (tileCert 4 3 704 oddNodeRowE (oddGroup 90)
    (tileInput oddGroup 90 9 oddTile314Idx))

/-- The stored odd tile `314` equals `tileCert` for row group `90`. Its column list
`oddTile314Idx` has length `9` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem oddTile314_eq : oddTile314 = tileCert 4 3 704 oddNodeRowE (oddGroup 90)
    (tileInput oddGroup 90 9 oddTile314Idx) := by
  cega [fast]

/-- The column group indices of tile 315, in slots of `7` bits. -/
def oddTile315Idx : ℕ :=
  0xbd76e5b

/-- The certified block outputs of tile 315, precomputed (`precomputed%`). -/
def oddTile315 : ℕ := precomputed% 192 0xce8c88de0fab5de6
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 91)
    (tileInput oddGroup 91 4 oddTile315Idx))

/-- The stored odd tile `315` equals `tileCert` for row group `91`. Its column list
`oddTile315Idx` has length `4` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile315_eq : oddTile315 = tileCert 3 2 384 oddNodeRowE (oddGroup 91)
    (tileInput oddGroup 91 4 oddTile315Idx) := by
  cega [fast]

/-- The column group indices of tile 316, in slots of `7` bits. -/
def oddTile316Idx : ℕ :=
  0x17aedc

/-- The certified block outputs of tile 316, precomputed (`precomputed%`). -/
def oddTile316 : ℕ := precomputed% 144 0x382846b3ffe095d9
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 92)
    (tileInput oddGroup 92 3 oddTile316Idx))

/-- The stored odd tile `316` equals `tileCert` for row group `92`. Its column list
`oddTile316Idx` has length `3` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile316_eq : oddTile316 = tileCert 3 2 384 oddNodeRowE (oddGroup 92)
    (tileInput oddGroup 92 3 oddTile316Idx) := by
  cega [fast]

/-- The column group indices of tile 317, in slots of `7` bits. -/
def oddTile317Idx : ℕ :=
  0x2f5d

/-- The certified block outputs of tile 317, precomputed (`precomputed%`). -/
def oddTile317 : ℕ := precomputed% 96 0xcef1c78eebc73e36
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 93)
    (tileInput oddGroup 93 2 oddTile317Idx))

/-- The stored odd tile `317` equals `tileCert` for row group `93`. Its column list
`oddTile317Idx` has length `2` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile317_eq : oddTile317 = tileCert 3 2 384 oddNodeRowE (oddGroup 93)
    (tileInput oddGroup 93 2 oddTile317Idx) := by
  cega [fast]

/-- The column group indices of tile 318, in slots of `7` bits. -/
def oddTile318Idx : ℕ :=
  0x5e

/-- The certified block outputs of tile 318, precomputed (`precomputed%`). -/
def oddTile318 : ℕ := precomputed% 48 0xb7332bbca7ee91e1
  computed_nat% (tileCert 3 2 384 oddNodeRowE (oddGroup 94)
    (tileInput oddGroup 94 1 oddTile318Idx))

/-- The stored odd tile `318` equals `tileCert` for row group `94`. Its column list
`oddTile318Idx` has length `1` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem oddTile318_eq : oddTile318 = tileCert 3 2 384 oddNodeRowE (oddGroup 94)
    (tileInput oddGroup 94 1 oddTile318Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
