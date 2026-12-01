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
# Tiles 307 to 318 of the even compensation pairing

The blocks of row groups 84 to 95 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 307, in slots of `7` bits. -/
def evenTile307Idx : ℕ :=
  0x2fdebb72ddab362bd6ab517ae5ab15aa52a13a6

/-- The certified block outputs of tile 307, precomputed (`precomputed%`). -/
def evenTile307 : ℕ := precomputed% 4608 0x5f74d16b29cb367b
  computed_nat% (tileCert 6 5 1728 evenNodeRowE (evenGroup 84)
    (tileInput evenGroup 84 22 evenTile307Idx))

/-- The stored even tile `307` equals `tileCert` for row group `84`. Its column list
`evenTile307Idx` has length `22` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem evenTile307_eq : evenTile307 = tileCert 6 5 1728 evenNodeRowE (evenGroup 84)
    (tileInput evenGroup 84 22 evenTile307Idx) := by
  cega [fast]

/-- The column group indices of tile 308, in slots of `7` bits. -/
def evenTile308Idx : ℕ :=
  0x5fbd76e5bb566c57ad557ae5ab15aa52a13a6

/-- The certified block outputs of tile 308, precomputed (`precomputed%`). -/
def evenTile308 : ℕ := precomputed% 4392 0x9711d0eba2a53809
  computed_nat% (tileCert 6 5 1728 evenNodeRowE (evenGroup 85)
    (tileInput evenGroup 85 21 evenTile308Idx))

/-- The stored even tile `308` equals `tileCert` for row group `85`. Its column list
`evenTile308Idx` has length `21` in `7`-bit slots; the stride is `6`, the halving
depth `5` and the block width `1728` bits. -/
theorem evenTile308_eq : evenTile308 = tileCert 6 5 1728 evenNodeRowE (evenGroup 85)
    (tileInput evenGroup 85 21 evenTile308Idx) := by
  cega [fast]

/-- The column group indices of tile 309, in slots of `7` bits. -/
def evenTile309Idx : ℕ :=
  0x5fbd76e5bb566c57acbd72d58ad529

/-- The certified block outputs of tile 309, precomputed (`precomputed%`). -/
def evenTile309 : ℕ := precomputed% 2368 0xfc807dbaafaa70c9
  computed_nat% (tileCert 5 4 1152 evenNodeRowE (evenGroup 86)
    (tileInput evenGroup 86 17 evenTile309Idx))

/-- The stored even tile `309` equals `tileCert` for row group `86`. Its column list
`evenTile309Idx` has length `17` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem evenTile309_eq : evenTile309 = tileCert 5 4 1152 evenNodeRowE (evenGroup 86)
    (tileInput evenGroup 86 17 evenTile309Idx) := by
  cega [fast]

/-- The column group indices of tile 310, in slots of `7` bits. -/
def evenTile310Idx : ℕ :=
  0xbf7aedcb76acd8aebd72d58ad529

/-- The certified block outputs of tile 310, precomputed (`precomputed%`). -/
def evenTile310 : ℕ := precomputed% 2224 0xbef64427378c9d70
  computed_nat% (tileCert 5 4 1152 evenNodeRowE (evenGroup 87)
    (tileInput evenGroup 87 16 evenTile310Idx))

/-- The stored even tile `310` equals `tileCert` for row group `87`. Its column list
`evenTile310Idx` has length `16` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem evenTile310_eq : evenTile310 = tileCert 5 4 1152 evenNodeRowE (evenGroup 87)
    (tileInput evenGroup 87 16 evenTile310Idx) := by
  cega [fast]

/-- The column group indices of tile 311, in slots of `7` bits. -/
def evenTile311Idx : ℕ :=
  0x17ef5db96ed59b0bd72d58ad529

/-- The certified block outputs of tile 311, precomputed (`precomputed%`). -/
def evenTile311 : ℕ := precomputed% 2080 0x318301e325f3f0fc
  computed_nat% (tileCert 5 4 1152 evenNodeRowE (evenGroup 88)
    (tileInput evenGroup 88 15 evenTile311Idx))

/-- The stored even tile `311` equals `tileCert` for row group `88`. Its column list
`evenTile311Idx` has length `15` in `7`-bit slots; the stride is `5`, the halving
depth `4` and the block width `1152` bits. -/
theorem evenTile311_eq : evenTile311 = tileCert 5 4 1152 evenNodeRowE (evenGroup 88)
    (tileInput evenGroup 88 15 evenTile311Idx) := by
  cega [fast]

/-- The column group indices of tile 312, in slots of `7` bits. -/
def evenTile312Idx : ℕ :=
  0xbf7aedcb76acaf5cb562b

/-- The certified block outputs of tile 312, precomputed (`precomputed%`). -/
def evenTile312 : ℕ := precomputed% 1024 0x4c8675ce63e49dbd
  computed_nat% (tileCert 4 3 704 evenNodeRowE (evenGroup 89)
    (tileInput evenGroup 89 12 evenTile312Idx))

/-- The stored even tile `312` equals `tileCert` for row group `89`. Its column list
`evenTile312Idx` has length `12` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem evenTile312_eq : evenTile312 = tileCert 4 3 704 evenNodeRowE (evenGroup 89)
    (tileInput evenGroup 89 12 evenTile312Idx) := by
  cega [fast]

/-- The column group indices of tile 313, in slots of `7` bits. -/
def evenTile313Idx : ℕ :=
  0x17ef5db96ed2f5cb562b

/-- The certified block outputs of tile 313, precomputed (`precomputed%`). -/
def evenTile313 : ℕ := precomputed% 936 0x892a3999bc7980e7
  computed_nat% (tileCert 4 3 704 evenNodeRowE (evenGroup 90)
    (tileInput evenGroup 90 11 evenTile313Idx))

/-- The stored even tile `313` equals `tileCert` for row group `90`. Its column list
`evenTile313Idx` has length `11` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem evenTile313_eq : evenTile313 = tileCert 4 3 704 evenNodeRowE (evenGroup 90)
    (tileInput evenGroup 90 11 evenTile313Idx) := by
  cega [fast]

/-- The column group indices of tile 314, in slots of `7` bits. -/
def evenTile314Idx : ℕ :=
  0x2fdebb72daf5cb562b

/-- The certified block outputs of tile 314, precomputed (`precomputed%`). -/
def evenTile314 : ℕ := precomputed% 848 0x78afb53d31c37a53
  computed_nat% (tileCert 4 3 704 evenNodeRowE (evenGroup 91)
    (tileInput evenGroup 91 10 evenTile314Idx))

/-- The stored even tile `314` equals `tileCert` for row group `91`. Its column list
`evenTile314Idx` has length `10` in `7`-bit slots; the stride is `4`, the halving
depth `3` and the block width `704` bits. -/
theorem evenTile314_eq : evenTile314 = tileCert 4 3 704 evenNodeRowE (evenGroup 91)
    (tileInput evenGroup 91 10 evenTile314Idx) := by
  cega [fast]

/-- The column group indices of tile 315, in slots of `7` bits. -/
def evenTile315Idx : ℕ :=
  0xbf7aedc

/-- The certified block outputs of tile 315, precomputed (`precomputed%`). -/
def evenTile315 : ℕ := precomputed% 192 0x17a8e2ecb8c99e66
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 92)
    (tileInput evenGroup 92 4 evenTile315Idx))

/-- The stored even tile `315` equals `tileCert` for row group `92`. Its column list
`evenTile315Idx` has length `4` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile315_eq : evenTile315 = tileCert 3 2 384 evenNodeRowE (evenGroup 92)
    (tileInput evenGroup 92 4 evenTile315Idx) := by
  cega [fast]

/-- The column group indices of tile 316, in slots of `7` bits. -/
def evenTile316Idx : ℕ :=
  0x17ef5d

/-- The certified block outputs of tile 316, precomputed (`precomputed%`). -/
def evenTile316 : ℕ := precomputed% 144 0x8561397aa1cf6ff3
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 93)
    (tileInput evenGroup 93 3 evenTile316Idx))

/-- The stored even tile `316` equals `tileCert` for row group `93`. Its column list
`evenTile316Idx` has length `3` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile316_eq : evenTile316 = tileCert 3 2 384 evenNodeRowE (evenGroup 93)
    (tileInput evenGroup 93 3 evenTile316Idx) := by
  cega [fast]

/-- The column group indices of tile 317, in slots of `7` bits. -/
def evenTile317Idx : ℕ :=
  0x2fde

/-- The certified block outputs of tile 317, precomputed (`precomputed%`). -/
def evenTile317 : ℕ := precomputed% 96 0xbb010367f0cbece6
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 94)
    (tileInput evenGroup 94 2 evenTile317Idx))

/-- The stored even tile `317` equals `tileCert` for row group `94`. Its column list
`evenTile317Idx` has length `2` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile317_eq : evenTile317 = tileCert 3 2 384 evenNodeRowE (evenGroup 94)
    (tileInput evenGroup 94 2 evenTile317Idx) := by
  cega [fast]

/-- The column group indices of tile 318, in slots of `7` bits. -/
def evenTile318Idx : ℕ :=
  0x5f

/-- The certified block outputs of tile 318, precomputed (`precomputed%`). -/
def evenTile318 : ℕ := precomputed% 48 0x2f05be7e4cdd6817
  computed_nat% (tileCert 3 2 384 evenNodeRowE (evenGroup 95)
    (tileInput evenGroup 95 1 evenTile318Idx))

/-- The stored even tile `318` equals `tileCert` for row group `95`. Its column list
`evenTile318Idx` has length `1` in `7`-bit slots; the stride is `3`, the halving
depth `2` and the block width `384` bits. -/
theorem evenTile318_eq : evenTile318 = tileCert 3 2 384 evenNodeRowE (evenGroup 95)
    (tileInput evenGroup 95 1 evenTile318Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
