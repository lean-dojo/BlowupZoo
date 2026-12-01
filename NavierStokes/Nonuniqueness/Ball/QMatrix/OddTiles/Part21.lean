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
# Tiles 242 to 250 of the odd compensation pairing

The blocks of row groups 54 to 56 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 242, in slots of `7` bits. -/
def oddTile242Idx : ℕ :=
  0x12a446890a03e78e9c3668c982e58a94

/-- The certified block outputs of tile 242, precomputed (`precomputed%`). -/
def oddTile242 : ℕ := precomputed% 56376 0xa225f8996e1f35a4
  computed_nat% (tileCert 27 9 26112 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 18 oddTile242Idx))

/-- The stored odd tile `242` equals `tileCert` for row group `54`. Its column list
`oddTile242Idx` has length `18` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `26112` bits. -/
theorem oddTile242_eq : oddTile242 = tileCert 27 9 26112 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 18 oddTile242Idx) := by
  cega [fast]

/-- The column group indices of tile 243, in slots of `7` bits. -/
def oddTile243Idx : ℕ :=
  0x44870a0c07ef9ebc76e9cb86ed97ae5ab15aa52a13a6

/-- The certified block outputs of tile 243, precomputed (`precomputed%`). -/
def oddTile243 : ℕ := precomputed% 133224 0xf0367aced584fefa
  computed_nat% (tileCert 27 10 43392 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 25 oddTile243Idx))

/-- The stored odd tile `243` equals `tileCert` for row group `54`. Its column list
`oddTile243Idx` has length `25` in `7`-bit slots; the stride is `27`, the halving
depth `10` and the block width `43392` bits. -/
theorem oddTile243_eq : oddTile243 = tileCert 27 10 43392 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 25 oddTile243Idx) := by
  cega [fast]

/-- The column group indices of tile 244, in slots of `7` bits. -/
def oddTile244Idx : ℕ :=
  0x2f5db96ed59b15eb55a94e951a13e74d992e549911e345

/-- The certified block outputs of tile 244, precomputed (`precomputed%`). -/
def oddTile244 : ℕ := precomputed% 71040 0x8039a281b2f61933
  computed_nat% (tileCert 27 9 22656 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 26 oddTile244Idx))

/-- The stored odd tile `244` equals `tileCert` for row group `54`. Its column list
`oddTile244Idx` has length `26` in `7`-bit slots; the stride is `27`, the halving
depth `9` and the block width `22656` bits. -/
theorem oddTile244_eq : oddTile244 = tileCert 27 9 22656 oddNodeRowE (oddGroup 54)
    (tileInput oddGroup 54 26 oddTile244Idx) := by
  cega [fast]

/-- The column group indices of tile 245, in slots of `7` bits. -/
def oddTile245Idx : ℕ :=
  0x15284c911203c70d182c509

/-- The certified block outputs of tile 245, precomputed (`precomputed%`). -/
def oddTile245 : ℕ := precomputed% 60632 0xd50f7f440c2d11ac
  computed_nat% (tileCert 26 10 38464 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 13 oddTile245Idx))

/-- The stored odd tile `245` equals `tileCert` for row group `55`. Its column list
`oddTile245Idx` has length `13` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `38464` bits. -/
theorem oddTile245_eq : oddTile245 = tileCert 26 10 38464 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 13 oddTile245Idx) := by
  cega [fast]

/-- The column group indices of tile 246, in slots of `7` bits. -/
def oddTile246Idx : ℕ :=
  0xa13a64a911a24280f9e3a70d9a3260b96

/-- The certified block outputs of tile 246, precomputed (`precomputed%`). -/
def oddTile246 : ℕ := precomputed% 49752 0x84361bd78aef4880
  computed_nat% (tileCert 26 9 21824 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 19 oddTile246Idx))

/-- The stored odd tile `246` equals `tileCert` for row group `55`. Its column list
`oddTile246Idx` has length `19` in `7`-bit slots; the stride is `26`, the halving
depth `9` and the block width `21824` bits. -/
theorem oddTile246_eq : oddTile246 = tileCert 26 9 21824 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 19 oddTile246Idx) := by
  cega [fast]

/-- The column group indices of tile 247, in slots of `7` bits. -/
def oddTile247Idx : ℕ :=
  0x972a4c88f1a2c4870a0c07ef9ebc76e9cb86ebd72d58ad529

/-- The certified block outputs of tile 247, precomputed (`precomputed%`). -/
def oddTile247 : ℕ := precomputed% 137328 0x3656b303ecfab722
  computed_nat% (tileCert 26 10 40128 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 28 oddTile247Idx))

/-- The stored odd tile `247` equals `tileCert` for row group `55`. Its column list
`oddTile247Idx` has length `28` in `7`-bit slots; the stride is `26`, the halving
depth `10` and the block width `40128` bits. -/
theorem oddTile247_eq : oddTile247 = tileCert 26 10 40128 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 28 oddTile247Idx) := by
  cega [fast]

/-- The column group indices of tile 248, in slots of `7` bits. -/
def oddTile248Idx : ℕ :=
  0x17aedcb76acd8af5aad4a74a8d09f3a6cc

/-- The certified block outputs of tile 248, precomputed (`precomputed%`). -/
def oddTile248 : ℕ := precomputed% 30616 0xc9a80a805a58b03f
  computed_nat% (tileCert 26 8 13504 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 19 oddTile248Idx))

/-- The stored odd tile `248` equals `tileCert` for row group `55`. Its column list
`oddTile248Idx` has length `19` in `7`-bit slots; the stride is `26`, the halving
depth `8` and the block width `13504` bits. -/
theorem oddTile248_eq : oddTile248 = tileCert 26 8 13504 oddNodeRowE (oddGroup 55)
    (tileInput oddGroup 55 19 oddTile248Idx) := by
  cega [fast]

/-- The column group indices of tile 249, in slots of `7` bits. -/
def oddTile249Idx : ℕ :=
  0xc172c54a13244480f1c3460b

/-- The certified block outputs of tile 249, precomputed (`precomputed%`). -/
def oddTile249 : ℕ := precomputed% 59936 0xe3901c4df26caff6
  computed_nat% (tileCert 25 10 35392 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 14 oddTile249Idx))

/-- The stored odd tile `249` equals `tileCert` for row group `56`. Its column list
`oddTile249Idx` has length `14` in `7`-bit slots; the stride is `25`, the halving
depth `10` and the block width `35392` bits. -/
theorem oddTile249_eq : oddTile249 = tileCert 25 10 35392 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 14 oddTile249Idx) := by
  cega [fast]

/-- The column group indices of tile 250, in slots of `7` bits. -/
def oddTile250Idx : ℕ :=
  0x2d58ad529509d325488d121407cf1d386cd19

/-- The certified block outputs of tile 250, precomputed (`precomputed%`). -/
def oddTile250 : ℕ := precomputed% 44704 0x01dd0bee99e7d1b5
  computed_nat% (tileCert 25 9 17792 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 21 oddTile250Idx))

/-- The stored odd tile `250` equals `tileCert` for row group `56`. Its column list
`oddTile250Idx` has length `21` in `7`-bit slots; the stride is `25`, the halving
depth `9` and the block width `17792` bits. -/
theorem oddTile250_eq : oddTile250 = tileCert 25 9 17792 oddNodeRowE (oddGroup 56)
    (tileInput oddGroup 56 21 oddTile250Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
