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
# Tiles 163 to 176 of the odd compensation pairing

The blocks of row groups 23 to 27 against their column groups, one tile after the other.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The column group indices of tile 163, in slots of `7` bits. -/
def oddTile163Idx : ℕ :=
  0x16ed59b15eb55a94e951a13e74d992e549911e32f

/-- The certified block outputs of tile 163, precomputed (`precomputed%`). -/
def oddTile163 : ℕ := precomputed% 30232 0x03deb8fe0f5b1556
  computed_nat% (tileCert 14 8 10944 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 23 oddTile163Idx))

/-- The stored odd tile `163` equals `tileCert` for row group `23`. Its column list
`oddTile163Idx` has length `23` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile163_eq : oddTile163 = tileCert 14 8 10944 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 23 oddTile163Idx) := by
  cega [fast]

/-- The column group indices of tile 164, in slots of `7` bits. -/
def oddTile164Idx : ℕ :=
  0x17aedc

/-- The certified block outputs of tile 164, precomputed (`precomputed%`). -/
def oddTile164 : ℕ := precomputed% 408 0x94e4984708369264
  computed_nat% (tileCert 14 4 1088 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 3 oddTile164Idx))

/-- The stored odd tile `164` equals `tileCert` for row group `23`. Its column list
`oddTile164Idx` has length `3` in `7`-bit slots; the stride is `14`, the halving
depth `4` and the block width `1088` bits. -/
theorem oddTile164_eq : oddTile164 = tileCert 14 4 1088 oddNodeRowE (oddGroup 23)
    (tileInput oddGroup 23 3 oddTile164Idx) := by
  cega [fast]

/-- The column group indices of tile 165, in slots of `7` bits. -/
def oddTile165Idx : ℕ :=
  0x890a03e78e9c3668c98

/-- The certified block outputs of tile 165, precomputed (`precomputed%`). -/
def oddTile165 : ℕ := precomputed% 14376 0x21a061ba01aa7b3c
  computed_nat% (tileCert 14 8 10944 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 11 oddTile165Idx))

/-- The stored odd tile `165` equals `tileCert` for row group `24`. Its column list
`oddTile165Idx` has length `11` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile165_eq : oddTile165 = tileCert 14 8 10944 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 11 oddTile165Idx) := by
  cega [fast]

/-- The column group indices of tile 166, in slots of `7` bits. -/
def oddTile166Idx : ℕ :=
  0x2f5cb562b54a54274c95223

/-- The certified block outputs of tile 166, precomputed (`precomputed%`). -/
def oddTile166 : ℕ := precomputed% 7144 0xb7e156ee82dc6347
  computed_nat% (tileCert 14 7 4672 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 13 oddTile166Idx))

/-- The stored odd tile `166` equals `tileCert` for row group `24`. Its column list
`oddTile166Idx` has length `13` in `7`-bit slots; the stride is `14`, the halving
depth `7` and the block width `4672` bits. -/
theorem oddTile166_eq : oddTile166 = tileCert 14 7 4672 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 13 oddTile166Idx) := by
  cega [fast]

/-- The column group indices of tile 167, in slots of `7` bits. -/
def oddTile167Idx : ℕ :=
  0xbb72ddab362bd6ab529d2a3427ce9b325ca93223c6

/-- The certified block outputs of tile 167, precomputed (`precomputed%`). -/
def oddTile167 : ℕ := precomputed% 31600 0x5356a27e4cde4b40
  computed_nat% (tileCert 14 8 10944 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 24 oddTile167Idx))

/-- The stored odd tile `167` equals `tileCert` for row group `24`. Its column list
`oddTile167Idx` has length `24` in `7`-bit slots; the stride is `14`, the halving
depth `8` and the block width `10944` bits. -/
theorem oddTile167_eq : oddTile167 = tileCert 14 8 10944 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 24 oddTile167Idx) := by
  cega [fast]

/-- The column group indices of tile 168, in slots of `7` bits. -/
def oddTile168Idx : ℕ :=
  0x5e

/-- The certified block outputs of tile 168, precomputed (`precomputed%`). -/
def oddTile168 : ℕ := precomputed% 136 0x48eb0d8e384ec891
  computed_nat% (tileCert 14 4 1088 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 1 oddTile168Idx))

/-- The stored odd tile `168` equals `tileCert` for row group `24`. Its column list
`oddTile168Idx` has length `1` in `7`-bit slots; the stride is `14`, the halving
depth `4` and the block width `1088` bits. -/
theorem oddTile168_eq : oddTile168 = tileCert 14 4 1088 oddNodeRowE (oddGroup 24)
    (tileInput oddGroup 24 1 oddTile168Idx) := by
  cega [fast]

/-- The column group indices of tile 169, in slots of `7` bits. -/
def oddTile169Idx : ℕ :=
  0x8d121407cf1d386cd19

/-- The certified block outputs of tile 169, precomputed (`precomputed%`). -/
def oddTile169 : ℕ := precomputed% 12224 0xfe53ea14f3db471d
  computed_nat% (tileCert 13 8 9344 oddNodeRowE (oddGroup 25)
    (tileInput oddGroup 25 11 oddTile169Idx))

/-- The stored odd tile `169` equals `tileCert` for row group `25`. Its column list
`oddTile169Idx` has length `11` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem oddTile169_eq : oddTile169 = tileCert 13 8 9344 oddNodeRowE (oddGroup 25)
    (tileInput oddGroup 25 11 oddTile169Idx) := by
  cega [fast]

/-- The column group indices of tile 170, in slots of `7` bits. -/
def oddTile170Idx : ℕ :=
  0x24c85eb96ac56a94a84e992a4

/-- The certified block outputs of tile 170, precomputed (`precomputed%`). -/
def oddTile170 : ℕ := precomputed% 16248 0xdd6ced62254f196b
  computed_nat% (tileCert 13 8 9344 oddNodeRowE (oddGroup 25)
    (tileInput oddGroup 25 14 oddTile170Idx))

/-- The stored odd tile `170` equals `tileCert` for row group `25`. Its column list
`oddTile170Idx` has length `14` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `9344` bits. -/
theorem oddTile170_eq : oddTile170 = tileCert 13 8 9344 oddNodeRowE (oddGroup 25)
    (tileInput oddGroup 25 14 oddTile170Idx) := by
  cega [fast]

/-- The column group indices of tile 171, in slots of `7` bits. -/
def oddTile171Idx : ℕ :=
  0x5ebb72ddab362bd6ab529d2a3427ce9b325ca

/-- The certified block outputs of tile 171, precomputed (`precomputed%`). -/
def oddTile171 : ℕ := precomputed% 21408 0x914f52027fc58dc8
  computed_nat% (tileCert 13 8 8512 oddNodeRowE (oddGroup 25)
    (tileInput oddGroup 25 21 oddTile171Idx))

/-- The stored odd tile `171` equals `tileCert` for row group `25`. Its column list
`oddTile171Idx` has length `21` in `7`-bit slots; the stride is `13`, the halving
depth `8` and the block width `8512` bits. -/
theorem oddTile171_eq : oddTile171 = tileCert 13 8 8512 oddNodeRowE (oddGroup 25)
    (tileInput oddGroup 25 21 oddTile171Idx) := by
  cega [fast]

/-- The column group indices of tile 172, in slots of `7` bits. -/
def oddTile172Idx : ℕ :=
  0x4a911a24280f9e3a70d9a

/-- The certified block outputs of tile 172, precomputed (`precomputed%`). -/
def oddTile172 : ℕ := precomputed% 11232 0xc9e95a4fea13d4bb
  computed_nat% (tileCert 12 7 7872 oddNodeRowE (oddGroup 26)
    (tileInput oddGroup 26 12 oddTile172Idx))

/-- The stored odd tile `172` equals `tileCert` for row group `26`. Its column list
`oddTile172Idx` has length `12` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile172_eq : oddTile172 = tileCert 12 7 7872 oddNodeRowE (oddGroup 26)
    (tileInput oddGroup 26 12 oddTile172Idx) := by
  cega [fast]

/-- The column group indices of tile 173, in slots of `7` bits. -/
def oddTile173Idx : ℕ :=
  0x9d3664b95257ae5ab15aa52a13a6

/-- The certified block outputs of tile 173, precomputed (`precomputed%`). -/
def oddTile173 : ℕ := precomputed% 15456 0xaccad98665358f8f
  computed_nat% (tileCert 12 7 7872 oddNodeRowE (oddGroup 26)
    (tileInput oddGroup 26 16 oddTile173Idx))

/-- The stored odd tile `173` equals `tileCert` for row group `26`. Its column list
`oddTile173Idx` has length `16` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile173_eq : oddTile173 = tileCert 12 7 7872 oddNodeRowE (oddGroup 26)
    (tileInput oddGroup 26 16 oddTile173Idx) := by
  cega [fast]

/-- The column group indices of tile 174, in slots of `7` bits. -/
def oddTile174Idx : ℕ :=
  0xbd76e5bb566c57ad56a53a54684f

/-- The certified block outputs of tile 174, precomputed (`precomputed%`). -/
def oddTile174 : ℕ := precomputed% 10560 0x420268fb70aba160
  computed_nat% (tileCert 12 7 5568 oddNodeRowE (oddGroup 26)
    (tileInput oddGroup 26 16 oddTile174Idx))

/-- The stored odd tile `174` equals `tileCert` for row group `26`. Its column list
`oddTile174Idx` has length `16` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `5568` bits. -/
theorem oddTile174_eq : oddTile174 = tileCert 12 7 5568 oddNodeRowE (oddGroup 26)
    (tileInput oddGroup 26 16 oddTile174Idx) := by
  cega [fast]

/-- The column group indices of tile 175, in slots of `7` bits. -/
def oddTile175Idx : ℕ :=
  0x4c95223448501f3c74e1b

/-- The certified block outputs of tile 175, precomputed (`precomputed%`). -/
def oddTile175 : ℕ := precomputed% 11232 0xaa24942f6df405bb
  computed_nat% (tileCert 12 7 7872 oddNodeRowE (oddGroup 27)
    (tileInput oddGroup 27 12 oddTile175Idx))

/-- The stored odd tile `175` equals `tileCert` for row group `27`. Its column list
`oddTile175Idx` has length `12` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile175_eq : oddTile175 = tileCert 12 7 7872 oddNodeRowE (oddGroup 27)
    (tileInput oddGroup 27 12 oddTile175Idx) := by
  cega [fast]

/-- The column group indices of tile 176, in slots of `7` bits. -/
def oddTile176Idx : ℕ :=
  0x509f3a6cc972a4af5cb562b54a5427

/-- The certified block outputs of tile 176, precomputed (`precomputed%`). -/
def oddTile176 : ℕ := precomputed% 16344 0x40cbb61327cebd00
  computed_nat% (tileCert 12 7 7872 oddNodeRowE (oddGroup 27)
    (tileInput oddGroup 27 17 oddTile176Idx))

/-- The stored odd tile `176` equals `tileCert` for row group `27`. Its column list
`oddTile176Idx` has length `17` in `7`-bit slots; the stride is `12`, the halving
depth `7` and the block width `7872` bits. -/
theorem oddTile176_eq : oddTile176 = tileCert 12 7 7872 oddNodeRowE (oddGroup 27)
    (tileInput oddGroup 27 17 oddTile176Idx) := by
  cega [fast]

end NavierStokes.Nonuniqueness.Ball
