/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 1100 to 1124

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `1100`. -/
def evNode1100 : ℕ := precomputed% 2280 0xa5862dd77414972e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1100)
    (fun v ↦ evenKernel.profStage1 v 1100) 1100)

/-- At `β = 1100π/3612`, the stored values `evNode1100` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1100_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1100)
      (fun v ↦ evenKernel.profStage1 v 1100) 1100 evNode1100 = true := by
  decide +kernel

/-- The packed values at the node `1101`. -/
def evNode1101 : ℕ := precomputed% 2280 0x091f447afb94c13b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1101)
    (fun v ↦ evenKernel.profStage1 v 1101) 1101)

/-- At `β = 1101π/3612`, the stored values `evNode1101` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1101_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1101)
      (fun v ↦ evenKernel.profStage1 v 1101) 1101 evNode1101 = true := by
  decide +kernel

/-- The packed values at the node `1102`. -/
def evNode1102 : ℕ := precomputed% 2280 0x0ce8a00ac234b1ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1102)
    (fun v ↦ evenKernel.profStage1 v 1102) 1102)

/-- At `β = 1102π/3612`, the stored values `evNode1102` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1102_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1102)
      (fun v ↦ evenKernel.profStage1 v 1102) 1102 evNode1102 = true := by
  decide +kernel

/-- The packed values at the node `1103`. -/
def evNode1103 : ℕ := precomputed% 2280 0x21e85d0c7d6b41b6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1103)
    (fun v ↦ evenKernel.profStage1 v 1103) 1103)

/-- At `β = 1103π/3612`, the stored values `evNode1103` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1103_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1103)
      (fun v ↦ evenKernel.profStage1 v 1103) 1103 evNode1103 = true := by
  decide +kernel

/-- The packed values at the node `1104`. -/
def evNode1104 : ℕ := precomputed% 2280 0x194e2c30a0f5670d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1104)
    (fun v ↦ evenKernel.profStage1 v 1104) 1104)

/-- At `β = 1104π/3612`, the stored values `evNode1104` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1104_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1104)
      (fun v ↦ evenKernel.profStage1 v 1104) 1104 evNode1104 = true := by
  decide +kernel

/-- The packed values at the node `1105`. -/
def evNode1105 : ℕ := precomputed% 2280 0xc518901ab5cdbc35
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1105)
    (fun v ↦ evenKernel.profStage1 v 1105) 1105)

/-- At `β = 1105π/3612`, the stored values `evNode1105` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1105_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1105)
      (fun v ↦ evenKernel.profStage1 v 1105) 1105 evNode1105 = true := by
  decide +kernel

/-- The packed values at the node `1106`. -/
def evNode1106 : ℕ := precomputed% 2280 0x880f18cdaa4b3fb7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1106)
    (fun v ↦ evenKernel.profStage1 v 1106) 1106)

/-- At `β = 1106π/3612`, the stored values `evNode1106` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1106_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1106)
      (fun v ↦ evenKernel.profStage1 v 1106) 1106 evNode1106 = true := by
  decide +kernel

/-- The packed values at the node `1107`. -/
def evNode1107 : ℕ := precomputed% 2280 0xd4c6d2c47b29d6ca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1107)
    (fun v ↦ evenKernel.profStage1 v 1107) 1107)

/-- At `β = 1107π/3612`, the stored values `evNode1107` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1107_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1107)
      (fun v ↦ evenKernel.profStage1 v 1107) 1107 evNode1107 = true := by
  decide +kernel

/-- The packed values at the node `1108`. -/
def evNode1108 : ℕ := precomputed% 2280 0x2f99801ba1709112
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1108)
    (fun v ↦ evenKernel.profStage1 v 1108) 1108)

/-- At `β = 1108π/3612`, the stored values `evNode1108` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1108_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1108)
      (fun v ↦ evenKernel.profStage1 v 1108) 1108 evNode1108 = true := by
  decide +kernel

/-- The packed values at the node `1109`. -/
def evNode1109 : ℕ := precomputed% 2280 0x6e0857ee0f26ac12
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1109)
    (fun v ↦ evenKernel.profStage1 v 1109) 1109)

/-- At `β = 1109π/3612`, the stored values `evNode1109` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1109_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1109)
      (fun v ↦ evenKernel.profStage1 v 1109) 1109 evNode1109 = true := by
  decide +kernel

/-- The packed values at the node `1110`. -/
def evNode1110 : ℕ := precomputed% 2280 0xac9a7c56c9a7de9e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1110)
    (fun v ↦ evenKernel.profStage1 v 1110) 1110)

/-- At `β = 1110π/3612`, the stored values `evNode1110` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1110_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1110)
      (fun v ↦ evenKernel.profStage1 v 1110) 1110 evNode1110 = true := by
  decide +kernel

/-- The packed values at the node `1111`. -/
def evNode1111 : ℕ := precomputed% 2280 0x2d4bf8630eb3c5f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1111)
    (fun v ↦ evenKernel.profStage1 v 1111) 1111)

/-- At `β = 1111π/3612`, the stored values `evNode1111` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1111_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1111)
      (fun v ↦ evenKernel.profStage1 v 1111) 1111 evNode1111 = true := by
  decide +kernel

/-- The packed values at the node `1112`. -/
def evNode1112 : ℕ := precomputed% 2280 0x9f56346262e8dc44
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1112)
    (fun v ↦ evenKernel.profStage1 v 1112) 1112)

/-- At `β = 1112π/3612`, the stored values `evNode1112` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1112_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1112)
      (fun v ↦ evenKernel.profStage1 v 1112) 1112 evNode1112 = true := by
  decide +kernel

/-- The packed values at the node `1113`. -/
def evNode1113 : ℕ := precomputed% 2280 0x5ca9151d850ea4cf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1113)
    (fun v ↦ evenKernel.profStage1 v 1113) 1113)

/-- At `β = 1113π/3612`, the stored values `evNode1113` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1113_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1113)
      (fun v ↦ evenKernel.profStage1 v 1113) 1113 evNode1113 = true := by
  decide +kernel

/-- The packed values at the node `1114`. -/
def evNode1114 : ℕ := precomputed% 2280 0xf85a40bfeb83bc49
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1114)
    (fun v ↦ evenKernel.profStage1 v 1114) 1114)

/-- At `β = 1114π/3612`, the stored values `evNode1114` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1114_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1114)
      (fun v ↦ evenKernel.profStage1 v 1114) 1114 evNode1114 = true := by
  decide +kernel

/-- The packed values at the node `1115`. -/
def evNode1115 : ℕ := precomputed% 2280 0x3c0002ccf02ee7f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1115)
    (fun v ↦ evenKernel.profStage1 v 1115) 1115)

/-- At `β = 1115π/3612`, the stored values `evNode1115` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1115_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1115)
      (fun v ↦ evenKernel.profStage1 v 1115) 1115 evNode1115 = true := by
  decide +kernel

/-- The packed values at the node `1116`. -/
def evNode1116 : ℕ := precomputed% 2280 0x6e963b403b993d9c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1116)
    (fun v ↦ evenKernel.profStage1 v 1116) 1116)

/-- At `β = 1116π/3612`, the stored values `evNode1116` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1116_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1116)
      (fun v ↦ evenKernel.profStage1 v 1116) 1116 evNode1116 = true := by
  decide +kernel

/-- The packed values at the node `1117`. -/
def evNode1117 : ℕ := precomputed% 2280 0x18d21965ddf46378
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1117)
    (fun v ↦ evenKernel.profStage1 v 1117) 1117)

/-- At `β = 1117π/3612`, the stored values `evNode1117` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1117_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1117)
      (fun v ↦ evenKernel.profStage1 v 1117) 1117 evNode1117 = true := by
  decide +kernel

/-- The packed values at the node `1118`. -/
def evNode1118 : ℕ := precomputed% 2280 0x0f4ffc82c135205a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1118)
    (fun v ↦ evenKernel.profStage1 v 1118) 1118)

/-- At `β = 1118π/3612`, the stored values `evNode1118` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1118_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1118)
      (fun v ↦ evenKernel.profStage1 v 1118) 1118 evNode1118 = true := by
  decide +kernel

/-- The packed values at the node `1119`. -/
def evNode1119 : ℕ := precomputed% 2280 0xa4ddcf7a23a6af3f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1119)
    (fun v ↦ evenKernel.profStage1 v 1119) 1119)

/-- At `β = 1119π/3612`, the stored values `evNode1119` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1119_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1119)
      (fun v ↦ evenKernel.profStage1 v 1119) 1119 evNode1119 = true := by
  decide +kernel

/-- The packed values at the node `1120`. -/
def evNode1120 : ℕ := precomputed% 2280 0x832657611a7b3f6c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1120)
    (fun v ↦ evenKernel.profStage1 v 1120) 1120)

/-- At `β = 1120π/3612`, the stored values `evNode1120` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1120_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1120)
      (fun v ↦ evenKernel.profStage1 v 1120) 1120 evNode1120 = true := by
  decide +kernel

/-- The packed values at the node `1121`. -/
def evNode1121 : ℕ := precomputed% 2280 0x65a10f7643b63428
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1121)
    (fun v ↦ evenKernel.profStage1 v 1121) 1121)

/-- At `β = 1121π/3612`, the stored values `evNode1121` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1121_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1121)
      (fun v ↦ evenKernel.profStage1 v 1121) 1121 evNode1121 = true := by
  decide +kernel

/-- The packed values at the node `1122`. -/
def evNode1122 : ℕ := precomputed% 2280 0xe083f51bed71cdb7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1122)
    (fun v ↦ evenKernel.profStage1 v 1122) 1122)

/-- At `β = 1122π/3612`, the stored values `evNode1122` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1122_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1122)
      (fun v ↦ evenKernel.profStage1 v 1122) 1122 evNode1122 = true := by
  decide +kernel

/-- The packed values at the node `1123`. -/
def evNode1123 : ℕ := precomputed% 2280 0x053f93cf0c38b394
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1123)
    (fun v ↦ evenKernel.profStage1 v 1123) 1123)

/-- At `β = 1123π/3612`, the stored values `evNode1123` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1123_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1123)
      (fun v ↦ evenKernel.profStage1 v 1123) 1123 evNode1123 = true := by
  decide +kernel

/-- The packed values at the node `1124`. -/
def evNode1124 : ℕ := precomputed% 2280 0x0b9a78be360758a8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1124)
    (fun v ↦ evenKernel.profStage1 v 1124) 1124)

/-- At `β = 1124π/3612`, the stored values `evNode1124` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1124_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1124)
      (fun v ↦ evenKernel.profStage1 v 1124) 1124 evNode1124 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
