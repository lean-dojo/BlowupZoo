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
# The even residual pairings at the nodes 1075 to 1099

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

/-- The packed values at the node `1075`. -/
def evNode1075 : ℕ := precomputed% 2280 0xc2f120fd247e8c91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1075)
    (fun v ↦ evenKernel.profStage1 v 1075) 1075)

/-- At `β = 1075π/3612`, the stored values `evNode1075` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1075_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1075)
      (fun v ↦ evenKernel.profStage1 v 1075) 1075 evNode1075 = true := by
  decide +kernel

/-- The packed values at the node `1076`. -/
def evNode1076 : ℕ := precomputed% 2280 0x2e5c0c6a054f3eae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1076)
    (fun v ↦ evenKernel.profStage1 v 1076) 1076)

/-- At `β = 1076π/3612`, the stored values `evNode1076` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1076_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1076)
      (fun v ↦ evenKernel.profStage1 v 1076) 1076 evNode1076 = true := by
  decide +kernel

/-- The packed values at the node `1077`. -/
def evNode1077 : ℕ := precomputed% 2280 0xe3a57a35d52df199
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1077)
    (fun v ↦ evenKernel.profStage1 v 1077) 1077)

/-- At `β = 1077π/3612`, the stored values `evNode1077` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1077_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1077)
      (fun v ↦ evenKernel.profStage1 v 1077) 1077 evNode1077 = true := by
  decide +kernel

/-- The packed values at the node `1078`. -/
def evNode1078 : ℕ := precomputed% 2280 0xa7780e141f24ea7c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1078)
    (fun v ↦ evenKernel.profStage1 v 1078) 1078)

/-- At `β = 1078π/3612`, the stored values `evNode1078` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1078_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1078)
      (fun v ↦ evenKernel.profStage1 v 1078) 1078 evNode1078 = true := by
  decide +kernel

/-- The packed values at the node `1079`. -/
def evNode1079 : ℕ := precomputed% 2280 0xea741e657539112d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1079)
    (fun v ↦ evenKernel.profStage1 v 1079) 1079)

/-- At `β = 1079π/3612`, the stored values `evNode1079` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1079_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1079)
      (fun v ↦ evenKernel.profStage1 v 1079) 1079 evNode1079 = true := by
  decide +kernel

/-- The packed values at the node `1080`. -/
def evNode1080 : ℕ := precomputed% 2280 0xcf3c34052f053610
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1080)
    (fun v ↦ evenKernel.profStage1 v 1080) 1080)

/-- At `β = 1080π/3612`, the stored values `evNode1080` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1080_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1080)
      (fun v ↦ evenKernel.profStage1 v 1080) 1080 evNode1080 = true := by
  decide +kernel

/-- The packed values at the node `1081`. -/
def evNode1081 : ℕ := precomputed% 2280 0x0e29298a6d826d79
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1081)
    (fun v ↦ evenKernel.profStage1 v 1081) 1081)

/-- At `β = 1081π/3612`, the stored values `evNode1081` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1081_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1081)
      (fun v ↦ evenKernel.profStage1 v 1081) 1081 evNode1081 = true := by
  decide +kernel

/-- The packed values at the node `1082`. -/
def evNode1082 : ℕ := precomputed% 2280 0x56c1a8e84218d75e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1082)
    (fun v ↦ evenKernel.profStage1 v 1082) 1082)

/-- At `β = 1082π/3612`, the stored values `evNode1082` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1082_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1082)
      (fun v ↦ evenKernel.profStage1 v 1082) 1082 evNode1082 = true := by
  decide +kernel

/-- The packed values at the node `1083`. -/
def evNode1083 : ℕ := precomputed% 2280 0x47ab5ea954c5e7a3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1083)
    (fun v ↦ evenKernel.profStage1 v 1083) 1083)

/-- At `β = 1083π/3612`, the stored values `evNode1083` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1083_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1083)
      (fun v ↦ evenKernel.profStage1 v 1083) 1083 evNode1083 = true := by
  decide +kernel

/-- The packed values at the node `1084`. -/
def evNode1084 : ℕ := precomputed% 2280 0x56af27d6e422d0f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1084)
    (fun v ↦ evenKernel.profStage1 v 1084) 1084)

/-- At `β = 1084π/3612`, the stored values `evNode1084` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1084_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1084)
      (fun v ↦ evenKernel.profStage1 v 1084) 1084 evNode1084 = true := by
  decide +kernel

/-- The packed values at the node `1085`. -/
def evNode1085 : ℕ := precomputed% 2280 0x3bc28f626826b319
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1085)
    (fun v ↦ evenKernel.profStage1 v 1085) 1085)

/-- At `β = 1085π/3612`, the stored values `evNode1085` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1085_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1085)
      (fun v ↦ evenKernel.profStage1 v 1085) 1085 evNode1085 = true := by
  decide +kernel

/-- The packed values at the node `1086`. -/
def evNode1086 : ℕ := precomputed% 2280 0x2c89a6b5afc55685
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1086)
    (fun v ↦ evenKernel.profStage1 v 1086) 1086)

/-- At `β = 1086π/3612`, the stored values `evNode1086` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1086_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1086)
      (fun v ↦ evenKernel.profStage1 v 1086) 1086 evNode1086 = true := by
  decide +kernel

/-- The packed values at the node `1087`. -/
def evNode1087 : ℕ := precomputed% 2280 0x1b75b2ba5d5947cb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1087)
    (fun v ↦ evenKernel.profStage1 v 1087) 1087)

/-- At `β = 1087π/3612`, the stored values `evNode1087` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1087_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1087)
      (fun v ↦ evenKernel.profStage1 v 1087) 1087 evNode1087 = true := by
  decide +kernel

/-- The packed values at the node `1088`. -/
def evNode1088 : ℕ := precomputed% 2280 0x71c626c138227a41
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1088)
    (fun v ↦ evenKernel.profStage1 v 1088) 1088)

/-- At `β = 1088π/3612`, the stored values `evNode1088` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1088_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1088)
      (fun v ↦ evenKernel.profStage1 v 1088) 1088 evNode1088 = true := by
  decide +kernel

/-- The packed values at the node `1089`. -/
def evNode1089 : ℕ := precomputed% 2280 0xe7ea018d7271b215
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1089)
    (fun v ↦ evenKernel.profStage1 v 1089) 1089)

/-- At `β = 1089π/3612`, the stored values `evNode1089` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1089_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1089)
      (fun v ↦ evenKernel.profStage1 v 1089) 1089 evNode1089 = true := by
  decide +kernel

/-- The packed values at the node `1090`. -/
def evNode1090 : ℕ := precomputed% 2280 0x768d4f6211934bc5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1090)
    (fun v ↦ evenKernel.profStage1 v 1090) 1090)

/-- At `β = 1090π/3612`, the stored values `evNode1090` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1090_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1090)
      (fun v ↦ evenKernel.profStage1 v 1090) 1090 evNode1090 = true := by
  decide +kernel

/-- The packed values at the node `1091`. -/
def evNode1091 : ℕ := precomputed% 2280 0x34c85470e6087fe5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1091)
    (fun v ↦ evenKernel.profStage1 v 1091) 1091)

/-- At `β = 1091π/3612`, the stored values `evNode1091` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1091_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1091)
      (fun v ↦ evenKernel.profStage1 v 1091) 1091 evNode1091 = true := by
  decide +kernel

/-- The packed values at the node `1092`. -/
def evNode1092 : ℕ := precomputed% 2280 0xd0cc3daa102121a4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1092)
    (fun v ↦ evenKernel.profStage1 v 1092) 1092)

/-- At `β = 1092π/3612`, the stored values `evNode1092` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1092_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1092)
      (fun v ↦ evenKernel.profStage1 v 1092) 1092 evNode1092 = true := by
  decide +kernel

/-- The packed values at the node `1093`. -/
def evNode1093 : ℕ := precomputed% 2280 0x556b1e33087642b6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1093)
    (fun v ↦ evenKernel.profStage1 v 1093) 1093)

/-- At `β = 1093π/3612`, the stored values `evNode1093` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1093_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1093)
      (fun v ↦ evenKernel.profStage1 v 1093) 1093 evNode1093 = true := by
  decide +kernel

/-- The packed values at the node `1094`. -/
def evNode1094 : ℕ := precomputed% 2280 0x5b835bc7c937247a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1094)
    (fun v ↦ evenKernel.profStage1 v 1094) 1094)

/-- At `β = 1094π/3612`, the stored values `evNode1094` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1094_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1094)
      (fun v ↦ evenKernel.profStage1 v 1094) 1094 evNode1094 = true := by
  decide +kernel

/-- The packed values at the node `1095`. -/
def evNode1095 : ℕ := precomputed% 2280 0x45ec36f02f52bed6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1095)
    (fun v ↦ evenKernel.profStage1 v 1095) 1095)

/-- At `β = 1095π/3612`, the stored values `evNode1095` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1095_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1095)
      (fun v ↦ evenKernel.profStage1 v 1095) 1095 evNode1095 = true := by
  decide +kernel

/-- The packed values at the node `1096`. -/
def evNode1096 : ℕ := precomputed% 2280 0x07fa81577a618917
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1096)
    (fun v ↦ evenKernel.profStage1 v 1096) 1096)

/-- At `β = 1096π/3612`, the stored values `evNode1096` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1096_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1096)
      (fun v ↦ evenKernel.profStage1 v 1096) 1096 evNode1096 = true := by
  decide +kernel

/-- The packed values at the node `1097`. -/
def evNode1097 : ℕ := precomputed% 2280 0xe74476f957dc9ff9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1097)
    (fun v ↦ evenKernel.profStage1 v 1097) 1097)

/-- At `β = 1097π/3612`, the stored values `evNode1097` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1097_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1097)
      (fun v ↦ evenKernel.profStage1 v 1097) 1097 evNode1097 = true := by
  decide +kernel

/-- The packed values at the node `1098`. -/
def evNode1098 : ℕ := precomputed% 2280 0x934f60dfe3e7ffd2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1098)
    (fun v ↦ evenKernel.profStage1 v 1098) 1098)

/-- At `β = 1098π/3612`, the stored values `evNode1098` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1098_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1098)
      (fun v ↦ evenKernel.profStage1 v 1098) 1098 evNode1098 = true := by
  decide +kernel

/-- The packed values at the node `1099`. -/
def evNode1099 : ℕ := precomputed% 2280 0x7877fadca27f0b4f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1099)
    (fun v ↦ evenKernel.profStage1 v 1099) 1099)

/-- At `β = 1099π/3612`, the stored values `evNode1099` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1099_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1099)
      (fun v ↦ evenKernel.profStage1 v 1099) 1099 evNode1099 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
