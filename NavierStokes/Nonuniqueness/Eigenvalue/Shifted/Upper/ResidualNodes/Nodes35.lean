/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 1050 to 1079

For every node `j` of this range, `nodeLit1050` to `nodeLit1079` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1050`. -/
def nodeLit1050 : ℕ := precomputed% 26775 0x29bd701d779c647c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1050)
    (fun v ↦ residualKernel.profStage1 v 1050) 1050)

/-- The check of the node `1050`. -/
theorem nodeLit1050_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1050)
      (fun v ↦ residualKernel.profStage1 v 1050) 1050 nodeLit1050 = true := by
  decide +kernel

/-- The packed pairings at the node `1051`. -/
def nodeLit1051 : ℕ := precomputed% 26775 0x4229091e606008be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1051)
    (fun v ↦ residualKernel.profStage1 v 1051) 1051)

/-- The check of the node `1051`. -/
theorem nodeLit1051_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1051)
      (fun v ↦ residualKernel.profStage1 v 1051) 1051 nodeLit1051 = true := by
  decide +kernel

/-- The packed pairings at the node `1052`. -/
def nodeLit1052 : ℕ := precomputed% 26775 0x41d6af91c7b5bdae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1052)
    (fun v ↦ residualKernel.profStage1 v 1052) 1052)

/-- The check of the node `1052`. -/
theorem nodeLit1052_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1052)
      (fun v ↦ residualKernel.profStage1 v 1052) 1052 nodeLit1052 = true := by
  decide +kernel

/-- The packed pairings at the node `1053`. -/
def nodeLit1053 : ℕ := precomputed% 26775 0x8862060ed2751ea3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1053)
    (fun v ↦ residualKernel.profStage1 v 1053) 1053)

/-- The check of the node `1053`. -/
theorem nodeLit1053_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1053)
      (fun v ↦ residualKernel.profStage1 v 1053) 1053 nodeLit1053 = true := by
  decide +kernel

/-- The packed pairings at the node `1054`. -/
def nodeLit1054 : ℕ := precomputed% 26775 0x0b522a72751503cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1054)
    (fun v ↦ residualKernel.profStage1 v 1054) 1054)

/-- The check of the node `1054`. -/
theorem nodeLit1054_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1054)
      (fun v ↦ residualKernel.profStage1 v 1054) 1054 nodeLit1054 = true := by
  decide +kernel

/-- The packed pairings at the node `1055`. -/
def nodeLit1055 : ℕ := precomputed% 26775 0x8d7f15773bca2bb0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1055)
    (fun v ↦ residualKernel.profStage1 v 1055) 1055)

/-- The check of the node `1055`. -/
theorem nodeLit1055_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1055)
      (fun v ↦ residualKernel.profStage1 v 1055) 1055 nodeLit1055 = true := by
  decide +kernel

/-- The packed pairings at the node `1056`. -/
def nodeLit1056 : ℕ := precomputed% 26775 0x1457b0dcba770d98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1056)
    (fun v ↦ residualKernel.profStage1 v 1056) 1056)

/-- The check of the node `1056`. -/
theorem nodeLit1056_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1056)
      (fun v ↦ residualKernel.profStage1 v 1056) 1056 nodeLit1056 = true := by
  decide +kernel

/-- The packed pairings at the node `1057`. -/
def nodeLit1057 : ℕ := precomputed% 26775 0x2583754ca28419ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1057)
    (fun v ↦ residualKernel.profStage1 v 1057) 1057)

/-- The check of the node `1057`. -/
theorem nodeLit1057_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1057)
      (fun v ↦ residualKernel.profStage1 v 1057) 1057 nodeLit1057 = true := by
  decide +kernel

/-- The packed pairings at the node `1058`. -/
def nodeLit1058 : ℕ := precomputed% 26775 0xde716ff351f9d3f2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1058)
    (fun v ↦ residualKernel.profStage1 v 1058) 1058)

/-- The check of the node `1058`. -/
theorem nodeLit1058_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1058)
      (fun v ↦ residualKernel.profStage1 v 1058) 1058 nodeLit1058 = true := by
  decide +kernel

/-- The packed pairings at the node `1059`. -/
def nodeLit1059 : ℕ := precomputed% 26775 0x21ae1a13b28b57da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1059)
    (fun v ↦ residualKernel.profStage1 v 1059) 1059)

/-- The check of the node `1059`. -/
theorem nodeLit1059_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1059)
      (fun v ↦ residualKernel.profStage1 v 1059) 1059 nodeLit1059 = true := by
  decide +kernel

/-- The packed pairings at the node `1060`. -/
def nodeLit1060 : ℕ := precomputed% 26775 0xe335963197a90705
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1060)
    (fun v ↦ residualKernel.profStage1 v 1060) 1060)

/-- The check of the node `1060`. -/
theorem nodeLit1060_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1060)
      (fun v ↦ residualKernel.profStage1 v 1060) 1060 nodeLit1060 = true := by
  decide +kernel

/-- The packed pairings at the node `1061`. -/
def nodeLit1061 : ℕ := precomputed% 26775 0xbc3d2e905e05431b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1061)
    (fun v ↦ residualKernel.profStage1 v 1061) 1061)

/-- The check of the node `1061`. -/
theorem nodeLit1061_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1061)
      (fun v ↦ residualKernel.profStage1 v 1061) 1061 nodeLit1061 = true := by
  decide +kernel

/-- The packed pairings at the node `1062`. -/
def nodeLit1062 : ℕ := precomputed% 26775 0x6619a3aee78624f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1062)
    (fun v ↦ residualKernel.profStage1 v 1062) 1062)

/-- The check of the node `1062`. -/
theorem nodeLit1062_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1062)
      (fun v ↦ residualKernel.profStage1 v 1062) 1062 nodeLit1062 = true := by
  decide +kernel

/-- The packed pairings at the node `1063`. -/
def nodeLit1063 : ℕ := precomputed% 26775 0xc99e06826c9e86db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1063)
    (fun v ↦ residualKernel.profStage1 v 1063) 1063)

/-- The check of the node `1063`. -/
theorem nodeLit1063_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1063)
      (fun v ↦ residualKernel.profStage1 v 1063) 1063 nodeLit1063 = true := by
  decide +kernel

/-- The packed pairings at the node `1064`. -/
def nodeLit1064 : ℕ := precomputed% 26775 0x73bae146736f2c50
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1064)
    (fun v ↦ residualKernel.profStage1 v 1064) 1064)

/-- The check of the node `1064`. -/
theorem nodeLit1064_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1064)
      (fun v ↦ residualKernel.profStage1 v 1064) 1064 nodeLit1064 = true := by
  decide +kernel

/-- The packed pairings at the node `1065`. -/
def nodeLit1065 : ℕ := precomputed% 26775 0x114b4a7baed31c83
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1065)
    (fun v ↦ residualKernel.profStage1 v 1065) 1065)

/-- The check of the node `1065`. -/
theorem nodeLit1065_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1065)
      (fun v ↦ residualKernel.profStage1 v 1065) 1065 nodeLit1065 = true := by
  decide +kernel

/-- The packed pairings at the node `1066`. -/
def nodeLit1066 : ℕ := precomputed% 26775 0xdfa39bddf2e1c90d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1066)
    (fun v ↦ residualKernel.profStage1 v 1066) 1066)

/-- The check of the node `1066`. -/
theorem nodeLit1066_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1066)
      (fun v ↦ residualKernel.profStage1 v 1066) 1066 nodeLit1066 = true := by
  decide +kernel

/-- The packed pairings at the node `1067`. -/
def nodeLit1067 : ℕ := precomputed% 26775 0x1cfacbcbbc7b37bb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1067)
    (fun v ↦ residualKernel.profStage1 v 1067) 1067)

/-- The check of the node `1067`. -/
theorem nodeLit1067_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1067)
      (fun v ↦ residualKernel.profStage1 v 1067) 1067 nodeLit1067 = true := by
  decide +kernel

/-- The packed pairings at the node `1068`. -/
def nodeLit1068 : ℕ := precomputed% 26775 0x79460b3050b3d4d8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1068)
    (fun v ↦ residualKernel.profStage1 v 1068) 1068)

/-- The check of the node `1068`. -/
theorem nodeLit1068_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1068)
      (fun v ↦ residualKernel.profStage1 v 1068) 1068 nodeLit1068 = true := by
  decide +kernel

/-- The packed pairings at the node `1069`. -/
def nodeLit1069 : ℕ := precomputed% 26775 0xbbbdf05a69e9bf09
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1069)
    (fun v ↦ residualKernel.profStage1 v 1069) 1069)

/-- The check of the node `1069`. -/
theorem nodeLit1069_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1069)
      (fun v ↦ residualKernel.profStage1 v 1069) 1069 nodeLit1069 = true := by
  decide +kernel

/-- The packed pairings at the node `1070`. -/
def nodeLit1070 : ℕ := precomputed% 26775 0xc093e72657c62adc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1070)
    (fun v ↦ residualKernel.profStage1 v 1070) 1070)

/-- The check of the node `1070`. -/
theorem nodeLit1070_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1070)
      (fun v ↦ residualKernel.profStage1 v 1070) 1070 nodeLit1070 = true := by
  decide +kernel

/-- The packed pairings at the node `1071`. -/
def nodeLit1071 : ℕ := precomputed% 26775 0x92d839ed3b282ac8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1071)
    (fun v ↦ residualKernel.profStage1 v 1071) 1071)

/-- The check of the node `1071`. -/
theorem nodeLit1071_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1071)
      (fun v ↦ residualKernel.profStage1 v 1071) 1071 nodeLit1071 = true := by
  decide +kernel

/-- The packed pairings at the node `1072`. -/
def nodeLit1072 : ℕ := precomputed% 26775 0x25eb52781af43b81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1072)
    (fun v ↦ residualKernel.profStage1 v 1072) 1072)

/-- The check of the node `1072`. -/
theorem nodeLit1072_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1072)
      (fun v ↦ residualKernel.profStage1 v 1072) 1072 nodeLit1072 = true := by
  decide +kernel

/-- The packed pairings at the node `1073`. -/
def nodeLit1073 : ℕ := precomputed% 26775 0xc57be68e54c0a0a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1073)
    (fun v ↦ residualKernel.profStage1 v 1073) 1073)

/-- The check of the node `1073`. -/
theorem nodeLit1073_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1073)
      (fun v ↦ residualKernel.profStage1 v 1073) 1073 nodeLit1073 = true := by
  decide +kernel

/-- The packed pairings at the node `1074`. -/
def nodeLit1074 : ℕ := precomputed% 26775 0x2d54073658517b22
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1074)
    (fun v ↦ residualKernel.profStage1 v 1074) 1074)

/-- The check of the node `1074`. -/
theorem nodeLit1074_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1074)
      (fun v ↦ residualKernel.profStage1 v 1074) 1074 nodeLit1074 = true := by
  decide +kernel

/-- The packed pairings at the node `1075`. -/
def nodeLit1075 : ℕ := precomputed% 26775 0xb5e434c839e9b1ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1075)
    (fun v ↦ residualKernel.profStage1 v 1075) 1075)

/-- The check of the node `1075`. -/
theorem nodeLit1075_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1075)
      (fun v ↦ residualKernel.profStage1 v 1075) 1075 nodeLit1075 = true := by
  decide +kernel

/-- The packed pairings at the node `1076`. -/
def nodeLit1076 : ℕ := precomputed% 26775 0x0bb02f0b5c031a95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1076)
    (fun v ↦ residualKernel.profStage1 v 1076) 1076)

/-- The check of the node `1076`. -/
theorem nodeLit1076_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1076)
      (fun v ↦ residualKernel.profStage1 v 1076) 1076 nodeLit1076 = true := by
  decide +kernel

/-- The packed pairings at the node `1077`. -/
def nodeLit1077 : ℕ := precomputed% 26775 0xa44f8bf545e551e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1077)
    (fun v ↦ residualKernel.profStage1 v 1077) 1077)

/-- The check of the node `1077`. -/
theorem nodeLit1077_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1077)
      (fun v ↦ residualKernel.profStage1 v 1077) 1077 nodeLit1077 = true := by
  decide +kernel

/-- The packed pairings at the node `1078`. -/
def nodeLit1078 : ℕ := precomputed% 26775 0x640df040215e1dcd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1078)
    (fun v ↦ residualKernel.profStage1 v 1078) 1078)

/-- The check of the node `1078`. -/
theorem nodeLit1078_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1078)
      (fun v ↦ residualKernel.profStage1 v 1078) 1078 nodeLit1078 = true := by
  decide +kernel

/-- The packed pairings at the node `1079`. -/
def nodeLit1079 : ℕ := precomputed% 26775 0x23252156c9c6f465
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1079)
    (fun v ↦ residualKernel.profStage1 v 1079) 1079)

/-- The check of the node `1079`. -/
theorem nodeLit1079_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1079)
      (fun v ↦ residualKernel.profStage1 v 1079) 1079 nodeLit1079 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
