/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 1075 to 1099

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1075`. -/
def resNode1075 : ℕ := precomputed% 26775 0x7c770823ae1aaf06
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1075)
    (fun v ↦ residualKernel.profStage1 v 1075) 1075)

/-- At `β = 1075π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1075`. -/
theorem resNode1075_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1075)
      (fun v ↦ residualKernel.profStage1 v 1075) 1075 resNode1075 = true := by
  decide +kernel

/-- The packed pairings at the node `1076`. -/
def resNode1076 : ℕ := precomputed% 26775 0xa4e73b6c80d807f3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1076)
    (fun v ↦ residualKernel.profStage1 v 1076) 1076)

/-- At `β = 1076π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1076`. -/
theorem resNode1076_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1076)
      (fun v ↦ residualKernel.profStage1 v 1076) 1076 resNode1076 = true := by
  decide +kernel

/-- The packed pairings at the node `1077`. -/
def resNode1077 : ℕ := precomputed% 26775 0x7b4b4b878caf7aa8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1077)
    (fun v ↦ residualKernel.profStage1 v 1077) 1077)

/-- At `β = 1077π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1077`. -/
theorem resNode1077_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1077)
      (fun v ↦ residualKernel.profStage1 v 1077) 1077 resNode1077 = true := by
  decide +kernel

/-- The packed pairings at the node `1078`. -/
def resNode1078 : ℕ := precomputed% 26775 0x24872ce82995fde5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1078)
    (fun v ↦ residualKernel.profStage1 v 1078) 1078)

/-- At `β = 1078π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1078`. -/
theorem resNode1078_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1078)
      (fun v ↦ residualKernel.profStage1 v 1078) 1078 resNode1078 = true := by
  decide +kernel

/-- The packed pairings at the node `1079`. -/
def resNode1079 : ℕ := precomputed% 26775 0xd1bd3430e57d8871
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1079)
    (fun v ↦ residualKernel.profStage1 v 1079) 1079)

/-- At `β = 1079π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1079`. -/
theorem resNode1079_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1079)
      (fun v ↦ residualKernel.profStage1 v 1079) 1079 resNode1079 = true := by
  decide +kernel

/-- The packed pairings at the node `1080`. -/
def resNode1080 : ℕ := precomputed% 26775 0x58cf8bbbdf5bea26
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1080)
    (fun v ↦ residualKernel.profStage1 v 1080) 1080)

/-- At `β = 1080π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1080`. -/
theorem resNode1080_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1080)
      (fun v ↦ residualKernel.profStage1 v 1080) 1080 resNode1080 = true := by
  decide +kernel

/-- The packed pairings at the node `1081`. -/
def resNode1081 : ℕ := precomputed% 26775 0xe928b2edd801fc6e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1081)
    (fun v ↦ residualKernel.profStage1 v 1081) 1081)

/-- At `β = 1081π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1081`. -/
theorem resNode1081_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1081)
      (fun v ↦ residualKernel.profStage1 v 1081) 1081 resNode1081 = true := by
  decide +kernel

/-- The packed pairings at the node `1082`. -/
def resNode1082 : ℕ := precomputed% 26775 0x8703306ede1b6969
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1082)
    (fun v ↦ residualKernel.profStage1 v 1082) 1082)

/-- At `β = 1082π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1082`. -/
theorem resNode1082_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1082)
      (fun v ↦ residualKernel.profStage1 v 1082) 1082 resNode1082 = true := by
  decide +kernel

/-- The packed pairings at the node `1083`. -/
def resNode1083 : ℕ := precomputed% 26775 0x05f741fe77ab1dbe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1083)
    (fun v ↦ residualKernel.profStage1 v 1083) 1083)

/-- At `β = 1083π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1083`. -/
theorem resNode1083_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1083)
      (fun v ↦ residualKernel.profStage1 v 1083) 1083 resNode1083 = true := by
  decide +kernel

/-- The packed pairings at the node `1084`. -/
def resNode1084 : ℕ := precomputed% 26775 0xded5a6a73cd7717e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1084)
    (fun v ↦ residualKernel.profStage1 v 1084) 1084)

/-- At `β = 1084π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1084`. -/
theorem resNode1084_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1084)
      (fun v ↦ residualKernel.profStage1 v 1084) 1084 resNode1084 = true := by
  decide +kernel

/-- The packed pairings at the node `1085`. -/
def resNode1085 : ℕ := precomputed% 26775 0x9798cd6238ee444d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1085)
    (fun v ↦ residualKernel.profStage1 v 1085) 1085)

/-- At `β = 1085π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1085`. -/
theorem resNode1085_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1085)
      (fun v ↦ residualKernel.profStage1 v 1085) 1085 resNode1085 = true := by
  decide +kernel

/-- The packed pairings at the node `1086`. -/
def resNode1086 : ℕ := precomputed% 26775 0xc19482dec766cb61
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1086)
    (fun v ↦ residualKernel.profStage1 v 1086) 1086)

/-- At `β = 1086π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1086`. -/
theorem resNode1086_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1086)
      (fun v ↦ residualKernel.profStage1 v 1086) 1086 resNode1086 = true := by
  decide +kernel

/-- The packed pairings at the node `1087`. -/
def resNode1087 : ℕ := precomputed% 26775 0x1cbbb0f4617bec17
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1087)
    (fun v ↦ residualKernel.profStage1 v 1087) 1087)

/-- At `β = 1087π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1087`. -/
theorem resNode1087_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1087)
      (fun v ↦ residualKernel.profStage1 v 1087) 1087 resNode1087 = true := by
  decide +kernel

/-- The packed pairings at the node `1088`. -/
def resNode1088 : ℕ := precomputed% 26775 0x6b0c074c5b785a5e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1088)
    (fun v ↦ residualKernel.profStage1 v 1088) 1088)

/-- At `β = 1088π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1088`. -/
theorem resNode1088_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1088)
      (fun v ↦ residualKernel.profStage1 v 1088) 1088 resNode1088 = true := by
  decide +kernel

/-- The packed pairings at the node `1089`. -/
def resNode1089 : ℕ := precomputed% 26775 0x4fe4a7852ccc4b92
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1089)
    (fun v ↦ residualKernel.profStage1 v 1089) 1089)

/-- At `β = 1089π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1089`. -/
theorem resNode1089_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1089)
      (fun v ↦ residualKernel.profStage1 v 1089) 1089 resNode1089 = true := by
  decide +kernel

/-- The packed pairings at the node `1090`. -/
def resNode1090 : ℕ := precomputed% 26775 0x41bd3107059b2b22
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1090)
    (fun v ↦ residualKernel.profStage1 v 1090) 1090)

/-- At `β = 1090π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1090`. -/
theorem resNode1090_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1090)
      (fun v ↦ residualKernel.profStage1 v 1090) 1090 resNode1090 = true := by
  decide +kernel

/-- The packed pairings at the node `1091`. -/
def resNode1091 : ℕ := precomputed% 26775 0x245979311d2d11fb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1091)
    (fun v ↦ residualKernel.profStage1 v 1091) 1091)

/-- At `β = 1091π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1091`. -/
theorem resNode1091_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1091)
      (fun v ↦ residualKernel.profStage1 v 1091) 1091 resNode1091 = true := by
  decide +kernel

/-- The packed pairings at the node `1092`. -/
def resNode1092 : ℕ := precomputed% 26775 0xb158f6d3453b3e8e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1092)
    (fun v ↦ residualKernel.profStage1 v 1092) 1092)

/-- At `β = 1092π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1092`. -/
theorem resNode1092_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1092)
      (fun v ↦ residualKernel.profStage1 v 1092) 1092 resNode1092 = true := by
  decide +kernel

/-- The packed pairings at the node `1093`. -/
def resNode1093 : ℕ := precomputed% 26775 0xd13e983ffaf42981
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1093)
    (fun v ↦ residualKernel.profStage1 v 1093) 1093)

/-- At `β = 1093π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1093`. -/
theorem resNode1093_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1093)
      (fun v ↦ residualKernel.profStage1 v 1093) 1093 resNode1093 = true := by
  decide +kernel

/-- The packed pairings at the node `1094`. -/
def resNode1094 : ℕ := precomputed% 26775 0xfd2912db30eec18f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1094)
    (fun v ↦ residualKernel.profStage1 v 1094) 1094)

/-- At `β = 1094π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1094`. -/
theorem resNode1094_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1094)
      (fun v ↦ residualKernel.profStage1 v 1094) 1094 resNode1094 = true := by
  decide +kernel

/-- The packed pairings at the node `1095`. -/
def resNode1095 : ℕ := precomputed% 26775 0xe5140eb4ef28a2a9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1095)
    (fun v ↦ residualKernel.profStage1 v 1095) 1095)

/-- At `β = 1095π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1095`. -/
theorem resNode1095_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1095)
      (fun v ↦ residualKernel.profStage1 v 1095) 1095 resNode1095 = true := by
  decide +kernel

/-- The packed pairings at the node `1096`. -/
def resNode1096 : ℕ := precomputed% 26775 0x60107ca1acaa9697
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1096)
    (fun v ↦ residualKernel.profStage1 v 1096) 1096)

/-- At `β = 1096π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1096`. -/
theorem resNode1096_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1096)
      (fun v ↦ residualKernel.profStage1 v 1096) 1096 resNode1096 = true := by
  decide +kernel

/-- The packed pairings at the node `1097`. -/
def resNode1097 : ℕ := precomputed% 26775 0xb78e7d02a7305051
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1097)
    (fun v ↦ residualKernel.profStage1 v 1097) 1097)

/-- At `β = 1097π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1097`. -/
theorem resNode1097_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1097)
      (fun v ↦ residualKernel.profStage1 v 1097) 1097 resNode1097 = true := by
  decide +kernel

/-- The packed pairings at the node `1098`. -/
def resNode1098 : ℕ := precomputed% 26775 0xb7bd1d0f9a6f9157
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1098)
    (fun v ↦ residualKernel.profStage1 v 1098) 1098)

/-- At `β = 1098π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1098`. -/
theorem resNode1098_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1098)
      (fun v ↦ residualKernel.profStage1 v 1098) 1098 resNode1098 = true := by
  decide +kernel

/-- The packed pairings at the node `1099`. -/
def resNode1099 : ℕ := precomputed% 26775 0xcf74ff39a9b538c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1099)
    (fun v ↦ residualKernel.profStage1 v 1099) 1099)

/-- At `β = 1099π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1099`. -/
theorem resNode1099_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1099)
      (fun v ↦ residualKernel.profStage1 v 1099) 1099 resNode1099 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
