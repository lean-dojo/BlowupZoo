/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 1080 to 1094

For every node `j` of this range, `nodeLit1080` to `nodeLit1094` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1080`. -/
def nodeLit1080 : ℕ := precomputed% 26775 0xfc7b720d99a5f0a2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1080)
    (fun v ↦ residualKernel.profStage1 v 1080) 1080)

/-- The check of the node `1080`. -/
theorem nodeLit1080_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1080)
      (fun v ↦ residualKernel.profStage1 v 1080) 1080 nodeLit1080 = true := by
  decide +kernel

/-- The packed pairings at the node `1081`. -/
def nodeLit1081 : ℕ := precomputed% 26775 0xd540df47433dab76
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1081)
    (fun v ↦ residualKernel.profStage1 v 1081) 1081)

/-- The check of the node `1081`. -/
theorem nodeLit1081_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1081)
      (fun v ↦ residualKernel.profStage1 v 1081) 1081 nodeLit1081 = true := by
  decide +kernel

/-- The packed pairings at the node `1082`. -/
def nodeLit1082 : ℕ := precomputed% 26775 0x79cb713fc7124ff5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1082)
    (fun v ↦ residualKernel.profStage1 v 1082) 1082)

/-- The check of the node `1082`. -/
theorem nodeLit1082_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1082)
      (fun v ↦ residualKernel.profStage1 v 1082) 1082 nodeLit1082 = true := by
  decide +kernel

/-- The packed pairings at the node `1083`. -/
def nodeLit1083 : ℕ := precomputed% 26775 0xf0411dc5e6b23dd7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1083)
    (fun v ↦ residualKernel.profStage1 v 1083) 1083)

/-- The check of the node `1083`. -/
theorem nodeLit1083_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1083)
      (fun v ↦ residualKernel.profStage1 v 1083) 1083 nodeLit1083 = true := by
  decide +kernel

/-- The packed pairings at the node `1084`. -/
def nodeLit1084 : ℕ := precomputed% 26775 0xb46c22b5a21f6e82
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1084)
    (fun v ↦ residualKernel.profStage1 v 1084) 1084)

/-- The check of the node `1084`. -/
theorem nodeLit1084_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1084)
      (fun v ↦ residualKernel.profStage1 v 1084) 1084 nodeLit1084 = true := by
  decide +kernel

/-- The packed pairings at the node `1085`. -/
def nodeLit1085 : ℕ := precomputed% 26775 0x82bf55718fa355b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1085)
    (fun v ↦ residualKernel.profStage1 v 1085) 1085)

/-- The check of the node `1085`. -/
theorem nodeLit1085_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1085)
      (fun v ↦ residualKernel.profStage1 v 1085) 1085 nodeLit1085 = true := by
  decide +kernel

/-- The packed pairings at the node `1086`. -/
def nodeLit1086 : ℕ := precomputed% 26775 0x8658057bcbcae896
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1086)
    (fun v ↦ residualKernel.profStage1 v 1086) 1086)

/-- The check of the node `1086`. -/
theorem nodeLit1086_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1086)
      (fun v ↦ residualKernel.profStage1 v 1086) 1086 nodeLit1086 = true := by
  decide +kernel

/-- The packed pairings at the node `1087`. -/
def nodeLit1087 : ℕ := precomputed% 26775 0x074614b85d793fef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1087)
    (fun v ↦ residualKernel.profStage1 v 1087) 1087)

/-- The check of the node `1087`. -/
theorem nodeLit1087_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1087)
      (fun v ↦ residualKernel.profStage1 v 1087) 1087 nodeLit1087 = true := by
  decide +kernel

/-- The packed pairings at the node `1088`. -/
def nodeLit1088 : ℕ := precomputed% 26775 0x8ec919e99ed6e074
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1088)
    (fun v ↦ residualKernel.profStage1 v 1088) 1088)

/-- The check of the node `1088`. -/
theorem nodeLit1088_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1088)
      (fun v ↦ residualKernel.profStage1 v 1088) 1088 nodeLit1088 = true := by
  decide +kernel

/-- The packed pairings at the node `1089`. -/
def nodeLit1089 : ℕ := precomputed% 26775 0xcbac42d02dc661f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1089)
    (fun v ↦ residualKernel.profStage1 v 1089) 1089)

/-- The check of the node `1089`. -/
theorem nodeLit1089_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1089)
      (fun v ↦ residualKernel.profStage1 v 1089) 1089 nodeLit1089 = true := by
  decide +kernel

/-- The packed pairings at the node `1090`. -/
def nodeLit1090 : ℕ := precomputed% 26775 0x7caa029e6990c141
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1090)
    (fun v ↦ residualKernel.profStage1 v 1090) 1090)

/-- The check of the node `1090`. -/
theorem nodeLit1090_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1090)
      (fun v ↦ residualKernel.profStage1 v 1090) 1090 nodeLit1090 = true := by
  decide +kernel

/-- The packed pairings at the node `1091`. -/
def nodeLit1091 : ℕ := precomputed% 26775 0x936b364b02be82b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1091)
    (fun v ↦ residualKernel.profStage1 v 1091) 1091)

/-- The check of the node `1091`. -/
theorem nodeLit1091_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1091)
      (fun v ↦ residualKernel.profStage1 v 1091) 1091 nodeLit1091 = true := by
  decide +kernel

/-- The packed pairings at the node `1092`. -/
def nodeLit1092 : ℕ := precomputed% 26775 0x5261a089cd1c0a74
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1092)
    (fun v ↦ residualKernel.profStage1 v 1092) 1092)

/-- The check of the node `1092`. -/
theorem nodeLit1092_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1092)
      (fun v ↦ residualKernel.profStage1 v 1092) 1092 nodeLit1092 = true := by
  decide +kernel

/-- The packed pairings at the node `1093`. -/
def nodeLit1093 : ℕ := precomputed% 26775 0x213e6dd90b22bce1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1093)
    (fun v ↦ residualKernel.profStage1 v 1093) 1093)

/-- The check of the node `1093`. -/
theorem nodeLit1093_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1093)
      (fun v ↦ residualKernel.profStage1 v 1093) 1093 nodeLit1093 = true := by
  decide +kernel

/-- The packed pairings at the node `1094`. -/
def nodeLit1094 : ℕ := precomputed% 26775 0xb21c4fa92c1d9485
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1094)
    (fun v ↦ residualKernel.profStage1 v 1094) 1094)

/-- The check of the node `1094`. -/
theorem nodeLit1094_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1094)
      (fun v ↦ residualKernel.profStage1 v 1094) 1094 nodeLit1094 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
