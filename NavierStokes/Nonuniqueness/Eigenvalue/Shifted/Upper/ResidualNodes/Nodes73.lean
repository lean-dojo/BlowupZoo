/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the upper family at the nodes 1095 to 1109

For every node `j` of this range, `nodeLit1095` to `nodeLit1109` store the packed pairings of the 25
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

/-- The packed pairings at the node `1095`. -/
def nodeLit1095 : ℕ := precomputed% 26775 0x2ab58940eb4a984f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1095)
    (fun v ↦ residualKernel.profStage1 v 1095) 1095)

/-- The check of the node `1095`. -/
theorem nodeLit1095_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1095)
      (fun v ↦ residualKernel.profStage1 v 1095) 1095 nodeLit1095 = true := by
  decide +kernel

/-- The packed pairings at the node `1096`. -/
def nodeLit1096 : ℕ := precomputed% 26775 0x704722e289ebc792
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1096)
    (fun v ↦ residualKernel.profStage1 v 1096) 1096)

/-- The check of the node `1096`. -/
theorem nodeLit1096_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1096)
      (fun v ↦ residualKernel.profStage1 v 1096) 1096 nodeLit1096 = true := by
  decide +kernel

/-- The packed pairings at the node `1097`. -/
def nodeLit1097 : ℕ := precomputed% 26775 0x26f492699f7e5817
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1097)
    (fun v ↦ residualKernel.profStage1 v 1097) 1097)

/-- The check of the node `1097`. -/
theorem nodeLit1097_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1097)
      (fun v ↦ residualKernel.profStage1 v 1097) 1097 nodeLit1097 = true := by
  decide +kernel

/-- The packed pairings at the node `1098`. -/
def nodeLit1098 : ℕ := precomputed% 26775 0x0f0c9fca1555e686
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1098)
    (fun v ↦ residualKernel.profStage1 v 1098) 1098)

/-- The check of the node `1098`. -/
theorem nodeLit1098_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1098)
      (fun v ↦ residualKernel.profStage1 v 1098) 1098 nodeLit1098 = true := by
  decide +kernel

/-- The packed pairings at the node `1099`. -/
def nodeLit1099 : ℕ := precomputed% 26775 0xf467e3eb3ef01288
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1099)
    (fun v ↦ residualKernel.profStage1 v 1099) 1099)

/-- The check of the node `1099`. -/
theorem nodeLit1099_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1099)
      (fun v ↦ residualKernel.profStage1 v 1099) 1099 nodeLit1099 = true := by
  decide +kernel

/-- The packed pairings at the node `1100`. -/
def nodeLit1100 : ℕ := precomputed% 26775 0x7e0fdff70a055cd9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1100)
    (fun v ↦ residualKernel.profStage1 v 1100) 1100)

/-- The check of the node `1100`. -/
theorem nodeLit1100_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1100)
      (fun v ↦ residualKernel.profStage1 v 1100) 1100 nodeLit1100 = true := by
  decide +kernel

/-- The packed pairings at the node `1101`. -/
def nodeLit1101 : ℕ := precomputed% 26775 0x909580ffdb144558
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1101)
    (fun v ↦ residualKernel.profStage1 v 1101) 1101)

/-- The check of the node `1101`. -/
theorem nodeLit1101_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1101)
      (fun v ↦ residualKernel.profStage1 v 1101) 1101 nodeLit1101 = true := by
  decide +kernel

/-- The packed pairings at the node `1102`. -/
def nodeLit1102 : ℕ := precomputed% 26775 0x2c5c78420ac49fa4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1102)
    (fun v ↦ residualKernel.profStage1 v 1102) 1102)

/-- The check of the node `1102`. -/
theorem nodeLit1102_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1102)
      (fun v ↦ residualKernel.profStage1 v 1102) 1102 nodeLit1102 = true := by
  decide +kernel

/-- The packed pairings at the node `1103`. -/
def nodeLit1103 : ℕ := precomputed% 26775 0x5deeec65bd12e83a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1103)
    (fun v ↦ residualKernel.profStage1 v 1103) 1103)

/-- The check of the node `1103`. -/
theorem nodeLit1103_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1103)
      (fun v ↦ residualKernel.profStage1 v 1103) 1103 nodeLit1103 = true := by
  decide +kernel

/-- The packed pairings at the node `1104`. -/
def nodeLit1104 : ℕ := precomputed% 26775 0xf4bcf102256b006c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1104)
    (fun v ↦ residualKernel.profStage1 v 1104) 1104)

/-- The check of the node `1104`. -/
theorem nodeLit1104_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1104)
      (fun v ↦ residualKernel.profStage1 v 1104) 1104 nodeLit1104 = true := by
  decide +kernel

/-- The packed pairings at the node `1105`. -/
def nodeLit1105 : ℕ := precomputed% 26775 0xdcd0fa6e3267c818
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1105)
    (fun v ↦ residualKernel.profStage1 v 1105) 1105)

/-- The check of the node `1105`. -/
theorem nodeLit1105_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1105)
      (fun v ↦ residualKernel.profStage1 v 1105) 1105 nodeLit1105 = true := by
  decide +kernel

/-- The packed pairings at the node `1106`. -/
def nodeLit1106 : ℕ := precomputed% 26775 0x4f5af62f75008164
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1106)
    (fun v ↦ residualKernel.profStage1 v 1106) 1106)

/-- The check of the node `1106`. -/
theorem nodeLit1106_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1106)
      (fun v ↦ residualKernel.profStage1 v 1106) 1106 nodeLit1106 = true := by
  decide +kernel

/-- The packed pairings at the node `1107`. -/
def nodeLit1107 : ℕ := precomputed% 26775 0xf57ce1fcea08a344
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1107)
    (fun v ↦ residualKernel.profStage1 v 1107) 1107)

/-- The check of the node `1107`. -/
theorem nodeLit1107_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1107)
      (fun v ↦ residualKernel.profStage1 v 1107) 1107 nodeLit1107 = true := by
  decide +kernel

/-- The packed pairings at the node `1108`. -/
def nodeLit1108 : ℕ := precomputed% 26775 0x4e5c95b8ed16814d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1108)
    (fun v ↦ residualKernel.profStage1 v 1108) 1108)

/-- The check of the node `1108`. -/
theorem nodeLit1108_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1108)
      (fun v ↦ residualKernel.profStage1 v 1108) 1108 nodeLit1108 = true := by
  decide +kernel

/-- The packed pairings at the node `1109`. -/
def nodeLit1109 : ℕ := precomputed% 26775 0x088fd047a2c8e98e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1109)
    (fun v ↦ residualKernel.profStage1 v 1109) 1109)

/-- The check of the node `1109`. -/
theorem nodeLit1109_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1109)
      (fun v ↦ residualKernel.profStage1 v 1109) 1109 nodeLit1109 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
