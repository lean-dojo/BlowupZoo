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
# The residual pairings of the lower family at the nodes 1095 to 1109

For every node `j` of this range, `nodeLit1095` to `nodeLit1109` store the packed pairings of the 25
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

/-- The packed pairings at the node `1095`. -/
def nodeLit1095 : ℕ := precomputed% 26775 0x18d3b6e4ea77fc99
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1095)
    (fun v ↦ residualKernel.profStage1 v 1095) 1095)

/-- The check of the node `1095`. -/
theorem nodeLit1095_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1095)
      (fun v ↦ residualKernel.profStage1 v 1095) 1095 nodeLit1095 = true := by
  decide +kernel

/-- The packed pairings at the node `1096`. -/
def nodeLit1096 : ℕ := precomputed% 26775 0xfa6963a9596f4d1c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1096)
    (fun v ↦ residualKernel.profStage1 v 1096) 1096)

/-- The check of the node `1096`. -/
theorem nodeLit1096_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1096)
      (fun v ↦ residualKernel.profStage1 v 1096) 1096 nodeLit1096 = true := by
  decide +kernel

/-- The packed pairings at the node `1097`. -/
def nodeLit1097 : ℕ := precomputed% 26775 0x9d8ecac5e1edceaa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1097)
    (fun v ↦ residualKernel.profStage1 v 1097) 1097)

/-- The check of the node `1097`. -/
theorem nodeLit1097_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1097)
      (fun v ↦ residualKernel.profStage1 v 1097) 1097 nodeLit1097 = true := by
  decide +kernel

/-- The packed pairings at the node `1098`. -/
def nodeLit1098 : ℕ := precomputed% 26775 0xf1200bbc8ddbf717
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1098)
    (fun v ↦ residualKernel.profStage1 v 1098) 1098)

/-- The check of the node `1098`. -/
theorem nodeLit1098_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1098)
      (fun v ↦ residualKernel.profStage1 v 1098) 1098 nodeLit1098 = true := by
  decide +kernel

/-- The packed pairings at the node `1099`. -/
def nodeLit1099 : ℕ := precomputed% 26775 0x59827d2758752571
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1099)
    (fun v ↦ residualKernel.profStage1 v 1099) 1099)

/-- The check of the node `1099`. -/
theorem nodeLit1099_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1099)
      (fun v ↦ residualKernel.profStage1 v 1099) 1099 nodeLit1099 = true := by
  decide +kernel

/-- The packed pairings at the node `1100`. -/
def nodeLit1100 : ℕ := precomputed% 26775 0x7cf2b08a60ddcd1d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1100)
    (fun v ↦ residualKernel.profStage1 v 1100) 1100)

/-- The check of the node `1100`. -/
theorem nodeLit1100_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1100)
      (fun v ↦ residualKernel.profStage1 v 1100) 1100 nodeLit1100 = true := by
  decide +kernel

/-- The packed pairings at the node `1101`. -/
def nodeLit1101 : ℕ := precomputed% 26775 0xcf68efbf7c2bf071
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1101)
    (fun v ↦ residualKernel.profStage1 v 1101) 1101)

/-- The check of the node `1101`. -/
theorem nodeLit1101_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1101)
      (fun v ↦ residualKernel.profStage1 v 1101) 1101 nodeLit1101 = true := by
  decide +kernel

/-- The packed pairings at the node `1102`. -/
def nodeLit1102 : ℕ := precomputed% 26775 0xef61cebe9624234f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1102)
    (fun v ↦ residualKernel.profStage1 v 1102) 1102)

/-- The check of the node `1102`. -/
theorem nodeLit1102_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1102)
      (fun v ↦ residualKernel.profStage1 v 1102) 1102 nodeLit1102 = true := by
  decide +kernel

/-- The packed pairings at the node `1103`. -/
def nodeLit1103 : ℕ := precomputed% 26775 0xba7888f74fa83ed6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1103)
    (fun v ↦ residualKernel.profStage1 v 1103) 1103)

/-- The check of the node `1103`. -/
theorem nodeLit1103_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1103)
      (fun v ↦ residualKernel.profStage1 v 1103) 1103 nodeLit1103 = true := by
  decide +kernel

/-- The packed pairings at the node `1104`. -/
def nodeLit1104 : ℕ := precomputed% 26775 0xa1e013b2dae65b7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1104)
    (fun v ↦ residualKernel.profStage1 v 1104) 1104)

/-- The check of the node `1104`. -/
theorem nodeLit1104_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1104)
      (fun v ↦ residualKernel.profStage1 v 1104) 1104 nodeLit1104 = true := by
  decide +kernel

/-- The packed pairings at the node `1105`. -/
def nodeLit1105 : ℕ := precomputed% 26775 0x938b54f119e624c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1105)
    (fun v ↦ residualKernel.profStage1 v 1105) 1105)

/-- The check of the node `1105`. -/
theorem nodeLit1105_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1105)
      (fun v ↦ residualKernel.profStage1 v 1105) 1105 nodeLit1105 = true := by
  decide +kernel

/-- The packed pairings at the node `1106`. -/
def nodeLit1106 : ℕ := precomputed% 26775 0x77b594bcdb0d4154
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1106)
    (fun v ↦ residualKernel.profStage1 v 1106) 1106)

/-- The check of the node `1106`. -/
theorem nodeLit1106_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1106)
      (fun v ↦ residualKernel.profStage1 v 1106) 1106 nodeLit1106 = true := by
  decide +kernel

/-- The packed pairings at the node `1107`. -/
def nodeLit1107 : ℕ := precomputed% 26775 0x2535b6b7c8e9b602
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1107)
    (fun v ↦ residualKernel.profStage1 v 1107) 1107)

/-- The check of the node `1107`. -/
theorem nodeLit1107_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1107)
      (fun v ↦ residualKernel.profStage1 v 1107) 1107 nodeLit1107 = true := by
  decide +kernel

/-- The packed pairings at the node `1108`. -/
def nodeLit1108 : ℕ := precomputed% 26775 0xc7436baeb7fc3dbf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1108)
    (fun v ↦ residualKernel.profStage1 v 1108) 1108)

/-- The check of the node `1108`. -/
theorem nodeLit1108_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1108)
      (fun v ↦ residualKernel.profStage1 v 1108) 1108 nodeLit1108 = true := by
  decide +kernel

/-- The packed pairings at the node `1109`. -/
def nodeLit1109 : ℕ := precomputed% 26775 0x90d6fd6451be59f3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1109)
    (fun v ↦ residualKernel.profStage1 v 1109) 1109)

/-- The check of the node `1109`. -/
theorem nodeLit1109_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1109)
      (fun v ↦ residualKernel.profStage1 v 1109) 1109 nodeLit1109 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
