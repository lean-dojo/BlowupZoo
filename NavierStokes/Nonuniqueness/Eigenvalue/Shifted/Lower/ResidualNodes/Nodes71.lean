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
# The residual pairings of the lower family at the nodes 1065 to 1079

For every node `j` of this range, `nodeLit1065` to `nodeLit1079` store the packed pairings of the 25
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

/-- The packed pairings at the node `1065`. -/
def nodeLit1065 : ℕ := precomputed% 26775 0x9788a443ecff7ab7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1065)
    (fun v ↦ residualKernel.profStage1 v 1065) 1065)

/-- The check of the node `1065`. -/
theorem nodeLit1065_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1065)
      (fun v ↦ residualKernel.profStage1 v 1065) 1065 nodeLit1065 = true := by
  decide +kernel

/-- The packed pairings at the node `1066`. -/
def nodeLit1066 : ℕ := precomputed% 26775 0xf39ee5dc0180fe98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1066)
    (fun v ↦ residualKernel.profStage1 v 1066) 1066)

/-- The check of the node `1066`. -/
theorem nodeLit1066_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1066)
      (fun v ↦ residualKernel.profStage1 v 1066) 1066 nodeLit1066 = true := by
  decide +kernel

/-- The packed pairings at the node `1067`. -/
def nodeLit1067 : ℕ := precomputed% 26775 0x33b99f174a226545
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1067)
    (fun v ↦ residualKernel.profStage1 v 1067) 1067)

/-- The check of the node `1067`. -/
theorem nodeLit1067_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1067)
      (fun v ↦ residualKernel.profStage1 v 1067) 1067 nodeLit1067 = true := by
  decide +kernel

/-- The packed pairings at the node `1068`. -/
def nodeLit1068 : ℕ := precomputed% 26775 0x5503281ed0dc1506
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1068)
    (fun v ↦ residualKernel.profStage1 v 1068) 1068)

/-- The check of the node `1068`. -/
theorem nodeLit1068_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1068)
      (fun v ↦ residualKernel.profStage1 v 1068) 1068 nodeLit1068 = true := by
  decide +kernel

/-- The packed pairings at the node `1069`. -/
def nodeLit1069 : ℕ := precomputed% 26775 0x9f53364ab87d0b32
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1069)
    (fun v ↦ residualKernel.profStage1 v 1069) 1069)

/-- The check of the node `1069`. -/
theorem nodeLit1069_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1069)
      (fun v ↦ residualKernel.profStage1 v 1069) 1069 nodeLit1069 = true := by
  decide +kernel

/-- The packed pairings at the node `1070`. -/
def nodeLit1070 : ℕ := precomputed% 26775 0x412524a20381d9b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1070)
    (fun v ↦ residualKernel.profStage1 v 1070) 1070)

/-- The check of the node `1070`. -/
theorem nodeLit1070_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1070)
      (fun v ↦ residualKernel.profStage1 v 1070) 1070 nodeLit1070 = true := by
  decide +kernel

/-- The packed pairings at the node `1071`. -/
def nodeLit1071 : ℕ := precomputed% 26775 0x5c2f2c39b414f86b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1071)
    (fun v ↦ residualKernel.profStage1 v 1071) 1071)

/-- The check of the node `1071`. -/
theorem nodeLit1071_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1071)
      (fun v ↦ residualKernel.profStage1 v 1071) 1071 nodeLit1071 = true := by
  decide +kernel

/-- The packed pairings at the node `1072`. -/
def nodeLit1072 : ℕ := precomputed% 26775 0x30fe619915333e6e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1072)
    (fun v ↦ residualKernel.profStage1 v 1072) 1072)

/-- The check of the node `1072`. -/
theorem nodeLit1072_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1072)
      (fun v ↦ residualKernel.profStage1 v 1072) 1072 nodeLit1072 = true := by
  decide +kernel

/-- The packed pairings at the node `1073`. -/
def nodeLit1073 : ℕ := precomputed% 26775 0x547ed14ec8a4c9fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1073)
    (fun v ↦ residualKernel.profStage1 v 1073) 1073)

/-- The check of the node `1073`. -/
theorem nodeLit1073_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1073)
      (fun v ↦ residualKernel.profStage1 v 1073) 1073 nodeLit1073 = true := by
  decide +kernel

/-- The packed pairings at the node `1074`. -/
def nodeLit1074 : ℕ := precomputed% 26775 0x22d61d2bcd203984
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1074)
    (fun v ↦ residualKernel.profStage1 v 1074) 1074)

/-- The check of the node `1074`. -/
theorem nodeLit1074_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1074)
      (fun v ↦ residualKernel.profStage1 v 1074) 1074 nodeLit1074 = true := by
  decide +kernel

/-- The packed pairings at the node `1075`. -/
def nodeLit1075 : ℕ := precomputed% 26775 0x620f3731ddde7cff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1075)
    (fun v ↦ residualKernel.profStage1 v 1075) 1075)

/-- The check of the node `1075`. -/
theorem nodeLit1075_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1075)
      (fun v ↦ residualKernel.profStage1 v 1075) 1075 nodeLit1075 = true := by
  decide +kernel

/-- The packed pairings at the node `1076`. -/
def nodeLit1076 : ℕ := precomputed% 26775 0xb2c9d0d02342be52
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1076)
    (fun v ↦ residualKernel.profStage1 v 1076) 1076)

/-- The check of the node `1076`. -/
theorem nodeLit1076_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1076)
      (fun v ↦ residualKernel.profStage1 v 1076) 1076 nodeLit1076 = true := by
  decide +kernel

/-- The packed pairings at the node `1077`. -/
def nodeLit1077 : ℕ := precomputed% 26775 0x277e78a0a6777008
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1077)
    (fun v ↦ residualKernel.profStage1 v 1077) 1077)

/-- The check of the node `1077`. -/
theorem nodeLit1077_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1077)
      (fun v ↦ residualKernel.profStage1 v 1077) 1077 nodeLit1077 = true := by
  decide +kernel

/-- The packed pairings at the node `1078`. -/
def nodeLit1078 : ℕ := precomputed% 26775 0x8f2cb85c01f6d1cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1078)
    (fun v ↦ residualKernel.profStage1 v 1078) 1078)

/-- The check of the node `1078`. -/
theorem nodeLit1078_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1078)
      (fun v ↦ residualKernel.profStage1 v 1078) 1078 nodeLit1078 = true := by
  decide +kernel

/-- The packed pairings at the node `1079`. -/
def nodeLit1079 : ℕ := precomputed% 26775 0x703094d37e9b81b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1079)
    (fun v ↦ residualKernel.profStage1 v 1079) 1079)

/-- The check of the node `1079`. -/
theorem nodeLit1079_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1079)
      (fun v ↦ residualKernel.profStage1 v 1079) 1079 nodeLit1079 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
