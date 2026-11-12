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
# The residual pairings of the lower family at the nodes 1125 to 1139

For every node `j` of this range, `nodeLit1125` to `nodeLit1139` store the packed pairings of the 25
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

/-- The packed pairings at the node `1125`. -/
def nodeLit1125 : ℕ := precomputed% 26775 0x9fe372580c89e811
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1125)
    (fun v ↦ residualKernel.profStage1 v 1125) 1125)

/-- The check of the node `1125`. -/
theorem nodeLit1125_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1125)
      (fun v ↦ residualKernel.profStage1 v 1125) 1125 nodeLit1125 = true := by
  decide +kernel

/-- The packed pairings at the node `1126`. -/
def nodeLit1126 : ℕ := precomputed% 26775 0x0c1f82985d95edec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1126)
    (fun v ↦ residualKernel.profStage1 v 1126) 1126)

/-- The check of the node `1126`. -/
theorem nodeLit1126_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1126)
      (fun v ↦ residualKernel.profStage1 v 1126) 1126 nodeLit1126 = true := by
  decide +kernel

/-- The packed pairings at the node `1127`. -/
def nodeLit1127 : ℕ := precomputed% 26775 0xaae252f3f805b7ad
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1127)
    (fun v ↦ residualKernel.profStage1 v 1127) 1127)

/-- The check of the node `1127`. -/
theorem nodeLit1127_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1127)
      (fun v ↦ residualKernel.profStage1 v 1127) 1127 nodeLit1127 = true := by
  decide +kernel

/-- The packed pairings at the node `1128`. -/
def nodeLit1128 : ℕ := precomputed% 26775 0xe8ae0586fd4347a8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1128)
    (fun v ↦ residualKernel.profStage1 v 1128) 1128)

/-- The check of the node `1128`. -/
theorem nodeLit1128_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1128)
      (fun v ↦ residualKernel.profStage1 v 1128) 1128 nodeLit1128 = true := by
  decide +kernel

/-- The packed pairings at the node `1129`. -/
def nodeLit1129 : ℕ := precomputed% 26775 0xca52ec521245e124
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1129)
    (fun v ↦ residualKernel.profStage1 v 1129) 1129)

/-- The check of the node `1129`. -/
theorem nodeLit1129_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1129)
      (fun v ↦ residualKernel.profStage1 v 1129) 1129 nodeLit1129 = true := by
  decide +kernel

/-- The packed pairings at the node `1130`. -/
def nodeLit1130 : ℕ := precomputed% 26775 0x826ee36fc478e2ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1130)
    (fun v ↦ residualKernel.profStage1 v 1130) 1130)

/-- The check of the node `1130`. -/
theorem nodeLit1130_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1130)
      (fun v ↦ residualKernel.profStage1 v 1130) 1130 nodeLit1130 = true := by
  decide +kernel

/-- The packed pairings at the node `1131`. -/
def nodeLit1131 : ℕ := precomputed% 26775 0xbe077da135c0b1fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1131)
    (fun v ↦ residualKernel.profStage1 v 1131) 1131)

/-- The check of the node `1131`. -/
theorem nodeLit1131_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1131)
      (fun v ↦ residualKernel.profStage1 v 1131) 1131 nodeLit1131 = true := by
  decide +kernel

/-- The packed pairings at the node `1132`. -/
def nodeLit1132 : ℕ := precomputed% 26775 0x06451474d3707b01
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1132)
    (fun v ↦ residualKernel.profStage1 v 1132) 1132)

/-- The check of the node `1132`. -/
theorem nodeLit1132_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1132)
      (fun v ↦ residualKernel.profStage1 v 1132) 1132 nodeLit1132 = true := by
  decide +kernel

/-- The packed pairings at the node `1133`. -/
def nodeLit1133 : ℕ := precomputed% 26775 0x629d211f2c93fbf0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1133)
    (fun v ↦ residualKernel.profStage1 v 1133) 1133)

/-- The check of the node `1133`. -/
theorem nodeLit1133_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1133)
      (fun v ↦ residualKernel.profStage1 v 1133) 1133 nodeLit1133 = true := by
  decide +kernel

/-- The packed pairings at the node `1134`. -/
def nodeLit1134 : ℕ := precomputed% 26775 0x4f9063d62199e648
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1134)
    (fun v ↦ residualKernel.profStage1 v 1134) 1134)

/-- The check of the node `1134`. -/
theorem nodeLit1134_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1134)
      (fun v ↦ residualKernel.profStage1 v 1134) 1134 nodeLit1134 = true := by
  decide +kernel

/-- The packed pairings at the node `1135`. -/
def nodeLit1135 : ℕ := precomputed% 26775 0xb2142766ebb63203
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1135)
    (fun v ↦ residualKernel.profStage1 v 1135) 1135)

/-- The check of the node `1135`. -/
theorem nodeLit1135_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1135)
      (fun v ↦ residualKernel.profStage1 v 1135) 1135 nodeLit1135 = true := by
  decide +kernel

/-- The packed pairings at the node `1136`. -/
def nodeLit1136 : ℕ := precomputed% 26775 0x3bd1dda5d53ff40a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1136)
    (fun v ↦ residualKernel.profStage1 v 1136) 1136)

/-- The check of the node `1136`. -/
theorem nodeLit1136_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1136)
      (fun v ↦ residualKernel.profStage1 v 1136) 1136 nodeLit1136 = true := by
  decide +kernel

/-- The packed pairings at the node `1137`. -/
def nodeLit1137 : ℕ := precomputed% 26775 0x462efc11756d73e9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1137)
    (fun v ↦ residualKernel.profStage1 v 1137) 1137)

/-- The check of the node `1137`. -/
theorem nodeLit1137_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1137)
      (fun v ↦ residualKernel.profStage1 v 1137) 1137 nodeLit1137 = true := by
  decide +kernel

/-- The packed pairings at the node `1138`. -/
def nodeLit1138 : ℕ := precomputed% 26775 0xeac3410e5b20b4b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1138)
    (fun v ↦ residualKernel.profStage1 v 1138) 1138)

/-- The check of the node `1138`. -/
theorem nodeLit1138_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1138)
      (fun v ↦ residualKernel.profStage1 v 1138) 1138 nodeLit1138 = true := by
  decide +kernel

/-- The packed pairings at the node `1139`. -/
def nodeLit1139 : ℕ := precomputed% 26775 0xcaa83d4e4301319f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1139)
    (fun v ↦ residualKernel.profStage1 v 1139) 1139)

/-- The check of the node `1139`. -/
theorem nodeLit1139_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1139)
      (fun v ↦ residualKernel.profStage1 v 1139) 1139 nodeLit1139 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
