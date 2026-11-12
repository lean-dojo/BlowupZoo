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
# The residual pairings of the upper family at the nodes 135 to 149

For every node `j` of this range, `nodeLit135` to `nodeLit149` store the packed pairings of the 25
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

/-- The packed pairings at the node `135`. -/
def nodeLit135 : ℕ := precomputed% 26775 0x2f94d8abed6b7930
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 135)
    (fun v ↦ residualKernel.profStage1 v 135) 135)

/-- The check of the node `135`. -/
theorem nodeLit135_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 135)
      (fun v ↦ residualKernel.profStage1 v 135) 135 nodeLit135 = true := by
  decide +kernel

/-- The packed pairings at the node `136`. -/
def nodeLit136 : ℕ := precomputed% 26775 0x19f75f8fc98ee08b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 136)
    (fun v ↦ residualKernel.profStage1 v 136) 136)

/-- The check of the node `136`. -/
theorem nodeLit136_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 136)
      (fun v ↦ residualKernel.profStage1 v 136) 136 nodeLit136 = true := by
  decide +kernel

/-- The packed pairings at the node `137`. -/
def nodeLit137 : ℕ := precomputed% 26775 0x7a66e1d63bbc8c65
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 137)
    (fun v ↦ residualKernel.profStage1 v 137) 137)

/-- The check of the node `137`. -/
theorem nodeLit137_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 137)
      (fun v ↦ residualKernel.profStage1 v 137) 137 nodeLit137 = true := by
  decide +kernel

/-- The packed pairings at the node `138`. -/
def nodeLit138 : ℕ := precomputed% 26775 0x9c1ab30465c067c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 138)
    (fun v ↦ residualKernel.profStage1 v 138) 138)

/-- The check of the node `138`. -/
theorem nodeLit138_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 138)
      (fun v ↦ residualKernel.profStage1 v 138) 138 nodeLit138 = true := by
  decide +kernel

/-- The packed pairings at the node `139`. -/
def nodeLit139 : ℕ := precomputed% 26775 0x06731b6d4d51373b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 139)
    (fun v ↦ residualKernel.profStage1 v 139) 139)

/-- The check of the node `139`. -/
theorem nodeLit139_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 139)
      (fun v ↦ residualKernel.profStage1 v 139) 139 nodeLit139 = true := by
  decide +kernel

/-- The packed pairings at the node `140`. -/
def nodeLit140 : ℕ := precomputed% 26775 0x9f6dba39d4e9113e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 140)
    (fun v ↦ residualKernel.profStage1 v 140) 140)

/-- The check of the node `140`. -/
theorem nodeLit140_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 140)
      (fun v ↦ residualKernel.profStage1 v 140) 140 nodeLit140 = true := by
  decide +kernel

/-- The packed pairings at the node `141`. -/
def nodeLit141 : ℕ := precomputed% 26775 0x8b28fef0336a4406
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 141)
    (fun v ↦ residualKernel.profStage1 v 141) 141)

/-- The check of the node `141`. -/
theorem nodeLit141_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 141)
      (fun v ↦ residualKernel.profStage1 v 141) 141 nodeLit141 = true := by
  decide +kernel

/-- The packed pairings at the node `142`. -/
def nodeLit142 : ℕ := precomputed% 26775 0xfce5f25080e34ba0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 142)
    (fun v ↦ residualKernel.profStage1 v 142) 142)

/-- The check of the node `142`. -/
theorem nodeLit142_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 142)
      (fun v ↦ residualKernel.profStage1 v 142) 142 nodeLit142 = true := by
  decide +kernel

/-- The packed pairings at the node `143`. -/
def nodeLit143 : ℕ := precomputed% 26775 0x8d3a5be02c9f0db5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 143)
    (fun v ↦ residualKernel.profStage1 v 143) 143)

/-- The check of the node `143`. -/
theorem nodeLit143_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 143)
      (fun v ↦ residualKernel.profStage1 v 143) 143 nodeLit143 = true := by
  decide +kernel

/-- The packed pairings at the node `144`. -/
def nodeLit144 : ℕ := precomputed% 26775 0x2a5df0c177a486ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 144)
    (fun v ↦ residualKernel.profStage1 v 144) 144)

/-- The check of the node `144`. -/
theorem nodeLit144_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 144)
      (fun v ↦ residualKernel.profStage1 v 144) 144 nodeLit144 = true := by
  decide +kernel

/-- The packed pairings at the node `145`. -/
def nodeLit145 : ℕ := precomputed% 26775 0x05090b599c8951ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 145)
    (fun v ↦ residualKernel.profStage1 v 145) 145)

/-- The check of the node `145`. -/
theorem nodeLit145_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 145)
      (fun v ↦ residualKernel.profStage1 v 145) 145 nodeLit145 = true := by
  decide +kernel

/-- The packed pairings at the node `146`. -/
def nodeLit146 : ℕ := precomputed% 26775 0x669a6b1676499751
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 146)
    (fun v ↦ residualKernel.profStage1 v 146) 146)

/-- The check of the node `146`. -/
theorem nodeLit146_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 146)
      (fun v ↦ residualKernel.profStage1 v 146) 146 nodeLit146 = true := by
  decide +kernel

/-- The packed pairings at the node `147`. -/
def nodeLit147 : ℕ := precomputed% 26775 0x8ca565a79667004b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 147)
    (fun v ↦ residualKernel.profStage1 v 147) 147)

/-- The check of the node `147`. -/
theorem nodeLit147_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 147)
      (fun v ↦ residualKernel.profStage1 v 147) 147 nodeLit147 = true := by
  decide +kernel

/-- The packed pairings at the node `148`. -/
def nodeLit148 : ℕ := precomputed% 26775 0xd9260956484ae95f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 148)
    (fun v ↦ residualKernel.profStage1 v 148) 148)

/-- The check of the node `148`. -/
theorem nodeLit148_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 148)
      (fun v ↦ residualKernel.profStage1 v 148) 148 nodeLit148 = true := by
  decide +kernel

/-- The packed pairings at the node `149`. -/
def nodeLit149 : ℕ := precomputed% 26775 0x4c93a75694c25b2f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 149)
    (fun v ↦ residualKernel.profStage1 v 149) 149)

/-- The check of the node `149`. -/
theorem nodeLit149_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 149)
      (fun v ↦ residualKernel.profStage1 v 149) 149 nodeLit149 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
