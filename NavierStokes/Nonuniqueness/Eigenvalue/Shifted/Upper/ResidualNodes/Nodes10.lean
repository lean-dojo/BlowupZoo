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
# The residual pairings of the upper family at the nodes 150 to 164

For every node `j` of this range, `nodeLit150` to `nodeLit164` store the packed pairings of the 25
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

/-- The packed pairings at the node `150`. -/
def nodeLit150 : ℕ := precomputed% 26775 0x323965595577986d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 150)
    (fun v ↦ residualKernel.profStage1 v 150) 150)

/-- The check of the node `150`. -/
theorem nodeLit150_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 150)
      (fun v ↦ residualKernel.profStage1 v 150) 150 nodeLit150 = true := by
  decide +kernel

/-- The packed pairings at the node `151`. -/
def nodeLit151 : ℕ := precomputed% 26775 0xfb4175aa132dced1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 151)
    (fun v ↦ residualKernel.profStage1 v 151) 151)

/-- The check of the node `151`. -/
theorem nodeLit151_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 151)
      (fun v ↦ residualKernel.profStage1 v 151) 151 nodeLit151 = true := by
  decide +kernel

/-- The packed pairings at the node `152`. -/
def nodeLit152 : ℕ := precomputed% 26775 0xa18340b62159bdf7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 152)
    (fun v ↦ residualKernel.profStage1 v 152) 152)

/-- The check of the node `152`. -/
theorem nodeLit152_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 152)
      (fun v ↦ residualKernel.profStage1 v 152) 152 nodeLit152 = true := by
  decide +kernel

/-- The packed pairings at the node `153`. -/
def nodeLit153 : ℕ := precomputed% 26775 0xbb2fd95842d4caed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 153)
    (fun v ↦ residualKernel.profStage1 v 153) 153)

/-- The check of the node `153`. -/
theorem nodeLit153_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 153)
      (fun v ↦ residualKernel.profStage1 v 153) 153 nodeLit153 = true := by
  decide +kernel

/-- The packed pairings at the node `154`. -/
def nodeLit154 : ℕ := precomputed% 26775 0xaf713d67945fdf6b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 154)
    (fun v ↦ residualKernel.profStage1 v 154) 154)

/-- The check of the node `154`. -/
theorem nodeLit154_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 154)
      (fun v ↦ residualKernel.profStage1 v 154) 154 nodeLit154 = true := by
  decide +kernel

/-- The packed pairings at the node `155`. -/
def nodeLit155 : ℕ := precomputed% 26775 0x9353fe5415444f01
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 155)
    (fun v ↦ residualKernel.profStage1 v 155) 155)

/-- The check of the node `155`. -/
theorem nodeLit155_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 155)
      (fun v ↦ residualKernel.profStage1 v 155) 155 nodeLit155 = true := by
  decide +kernel

/-- The packed pairings at the node `156`. -/
def nodeLit156 : ℕ := precomputed% 26775 0x7cd12275d0df6a67
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 156)
    (fun v ↦ residualKernel.profStage1 v 156) 156)

/-- The check of the node `156`. -/
theorem nodeLit156_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 156)
      (fun v ↦ residualKernel.profStage1 v 156) 156 nodeLit156 = true := by
  decide +kernel

/-- The packed pairings at the node `157`. -/
def nodeLit157 : ℕ := precomputed% 26775 0x367ff9fc5eba18e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 157)
    (fun v ↦ residualKernel.profStage1 v 157) 157)

/-- The check of the node `157`. -/
theorem nodeLit157_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 157)
      (fun v ↦ residualKernel.profStage1 v 157) 157 nodeLit157 = true := by
  decide +kernel

/-- The packed pairings at the node `158`. -/
def nodeLit158 : ℕ := precomputed% 26775 0x5af276f479a10498
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 158)
    (fun v ↦ residualKernel.profStage1 v 158) 158)

/-- The check of the node `158`. -/
theorem nodeLit158_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 158)
      (fun v ↦ residualKernel.profStage1 v 158) 158 nodeLit158 = true := by
  decide +kernel

/-- The packed pairings at the node `159`. -/
def nodeLit159 : ℕ := precomputed% 26775 0x43143e162a3a7a91
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 159)
    (fun v ↦ residualKernel.profStage1 v 159) 159)

/-- The check of the node `159`. -/
theorem nodeLit159_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 159)
      (fun v ↦ residualKernel.profStage1 v 159) 159 nodeLit159 = true := by
  decide +kernel

/-- The packed pairings at the node `160`. -/
def nodeLit160 : ℕ := precomputed% 26775 0x856434ee6b6f3479
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 160)
    (fun v ↦ residualKernel.profStage1 v 160) 160)

/-- The check of the node `160`. -/
theorem nodeLit160_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 160)
      (fun v ↦ residualKernel.profStage1 v 160) 160 nodeLit160 = true := by
  decide +kernel

/-- The packed pairings at the node `161`. -/
def nodeLit161 : ℕ := precomputed% 26775 0xd49ffe9771730fdc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 161)
    (fun v ↦ residualKernel.profStage1 v 161) 161)

/-- The check of the node `161`. -/
theorem nodeLit161_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 161)
      (fun v ↦ residualKernel.profStage1 v 161) 161 nodeLit161 = true := by
  decide +kernel

/-- The packed pairings at the node `162`. -/
def nodeLit162 : ℕ := precomputed% 26775 0xcf63ee5bfefbc50e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 162)
    (fun v ↦ residualKernel.profStage1 v 162) 162)

/-- The check of the node `162`. -/
theorem nodeLit162_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 162)
      (fun v ↦ residualKernel.profStage1 v 162) 162 nodeLit162 = true := by
  decide +kernel

/-- The packed pairings at the node `163`. -/
def nodeLit163 : ℕ := precomputed% 26775 0x1b7746e3e0927b9d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 163)
    (fun v ↦ residualKernel.profStage1 v 163) 163)

/-- The check of the node `163`. -/
theorem nodeLit163_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 163)
      (fun v ↦ residualKernel.profStage1 v 163) 163 nodeLit163 = true := by
  decide +kernel

/-- The packed pairings at the node `164`. -/
def nodeLit164 : ℕ := precomputed% 26775 0x544ef8eb21c6dfd1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 164)
    (fun v ↦ residualKernel.profStage1 v 164) 164)

/-- The check of the node `164`. -/
theorem nodeLit164_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 164)
      (fun v ↦ residualKernel.profStage1 v 164) 164 nodeLit164 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
