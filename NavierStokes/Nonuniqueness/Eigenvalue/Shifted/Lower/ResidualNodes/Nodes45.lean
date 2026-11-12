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
# The residual pairings of the lower family at the nodes 675 to 689

For every node `j` of this range, `nodeLit675` to `nodeLit689` store the packed pairings of the 25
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

/-- The packed pairings at the node `675`. -/
def nodeLit675 : ℕ := precomputed% 26775 0xbd0ad1d1c07d39e5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 675)
    (fun v ↦ residualKernel.profStage1 v 675) 675)

/-- The check of the node `675`. -/
theorem nodeLit675_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 675)
      (fun v ↦ residualKernel.profStage1 v 675) 675 nodeLit675 = true := by
  decide +kernel

/-- The packed pairings at the node `676`. -/
def nodeLit676 : ℕ := precomputed% 26775 0x7cc4b90260cb5b62
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 676)
    (fun v ↦ residualKernel.profStage1 v 676) 676)

/-- The check of the node `676`. -/
theorem nodeLit676_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 676)
      (fun v ↦ residualKernel.profStage1 v 676) 676 nodeLit676 = true := by
  decide +kernel

/-- The packed pairings at the node `677`. -/
def nodeLit677 : ℕ := precomputed% 26775 0x2f80a390e264a66e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 677)
    (fun v ↦ residualKernel.profStage1 v 677) 677)

/-- The check of the node `677`. -/
theorem nodeLit677_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 677)
      (fun v ↦ residualKernel.profStage1 v 677) 677 nodeLit677 = true := by
  decide +kernel

/-- The packed pairings at the node `678`. -/
def nodeLit678 : ℕ := precomputed% 26775 0x8df283b8ca91e94e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 678)
    (fun v ↦ residualKernel.profStage1 v 678) 678)

/-- The check of the node `678`. -/
theorem nodeLit678_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 678)
      (fun v ↦ residualKernel.profStage1 v 678) 678 nodeLit678 = true := by
  decide +kernel

/-- The packed pairings at the node `679`. -/
def nodeLit679 : ℕ := precomputed% 26775 0xc65a527888d717ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 679)
    (fun v ↦ residualKernel.profStage1 v 679) 679)

/-- The check of the node `679`. -/
theorem nodeLit679_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 679)
      (fun v ↦ residualKernel.profStage1 v 679) 679 nodeLit679 = true := by
  decide +kernel

/-- The packed pairings at the node `680`. -/
def nodeLit680 : ℕ := precomputed% 26775 0xcaadcc01e48ca3da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 680)
    (fun v ↦ residualKernel.profStage1 v 680) 680)

/-- The check of the node `680`. -/
theorem nodeLit680_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 680)
      (fun v ↦ residualKernel.profStage1 v 680) 680 nodeLit680 = true := by
  decide +kernel

/-- The packed pairings at the node `681`. -/
def nodeLit681 : ℕ := precomputed% 26775 0xd50348faca98d183
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 681)
    (fun v ↦ residualKernel.profStage1 v 681) 681)

/-- The check of the node `681`. -/
theorem nodeLit681_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 681)
      (fun v ↦ residualKernel.profStage1 v 681) 681 nodeLit681 = true := by
  decide +kernel

/-- The packed pairings at the node `682`. -/
def nodeLit682 : ℕ := precomputed% 26775 0x3665744ff60f9cf6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 682)
    (fun v ↦ residualKernel.profStage1 v 682) 682)

/-- The check of the node `682`. -/
theorem nodeLit682_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 682)
      (fun v ↦ residualKernel.profStage1 v 682) 682 nodeLit682 = true := by
  decide +kernel

/-- The packed pairings at the node `683`. -/
def nodeLit683 : ℕ := precomputed% 26775 0xd85745568d55e4db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 683)
    (fun v ↦ residualKernel.profStage1 v 683) 683)

/-- The check of the node `683`. -/
theorem nodeLit683_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 683)
      (fun v ↦ residualKernel.profStage1 v 683) 683 nodeLit683 = true := by
  decide +kernel

/-- The packed pairings at the node `684`. -/
def nodeLit684 : ℕ := precomputed% 26775 0x8647bef59311689b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 684)
    (fun v ↦ residualKernel.profStage1 v 684) 684)

/-- The check of the node `684`. -/
theorem nodeLit684_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 684)
      (fun v ↦ residualKernel.profStage1 v 684) 684 nodeLit684 = true := by
  decide +kernel

/-- The packed pairings at the node `685`. -/
def nodeLit685 : ℕ := precomputed% 26775 0x618e503930175600
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 685)
    (fun v ↦ residualKernel.profStage1 v 685) 685)

/-- The check of the node `685`. -/
theorem nodeLit685_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 685)
      (fun v ↦ residualKernel.profStage1 v 685) 685 nodeLit685 = true := by
  decide +kernel

/-- The packed pairings at the node `686`. -/
def nodeLit686 : ℕ := precomputed% 26775 0xa29598ea0fc142e7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 686)
    (fun v ↦ residualKernel.profStage1 v 686) 686)

/-- The check of the node `686`. -/
theorem nodeLit686_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 686)
      (fun v ↦ residualKernel.profStage1 v 686) 686 nodeLit686 = true := by
  decide +kernel

/-- The packed pairings at the node `687`. -/
def nodeLit687 : ℕ := precomputed% 26775 0xb8d3d172615c3a3a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 687)
    (fun v ↦ residualKernel.profStage1 v 687) 687)

/-- The check of the node `687`. -/
theorem nodeLit687_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 687)
      (fun v ↦ residualKernel.profStage1 v 687) 687 nodeLit687 = true := by
  decide +kernel

/-- The packed pairings at the node `688`. -/
def nodeLit688 : ℕ := precomputed% 26775 0x7a0eb76f5d1f0c82
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 688)
    (fun v ↦ residualKernel.profStage1 v 688) 688)

/-- The check of the node `688`. -/
theorem nodeLit688_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 688)
      (fun v ↦ residualKernel.profStage1 v 688) 688 nodeLit688 = true := by
  decide +kernel

/-- The packed pairings at the node `689`. -/
def nodeLit689 : ℕ := precomputed% 26775 0x1248c12d105cb9fb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 689)
    (fun v ↦ residualKernel.profStage1 v 689) 689)

/-- The check of the node `689`. -/
theorem nodeLit689_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 689)
      (fun v ↦ residualKernel.profStage1 v 689) 689 nodeLit689 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
