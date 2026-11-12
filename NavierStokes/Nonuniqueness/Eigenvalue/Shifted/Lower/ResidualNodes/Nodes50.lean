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
# The residual pairings of the lower family at the nodes 750 to 764

For every node `j` of this range, `nodeLit750` to `nodeLit764` store the packed pairings of the 25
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

/-- The packed pairings at the node `750`. -/
def nodeLit750 : ℕ := precomputed% 26775 0x176037ea07940952
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 750)
    (fun v ↦ residualKernel.profStage1 v 750) 750)

/-- The check of the node `750`. -/
theorem nodeLit750_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 750)
      (fun v ↦ residualKernel.profStage1 v 750) 750 nodeLit750 = true := by
  decide +kernel

/-- The packed pairings at the node `751`. -/
def nodeLit751 : ℕ := precomputed% 26775 0x49f0f92f408f42c9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 751)
    (fun v ↦ residualKernel.profStage1 v 751) 751)

/-- The check of the node `751`. -/
theorem nodeLit751_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 751)
      (fun v ↦ residualKernel.profStage1 v 751) 751 nodeLit751 = true := by
  decide +kernel

/-- The packed pairings at the node `752`. -/
def nodeLit752 : ℕ := precomputed% 26775 0xc3865b6313c19d69
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 752)
    (fun v ↦ residualKernel.profStage1 v 752) 752)

/-- The check of the node `752`. -/
theorem nodeLit752_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 752)
      (fun v ↦ residualKernel.profStage1 v 752) 752 nodeLit752 = true := by
  decide +kernel

/-- The packed pairings at the node `753`. -/
def nodeLit753 : ℕ := precomputed% 26775 0x7a9f379a03759203
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 753)
    (fun v ↦ residualKernel.profStage1 v 753) 753)

/-- The check of the node `753`. -/
theorem nodeLit753_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 753)
      (fun v ↦ residualKernel.profStage1 v 753) 753 nodeLit753 = true := by
  decide +kernel

/-- The packed pairings at the node `754`. -/
def nodeLit754 : ℕ := precomputed% 26775 0x790279883dd0653f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 754)
    (fun v ↦ residualKernel.profStage1 v 754) 754)

/-- The check of the node `754`. -/
theorem nodeLit754_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 754)
      (fun v ↦ residualKernel.profStage1 v 754) 754 nodeLit754 = true := by
  decide +kernel

/-- The packed pairings at the node `755`. -/
def nodeLit755 : ℕ := precomputed% 26775 0x363d12523d09520b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 755)
    (fun v ↦ residualKernel.profStage1 v 755) 755)

/-- The check of the node `755`. -/
theorem nodeLit755_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 755)
      (fun v ↦ residualKernel.profStage1 v 755) 755 nodeLit755 = true := by
  decide +kernel

/-- The packed pairings at the node `756`. -/
def nodeLit756 : ℕ := precomputed% 26775 0xf679aa26767503f9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 756)
    (fun v ↦ residualKernel.profStage1 v 756) 756)

/-- The check of the node `756`. -/
theorem nodeLit756_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 756)
      (fun v ↦ residualKernel.profStage1 v 756) 756 nodeLit756 = true := by
  decide +kernel

/-- The packed pairings at the node `757`. -/
def nodeLit757 : ℕ := precomputed% 26775 0x879291cb72d346a6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 757)
    (fun v ↦ residualKernel.profStage1 v 757) 757)

/-- The check of the node `757`. -/
theorem nodeLit757_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 757)
      (fun v ↦ residualKernel.profStage1 v 757) 757 nodeLit757 = true := by
  decide +kernel

/-- The packed pairings at the node `758`. -/
def nodeLit758 : ℕ := precomputed% 26775 0xcc2bde725d015ebd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 758)
    (fun v ↦ residualKernel.profStage1 v 758) 758)

/-- The check of the node `758`. -/
theorem nodeLit758_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 758)
      (fun v ↦ residualKernel.profStage1 v 758) 758 nodeLit758 = true := by
  decide +kernel

/-- The packed pairings at the node `759`. -/
def nodeLit759 : ℕ := precomputed% 26775 0xaf250076355b3dc5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 759)
    (fun v ↦ residualKernel.profStage1 v 759) 759)

/-- The check of the node `759`. -/
theorem nodeLit759_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 759)
      (fun v ↦ residualKernel.profStage1 v 759) 759 nodeLit759 = true := by
  decide +kernel

/-- The packed pairings at the node `760`. -/
def nodeLit760 : ℕ := precomputed% 26775 0x08ea54c0969c7b84
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 760)
    (fun v ↦ residualKernel.profStage1 v 760) 760)

/-- The check of the node `760`. -/
theorem nodeLit760_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 760)
      (fun v ↦ residualKernel.profStage1 v 760) 760 nodeLit760 = true := by
  decide +kernel

/-- The packed pairings at the node `761`. -/
def nodeLit761 : ℕ := precomputed% 26775 0xd79500d9c63d641a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 761)
    (fun v ↦ residualKernel.profStage1 v 761) 761)

/-- The check of the node `761`. -/
theorem nodeLit761_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 761)
      (fun v ↦ residualKernel.profStage1 v 761) 761 nodeLit761 = true := by
  decide +kernel

/-- The packed pairings at the node `762`. -/
def nodeLit762 : ℕ := precomputed% 26775 0x0843ecc75e67713c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 762)
    (fun v ↦ residualKernel.profStage1 v 762) 762)

/-- The check of the node `762`. -/
theorem nodeLit762_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 762)
      (fun v ↦ residualKernel.profStage1 v 762) 762 nodeLit762 = true := by
  decide +kernel

/-- The packed pairings at the node `763`. -/
def nodeLit763 : ℕ := precomputed% 26775 0x3224247e67c3a486
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 763)
    (fun v ↦ residualKernel.profStage1 v 763) 763)

/-- The check of the node `763`. -/
theorem nodeLit763_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 763)
      (fun v ↦ residualKernel.profStage1 v 763) 763 nodeLit763 = true := by
  decide +kernel

/-- The packed pairings at the node `764`. -/
def nodeLit764 : ℕ := precomputed% 26775 0xdf689b8306233d11
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 764)
    (fun v ↦ residualKernel.profStage1 v 764) 764)

/-- The check of the node `764`. -/
theorem nodeLit764_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 764)
      (fun v ↦ residualKernel.profStage1 v 764) 764 nodeLit764 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
