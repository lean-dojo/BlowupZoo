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
# The residual pairings of the upper family at the nodes 780 to 794

For every node `j` of this range, `nodeLit780` to `nodeLit794` store the packed pairings of the 25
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

/-- The packed pairings at the node `780`. -/
def nodeLit780 : ℕ := precomputed% 26775 0x3ee6af106adc51e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 780)
    (fun v ↦ residualKernel.profStage1 v 780) 780)

/-- The check of the node `780`. -/
theorem nodeLit780_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 780)
      (fun v ↦ residualKernel.profStage1 v 780) 780 nodeLit780 = true := by
  decide +kernel

/-- The packed pairings at the node `781`. -/
def nodeLit781 : ℕ := precomputed% 26775 0xb5df60ea89f4f6e5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 781)
    (fun v ↦ residualKernel.profStage1 v 781) 781)

/-- The check of the node `781`. -/
theorem nodeLit781_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 781)
      (fun v ↦ residualKernel.profStage1 v 781) 781 nodeLit781 = true := by
  decide +kernel

/-- The packed pairings at the node `782`. -/
def nodeLit782 : ℕ := precomputed% 26775 0xf66aaefffe766201
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 782)
    (fun v ↦ residualKernel.profStage1 v 782) 782)

/-- The check of the node `782`. -/
theorem nodeLit782_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 782)
      (fun v ↦ residualKernel.profStage1 v 782) 782 nodeLit782 = true := by
  decide +kernel

/-- The packed pairings at the node `783`. -/
def nodeLit783 : ℕ := precomputed% 26775 0x3cf630bc7adc418f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 783)
    (fun v ↦ residualKernel.profStage1 v 783) 783)

/-- The check of the node `783`. -/
theorem nodeLit783_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 783)
      (fun v ↦ residualKernel.profStage1 v 783) 783 nodeLit783 = true := by
  decide +kernel

/-- The packed pairings at the node `784`. -/
def nodeLit784 : ℕ := precomputed% 26775 0x52b8f7b3deadc99c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 784)
    (fun v ↦ residualKernel.profStage1 v 784) 784)

/-- The check of the node `784`. -/
theorem nodeLit784_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 784)
      (fun v ↦ residualKernel.profStage1 v 784) 784 nodeLit784 = true := by
  decide +kernel

/-- The packed pairings at the node `785`. -/
def nodeLit785 : ℕ := precomputed% 26775 0xe8faa966a15daf5a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 785)
    (fun v ↦ residualKernel.profStage1 v 785) 785)

/-- The check of the node `785`. -/
theorem nodeLit785_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 785)
      (fun v ↦ residualKernel.profStage1 v 785) 785 nodeLit785 = true := by
  decide +kernel

/-- The packed pairings at the node `786`. -/
def nodeLit786 : ℕ := precomputed% 26775 0xa7e9fe5c7061f483
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 786)
    (fun v ↦ residualKernel.profStage1 v 786) 786)

/-- The check of the node `786`. -/
theorem nodeLit786_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 786)
      (fun v ↦ residualKernel.profStage1 v 786) 786 nodeLit786 = true := by
  decide +kernel

/-- The packed pairings at the node `787`. -/
def nodeLit787 : ℕ := precomputed% 26775 0xf86d8c757bdd939c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 787)
    (fun v ↦ residualKernel.profStage1 v 787) 787)

/-- The check of the node `787`. -/
theorem nodeLit787_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 787)
      (fun v ↦ residualKernel.profStage1 v 787) 787 nodeLit787 = true := by
  decide +kernel

/-- The packed pairings at the node `788`. -/
def nodeLit788 : ℕ := precomputed% 26775 0xc88c17c29f642632
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 788)
    (fun v ↦ residualKernel.profStage1 v 788) 788)

/-- The check of the node `788`. -/
theorem nodeLit788_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 788)
      (fun v ↦ residualKernel.profStage1 v 788) 788 nodeLit788 = true := by
  decide +kernel

/-- The packed pairings at the node `789`. -/
def nodeLit789 : ℕ := precomputed% 26775 0x11ba808e6f1c403f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 789)
    (fun v ↦ residualKernel.profStage1 v 789) 789)

/-- The check of the node `789`. -/
theorem nodeLit789_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 789)
      (fun v ↦ residualKernel.profStage1 v 789) 789 nodeLit789 = true := by
  decide +kernel

/-- The packed pairings at the node `790`. -/
def nodeLit790 : ℕ := precomputed% 26775 0x9c6f647335c519b1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 790)
    (fun v ↦ residualKernel.profStage1 v 790) 790)

/-- The check of the node `790`. -/
theorem nodeLit790_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 790)
      (fun v ↦ residualKernel.profStage1 v 790) 790 nodeLit790 = true := by
  decide +kernel

/-- The packed pairings at the node `791`. -/
def nodeLit791 : ℕ := precomputed% 26775 0x9e6d79ed8a1f90c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 791)
    (fun v ↦ residualKernel.profStage1 v 791) 791)

/-- The check of the node `791`. -/
theorem nodeLit791_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 791)
      (fun v ↦ residualKernel.profStage1 v 791) 791 nodeLit791 = true := by
  decide +kernel

/-- The packed pairings at the node `792`. -/
def nodeLit792 : ℕ := precomputed% 26775 0x7b904c731f71b9dc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 792)
    (fun v ↦ residualKernel.profStage1 v 792) 792)

/-- The check of the node `792`. -/
theorem nodeLit792_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 792)
      (fun v ↦ residualKernel.profStage1 v 792) 792 nodeLit792 = true := by
  decide +kernel

/-- The packed pairings at the node `793`. -/
def nodeLit793 : ℕ := precomputed% 26775 0x4b4209a4083feaf3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 793)
    (fun v ↦ residualKernel.profStage1 v 793) 793)

/-- The check of the node `793`. -/
theorem nodeLit793_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 793)
      (fun v ↦ residualKernel.profStage1 v 793) 793 nodeLit793 = true := by
  decide +kernel

/-- The packed pairings at the node `794`. -/
def nodeLit794 : ℕ := precomputed% 26775 0x893eee241c538474
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 794)
    (fun v ↦ residualKernel.profStage1 v 794) 794)

/-- The check of the node `794`. -/
theorem nodeLit794_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 794)
      (fun v ↦ residualKernel.profStage1 v 794) 794 nodeLit794 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
