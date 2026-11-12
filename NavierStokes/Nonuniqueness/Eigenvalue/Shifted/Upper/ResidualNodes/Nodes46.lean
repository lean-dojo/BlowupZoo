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
# The residual pairings of the upper family at the nodes 690 to 704

For every node `j` of this range, `nodeLit690` to `nodeLit704` store the packed pairings of the 25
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

/-- The packed pairings at the node `690`. -/
def nodeLit690 : ℕ := precomputed% 26775 0x76665fa1d0c2fe57
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 690)
    (fun v ↦ residualKernel.profStage1 v 690) 690)

/-- The check of the node `690`. -/
theorem nodeLit690_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 690)
      (fun v ↦ residualKernel.profStage1 v 690) 690 nodeLit690 = true := by
  decide +kernel

/-- The packed pairings at the node `691`. -/
def nodeLit691 : ℕ := precomputed% 26775 0x5d2d33de5b5d5610
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 691)
    (fun v ↦ residualKernel.profStage1 v 691) 691)

/-- The check of the node `691`. -/
theorem nodeLit691_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 691)
      (fun v ↦ residualKernel.profStage1 v 691) 691 nodeLit691 = true := by
  decide +kernel

/-- The packed pairings at the node `692`. -/
def nodeLit692 : ℕ := precomputed% 26775 0xd272295eb25d8f87
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 692)
    (fun v ↦ residualKernel.profStage1 v 692) 692)

/-- The check of the node `692`. -/
theorem nodeLit692_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 692)
      (fun v ↦ residualKernel.profStage1 v 692) 692 nodeLit692 = true := by
  decide +kernel

/-- The packed pairings at the node `693`. -/
def nodeLit693 : ℕ := precomputed% 26775 0x15e455f4f2a5495f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 693)
    (fun v ↦ residualKernel.profStage1 v 693) 693)

/-- The check of the node `693`. -/
theorem nodeLit693_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 693)
      (fun v ↦ residualKernel.profStage1 v 693) 693 nodeLit693 = true := by
  decide +kernel

/-- The packed pairings at the node `694`. -/
def nodeLit694 : ℕ := precomputed% 26775 0xe8b1c9ca2358b08d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 694)
    (fun v ↦ residualKernel.profStage1 v 694) 694)

/-- The check of the node `694`. -/
theorem nodeLit694_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 694)
      (fun v ↦ residualKernel.profStage1 v 694) 694 nodeLit694 = true := by
  decide +kernel

/-- The packed pairings at the node `695`. -/
def nodeLit695 : ℕ := precomputed% 26775 0x8e92766913b7fb13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 695)
    (fun v ↦ residualKernel.profStage1 v 695) 695)

/-- The check of the node `695`. -/
theorem nodeLit695_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 695)
      (fun v ↦ residualKernel.profStage1 v 695) 695 nodeLit695 = true := by
  decide +kernel

/-- The packed pairings at the node `696`. -/
def nodeLit696 : ℕ := precomputed% 26775 0xacb4d2cfc40e38bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 696)
    (fun v ↦ residualKernel.profStage1 v 696) 696)

/-- The check of the node `696`. -/
theorem nodeLit696_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 696)
      (fun v ↦ residualKernel.profStage1 v 696) 696 nodeLit696 = true := by
  decide +kernel

/-- The packed pairings at the node `697`. -/
def nodeLit697 : ℕ := precomputed% 26775 0xf31a8aca09c7c16d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 697)
    (fun v ↦ residualKernel.profStage1 v 697) 697)

/-- The check of the node `697`. -/
theorem nodeLit697_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 697)
      (fun v ↦ residualKernel.profStage1 v 697) 697 nodeLit697 = true := by
  decide +kernel

/-- The packed pairings at the node `698`. -/
def nodeLit698 : ℕ := precomputed% 26775 0x548b875eca0693ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 698)
    (fun v ↦ residualKernel.profStage1 v 698) 698)

/-- The check of the node `698`. -/
theorem nodeLit698_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 698)
      (fun v ↦ residualKernel.profStage1 v 698) 698 nodeLit698 = true := by
  decide +kernel

/-- The packed pairings at the node `699`. -/
def nodeLit699 : ℕ := precomputed% 26775 0x48c61fba0d13abac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 699)
    (fun v ↦ residualKernel.profStage1 v 699) 699)

/-- The check of the node `699`. -/
theorem nodeLit699_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 699)
      (fun v ↦ residualKernel.profStage1 v 699) 699 nodeLit699 = true := by
  decide +kernel

/-- The packed pairings at the node `700`. -/
def nodeLit700 : ℕ := precomputed% 26775 0xaff8c5a720ddc9b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 700)
    (fun v ↦ residualKernel.profStage1 v 700) 700)

/-- The check of the node `700`. -/
theorem nodeLit700_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 700)
      (fun v ↦ residualKernel.profStage1 v 700) 700 nodeLit700 = true := by
  decide +kernel

/-- The packed pairings at the node `701`. -/
def nodeLit701 : ℕ := precomputed% 26775 0x8c1f28371ca3dea8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 701)
    (fun v ↦ residualKernel.profStage1 v 701) 701)

/-- The check of the node `701`. -/
theorem nodeLit701_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 701)
      (fun v ↦ residualKernel.profStage1 v 701) 701 nodeLit701 = true := by
  decide +kernel

/-- The packed pairings at the node `702`. -/
def nodeLit702 : ℕ := precomputed% 26775 0x1b8643cd4cc857c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 702)
    (fun v ↦ residualKernel.profStage1 v 702) 702)

/-- The check of the node `702`. -/
theorem nodeLit702_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 702)
      (fun v ↦ residualKernel.profStage1 v 702) 702 nodeLit702 = true := by
  decide +kernel

/-- The packed pairings at the node `703`. -/
def nodeLit703 : ℕ := precomputed% 26775 0xa672fc1796df1df9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 703)
    (fun v ↦ residualKernel.profStage1 v 703) 703)

/-- The check of the node `703`. -/
theorem nodeLit703_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 703)
      (fun v ↦ residualKernel.profStage1 v 703) 703 nodeLit703 = true := by
  decide +kernel

/-- The packed pairings at the node `704`. -/
def nodeLit704 : ℕ := precomputed% 26775 0xdb31f9bbe687dcd4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 704)
    (fun v ↦ residualKernel.profStage1 v 704) 704)

/-- The check of the node `704`. -/
theorem nodeLit704_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 704)
      (fun v ↦ residualKernel.profStage1 v 704) 704 nodeLit704 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
