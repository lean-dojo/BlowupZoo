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
# The residual pairings of the lower family at the nodes 690 to 704

For every node `j` of this range, `nodeLit690` to `nodeLit704` store the packed pairings of the 25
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

/-- The packed pairings at the node `690`. -/
def nodeLit690 : ℕ := precomputed% 26775 0xe58175f1a5ecbb94
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 690)
    (fun v ↦ residualKernel.profStage1 v 690) 690)

/-- The check of the node `690`. -/
theorem nodeLit690_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 690)
      (fun v ↦ residualKernel.profStage1 v 690) 690 nodeLit690 = true := by
  decide +kernel

/-- The packed pairings at the node `691`. -/
def nodeLit691 : ℕ := precomputed% 26775 0xb734f4680cd578bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 691)
    (fun v ↦ residualKernel.profStage1 v 691) 691)

/-- The check of the node `691`. -/
theorem nodeLit691_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 691)
      (fun v ↦ residualKernel.profStage1 v 691) 691 nodeLit691 = true := by
  decide +kernel

/-- The packed pairings at the node `692`. -/
def nodeLit692 : ℕ := precomputed% 26775 0xbd937bb2a5266efb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 692)
    (fun v ↦ residualKernel.profStage1 v 692) 692)

/-- The check of the node `692`. -/
theorem nodeLit692_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 692)
      (fun v ↦ residualKernel.profStage1 v 692) 692 nodeLit692 = true := by
  decide +kernel

/-- The packed pairings at the node `693`. -/
def nodeLit693 : ℕ := precomputed% 26775 0x9d34f66bad229e13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 693)
    (fun v ↦ residualKernel.profStage1 v 693) 693)

/-- The check of the node `693`. -/
theorem nodeLit693_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 693)
      (fun v ↦ residualKernel.profStage1 v 693) 693 nodeLit693 = true := by
  decide +kernel

/-- The packed pairings at the node `694`. -/
def nodeLit694 : ℕ := precomputed% 26775 0x11a42b12916d1ede
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 694)
    (fun v ↦ residualKernel.profStage1 v 694) 694)

/-- The check of the node `694`. -/
theorem nodeLit694_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 694)
      (fun v ↦ residualKernel.profStage1 v 694) 694 nodeLit694 = true := by
  decide +kernel

/-- The packed pairings at the node `695`. -/
def nodeLit695 : ℕ := precomputed% 26775 0x0d61c4400ba7a731
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 695)
    (fun v ↦ residualKernel.profStage1 v 695) 695)

/-- The check of the node `695`. -/
theorem nodeLit695_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 695)
      (fun v ↦ residualKernel.profStage1 v 695) 695 nodeLit695 = true := by
  decide +kernel

/-- The packed pairings at the node `696`. -/
def nodeLit696 : ℕ := precomputed% 26775 0x361b9e718bebaa0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 696)
    (fun v ↦ residualKernel.profStage1 v 696) 696)

/-- The check of the node `696`. -/
theorem nodeLit696_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 696)
      (fun v ↦ residualKernel.profStage1 v 696) 696 nodeLit696 = true := by
  decide +kernel

/-- The packed pairings at the node `697`. -/
def nodeLit697 : ℕ := precomputed% 26775 0xb80fb72c74428228
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 697)
    (fun v ↦ residualKernel.profStage1 v 697) 697)

/-- The check of the node `697`. -/
theorem nodeLit697_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 697)
      (fun v ↦ residualKernel.profStage1 v 697) 697 nodeLit697 = true := by
  decide +kernel

/-- The packed pairings at the node `698`. -/
def nodeLit698 : ℕ := precomputed% 26775 0x58ebe3c6d8930242
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 698)
    (fun v ↦ residualKernel.profStage1 v 698) 698)

/-- The check of the node `698`. -/
theorem nodeLit698_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 698)
      (fun v ↦ residualKernel.profStage1 v 698) 698 nodeLit698 = true := by
  decide +kernel

/-- The packed pairings at the node `699`. -/
def nodeLit699 : ℕ := precomputed% 26775 0x6f07f2e4dbb75609
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 699)
    (fun v ↦ residualKernel.profStage1 v 699) 699)

/-- The check of the node `699`. -/
theorem nodeLit699_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 699)
      (fun v ↦ residualKernel.profStage1 v 699) 699 nodeLit699 = true := by
  decide +kernel

/-- The packed pairings at the node `700`. -/
def nodeLit700 : ℕ := precomputed% 26775 0xf95a4e24e668cb25
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 700)
    (fun v ↦ residualKernel.profStage1 v 700) 700)

/-- The check of the node `700`. -/
theorem nodeLit700_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 700)
      (fun v ↦ residualKernel.profStage1 v 700) 700 nodeLit700 = true := by
  decide +kernel

/-- The packed pairings at the node `701`. -/
def nodeLit701 : ℕ := precomputed% 26775 0xcb1befa4e79d899e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 701)
    (fun v ↦ residualKernel.profStage1 v 701) 701)

/-- The check of the node `701`. -/
theorem nodeLit701_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 701)
      (fun v ↦ residualKernel.profStage1 v 701) 701 nodeLit701 = true := by
  decide +kernel

/-- The packed pairings at the node `702`. -/
def nodeLit702 : ℕ := precomputed% 26775 0x2d8c4aadb993384e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 702)
    (fun v ↦ residualKernel.profStage1 v 702) 702)

/-- The check of the node `702`. -/
theorem nodeLit702_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 702)
      (fun v ↦ residualKernel.profStage1 v 702) 702 nodeLit702 = true := by
  decide +kernel

/-- The packed pairings at the node `703`. -/
def nodeLit703 : ℕ := precomputed% 26775 0x63bd5be766be93f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 703)
    (fun v ↦ residualKernel.profStage1 v 703) 703)

/-- The check of the node `703`. -/
theorem nodeLit703_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 703)
      (fun v ↦ residualKernel.profStage1 v 703) 703 nodeLit703 = true := by
  decide +kernel

/-- The packed pairings at the node `704`. -/
def nodeLit704 : ℕ := precomputed% 26775 0x9ff0ab91637a6015
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 704)
    (fun v ↦ residualKernel.profStage1 v 704) 704)

/-- The check of the node `704`. -/
theorem nodeLit704_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 704)
      (fun v ↦ residualKernel.profStage1 v 704) 704 nodeLit704 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
