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
# The residual pairings of the upper family at the nodes 645 to 659

For every node `j` of this range, `nodeLit645` to `nodeLit659` store the packed pairings of the 25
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

/-- The packed pairings at the node `645`. -/
def nodeLit645 : ℕ := precomputed% 26775 0x68fd642980c1df18
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 645)
    (fun v ↦ residualKernel.profStage1 v 645) 645)

/-- The check of the node `645`. -/
theorem nodeLit645_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 645)
      (fun v ↦ residualKernel.profStage1 v 645) 645 nodeLit645 = true := by
  decide +kernel

/-- The packed pairings at the node `646`. -/
def nodeLit646 : ℕ := precomputed% 26775 0xbc76220df8be3734
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 646)
    (fun v ↦ residualKernel.profStage1 v 646) 646)

/-- The check of the node `646`. -/
theorem nodeLit646_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 646)
      (fun v ↦ residualKernel.profStage1 v 646) 646 nodeLit646 = true := by
  decide +kernel

/-- The packed pairings at the node `647`. -/
def nodeLit647 : ℕ := precomputed% 26775 0x3385d6334b4abcdb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 647)
    (fun v ↦ residualKernel.profStage1 v 647) 647)

/-- The check of the node `647`. -/
theorem nodeLit647_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 647)
      (fun v ↦ residualKernel.profStage1 v 647) 647 nodeLit647 = true := by
  decide +kernel

/-- The packed pairings at the node `648`. -/
def nodeLit648 : ℕ := precomputed% 26775 0x9bbb0e6d2b2742e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 648)
    (fun v ↦ residualKernel.profStage1 v 648) 648)

/-- The check of the node `648`. -/
theorem nodeLit648_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 648)
      (fun v ↦ residualKernel.profStage1 v 648) 648 nodeLit648 = true := by
  decide +kernel

/-- The packed pairings at the node `649`. -/
def nodeLit649 : ℕ := precomputed% 26775 0xd66cb6099bbc66f4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 649)
    (fun v ↦ residualKernel.profStage1 v 649) 649)

/-- The check of the node `649`. -/
theorem nodeLit649_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 649)
      (fun v ↦ residualKernel.profStage1 v 649) 649 nodeLit649 = true := by
  decide +kernel

/-- The packed pairings at the node `650`. -/
def nodeLit650 : ℕ := precomputed% 26775 0x476bc15a16349b96
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 650)
    (fun v ↦ residualKernel.profStage1 v 650) 650)

/-- The check of the node `650`. -/
theorem nodeLit650_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 650)
      (fun v ↦ residualKernel.profStage1 v 650) 650 nodeLit650 = true := by
  decide +kernel

/-- The packed pairings at the node `651`. -/
def nodeLit651 : ℕ := precomputed% 26775 0xf42a6c6bfdd0b097
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 651)
    (fun v ↦ residualKernel.profStage1 v 651) 651)

/-- The check of the node `651`. -/
theorem nodeLit651_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 651)
      (fun v ↦ residualKernel.profStage1 v 651) 651 nodeLit651 = true := by
  decide +kernel

/-- The packed pairings at the node `652`. -/
def nodeLit652 : ℕ := precomputed% 26775 0x779463a528ec0c01
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 652)
    (fun v ↦ residualKernel.profStage1 v 652) 652)

/-- The check of the node `652`. -/
theorem nodeLit652_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 652)
      (fun v ↦ residualKernel.profStage1 v 652) 652 nodeLit652 = true := by
  decide +kernel

/-- The packed pairings at the node `653`. -/
def nodeLit653 : ℕ := precomputed% 26775 0xf9d5e2aa1d295e62
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 653)
    (fun v ↦ residualKernel.profStage1 v 653) 653)

/-- The check of the node `653`. -/
theorem nodeLit653_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 653)
      (fun v ↦ residualKernel.profStage1 v 653) 653 nodeLit653 = true := by
  decide +kernel

/-- The packed pairings at the node `654`. -/
def nodeLit654 : ℕ := precomputed% 26775 0x82923091c237ff61
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 654)
    (fun v ↦ residualKernel.profStage1 v 654) 654)

/-- The check of the node `654`. -/
theorem nodeLit654_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 654)
      (fun v ↦ residualKernel.profStage1 v 654) 654 nodeLit654 = true := by
  decide +kernel

/-- The packed pairings at the node `655`. -/
def nodeLit655 : ℕ := precomputed% 26775 0x9a3a57fe739881ba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 655)
    (fun v ↦ residualKernel.profStage1 v 655) 655)

/-- The check of the node `655`. -/
theorem nodeLit655_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 655)
      (fun v ↦ residualKernel.profStage1 v 655) 655 nodeLit655 = true := by
  decide +kernel

/-- The packed pairings at the node `656`. -/
def nodeLit656 : ℕ := precomputed% 26775 0x006c54cba9aa7e7b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 656)
    (fun v ↦ residualKernel.profStage1 v 656) 656)

/-- The check of the node `656`. -/
theorem nodeLit656_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 656)
      (fun v ↦ residualKernel.profStage1 v 656) 656 nodeLit656 = true := by
  decide +kernel

/-- The packed pairings at the node `657`. -/
def nodeLit657 : ℕ := precomputed% 26775 0xc8a6f4801fa15c3b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 657)
    (fun v ↦ residualKernel.profStage1 v 657) 657)

/-- The check of the node `657`. -/
theorem nodeLit657_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 657)
      (fun v ↦ residualKernel.profStage1 v 657) 657 nodeLit657 = true := by
  decide +kernel

/-- The packed pairings at the node `658`. -/
def nodeLit658 : ℕ := precomputed% 26775 0x2d6ee8c794e3105f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 658)
    (fun v ↦ residualKernel.profStage1 v 658) 658)

/-- The check of the node `658`. -/
theorem nodeLit658_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 658)
      (fun v ↦ residualKernel.profStage1 v 658) 658 nodeLit658 = true := by
  decide +kernel

/-- The packed pairings at the node `659`. -/
def nodeLit659 : ℕ := precomputed% 26775 0x7b252531cf8c4a64
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 659)
    (fun v ↦ residualKernel.profStage1 v 659) 659)

/-- The check of the node `659`. -/
theorem nodeLit659_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 659)
      (fun v ↦ residualKernel.profStage1 v 659) 659 nodeLit659 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
