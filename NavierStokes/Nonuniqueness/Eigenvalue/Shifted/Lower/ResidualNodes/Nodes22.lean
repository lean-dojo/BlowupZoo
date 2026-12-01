/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the lower family at the nodes 660 to 689

For every node `j` of this range, `nodeLit660` to `nodeLit689` store the packed pairings of the 25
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

/-- The packed pairings at the node `660`. -/
def nodeLit660 : ℕ := precomputed% 26775 0x6a74be28deff052c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 660)
    (fun v ↦ residualKernel.profStage1 v 660) 660)

/-- The check of the node `660`. -/
theorem nodeLit660_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 660)
      (fun v ↦ residualKernel.profStage1 v 660) 660 nodeLit660 = true := by
  decide +kernel

/-- The packed pairings at the node `661`. -/
def nodeLit661 : ℕ := precomputed% 26775 0x564c79d403d0c1d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 661)
    (fun v ↦ residualKernel.profStage1 v 661) 661)

/-- The check of the node `661`. -/
theorem nodeLit661_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 661)
      (fun v ↦ residualKernel.profStage1 v 661) 661 nodeLit661 = true := by
  decide +kernel

/-- The packed pairings at the node `662`. -/
def nodeLit662 : ℕ := precomputed% 26775 0x745e0015a4a8c5ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 662)
    (fun v ↦ residualKernel.profStage1 v 662) 662)

/-- The check of the node `662`. -/
theorem nodeLit662_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 662)
      (fun v ↦ residualKernel.profStage1 v 662) 662 nodeLit662 = true := by
  decide +kernel

/-- The packed pairings at the node `663`. -/
def nodeLit663 : ℕ := precomputed% 26775 0x2b02f50e3a1ec97e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 663)
    (fun v ↦ residualKernel.profStage1 v 663) 663)

/-- The check of the node `663`. -/
theorem nodeLit663_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 663)
      (fun v ↦ residualKernel.profStage1 v 663) 663 nodeLit663 = true := by
  decide +kernel

/-- The packed pairings at the node `664`. -/
def nodeLit664 : ℕ := precomputed% 26775 0x70ab4fefc928955f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 664)
    (fun v ↦ residualKernel.profStage1 v 664) 664)

/-- The check of the node `664`. -/
theorem nodeLit664_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 664)
      (fun v ↦ residualKernel.profStage1 v 664) 664 nodeLit664 = true := by
  decide +kernel

/-- The packed pairings at the node `665`. -/
def nodeLit665 : ℕ := precomputed% 26775 0xecb081cf34c7ab29
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 665)
    (fun v ↦ residualKernel.profStage1 v 665) 665)

/-- The check of the node `665`. -/
theorem nodeLit665_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 665)
      (fun v ↦ residualKernel.profStage1 v 665) 665 nodeLit665 = true := by
  decide +kernel

/-- The packed pairings at the node `666`. -/
def nodeLit666 : ℕ := precomputed% 26775 0xf7b1fe84aecd4440
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 666)
    (fun v ↦ residualKernel.profStage1 v 666) 666)

/-- The check of the node `666`. -/
theorem nodeLit666_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 666)
      (fun v ↦ residualKernel.profStage1 v 666) 666 nodeLit666 = true := by
  decide +kernel

/-- The packed pairings at the node `667`. -/
def nodeLit667 : ℕ := precomputed% 26775 0xacbc186ea083f85d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 667)
    (fun v ↦ residualKernel.profStage1 v 667) 667)

/-- The check of the node `667`. -/
theorem nodeLit667_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 667)
      (fun v ↦ residualKernel.profStage1 v 667) 667 nodeLit667 = true := by
  decide +kernel

/-- The packed pairings at the node `668`. -/
def nodeLit668 : ℕ := precomputed% 26775 0x7b57cea8a62d2235
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 668)
    (fun v ↦ residualKernel.profStage1 v 668) 668)

/-- The check of the node `668`. -/
theorem nodeLit668_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 668)
      (fun v ↦ residualKernel.profStage1 v 668) 668 nodeLit668 = true := by
  decide +kernel

/-- The packed pairings at the node `669`. -/
def nodeLit669 : ℕ := precomputed% 26775 0xb4b04e97bec89553
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 669)
    (fun v ↦ residualKernel.profStage1 v 669) 669)

/-- The check of the node `669`. -/
theorem nodeLit669_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 669)
      (fun v ↦ residualKernel.profStage1 v 669) 669 nodeLit669 = true := by
  decide +kernel

/-- The packed pairings at the node `670`. -/
def nodeLit670 : ℕ := precomputed% 26775 0xbaaa59dd174a3b9b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 670)
    (fun v ↦ residualKernel.profStage1 v 670) 670)

/-- The check of the node `670`. -/
theorem nodeLit670_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 670)
      (fun v ↦ residualKernel.profStage1 v 670) 670 nodeLit670 = true := by
  decide +kernel

/-- The packed pairings at the node `671`. -/
def nodeLit671 : ℕ := precomputed% 26775 0x76fad5779642bb2d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 671)
    (fun v ↦ residualKernel.profStage1 v 671) 671)

/-- The check of the node `671`. -/
theorem nodeLit671_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 671)
      (fun v ↦ residualKernel.profStage1 v 671) 671 nodeLit671 = true := by
  decide +kernel

/-- The packed pairings at the node `672`. -/
def nodeLit672 : ℕ := precomputed% 26775 0x268115faeb772e96
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 672)
    (fun v ↦ residualKernel.profStage1 v 672) 672)

/-- The check of the node `672`. -/
theorem nodeLit672_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 672)
      (fun v ↦ residualKernel.profStage1 v 672) 672 nodeLit672 = true := by
  decide +kernel

/-- The packed pairings at the node `673`. -/
def nodeLit673 : ℕ := precomputed% 26775 0x56c065c9fa28e409
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 673)
    (fun v ↦ residualKernel.profStage1 v 673) 673)

/-- The check of the node `673`. -/
theorem nodeLit673_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 673)
      (fun v ↦ residualKernel.profStage1 v 673) 673 nodeLit673 = true := by
  decide +kernel

/-- The packed pairings at the node `674`. -/
def nodeLit674 : ℕ := precomputed% 26775 0x237af4a96c6ef0fb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 674)
    (fun v ↦ residualKernel.profStage1 v 674) 674)

/-- The check of the node `674`. -/
theorem nodeLit674_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 674)
      (fun v ↦ residualKernel.profStage1 v 674) 674 nodeLit674 = true := by
  decide +kernel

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
