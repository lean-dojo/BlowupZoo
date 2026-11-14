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
# The residual pairings of the lower family at the nodes 660 to 674

For every node `j` of this range, `nodeLit660` to `nodeLit674` store the packed pairings of the 25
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

end NavierStokes.Nonuniqueness.Shifted.Lower
