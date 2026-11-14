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
# The residual pairings of the upper family at the nodes 660 to 674

For every node `j` of this range, `nodeLit660` to `nodeLit674` store the packed pairings of the 25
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

/-- The packed pairings at the node `660`. -/
def nodeLit660 : ℕ := precomputed% 26775 0xe15d36166e3832e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 660)
    (fun v ↦ residualKernel.profStage1 v 660) 660)

/-- The check of the node `660`. -/
theorem nodeLit660_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 660)
      (fun v ↦ residualKernel.profStage1 v 660) 660 nodeLit660 = true := by
  decide +kernel

/-- The packed pairings at the node `661`. -/
def nodeLit661 : ℕ := precomputed% 26775 0xa7c8908d5824fb5b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 661)
    (fun v ↦ residualKernel.profStage1 v 661) 661)

/-- The check of the node `661`. -/
theorem nodeLit661_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 661)
      (fun v ↦ residualKernel.profStage1 v 661) 661 nodeLit661 = true := by
  decide +kernel

/-- The packed pairings at the node `662`. -/
def nodeLit662 : ℕ := precomputed% 26775 0x20c14b72e9594b42
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 662)
    (fun v ↦ residualKernel.profStage1 v 662) 662)

/-- The check of the node `662`. -/
theorem nodeLit662_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 662)
      (fun v ↦ residualKernel.profStage1 v 662) 662 nodeLit662 = true := by
  decide +kernel

/-- The packed pairings at the node `663`. -/
def nodeLit663 : ℕ := precomputed% 26775 0xcfb754cbdee79ca1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 663)
    (fun v ↦ residualKernel.profStage1 v 663) 663)

/-- The check of the node `663`. -/
theorem nodeLit663_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 663)
      (fun v ↦ residualKernel.profStage1 v 663) 663 nodeLit663 = true := by
  decide +kernel

/-- The packed pairings at the node `664`. -/
def nodeLit664 : ℕ := precomputed% 26775 0x801577006bf3c1bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 664)
    (fun v ↦ residualKernel.profStage1 v 664) 664)

/-- The check of the node `664`. -/
theorem nodeLit664_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 664)
      (fun v ↦ residualKernel.profStage1 v 664) 664 nodeLit664 = true := by
  decide +kernel

/-- The packed pairings at the node `665`. -/
def nodeLit665 : ℕ := precomputed% 26775 0x2927c6a133b51556
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 665)
    (fun v ↦ residualKernel.profStage1 v 665) 665)

/-- The check of the node `665`. -/
theorem nodeLit665_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 665)
      (fun v ↦ residualKernel.profStage1 v 665) 665 nodeLit665 = true := by
  decide +kernel

/-- The packed pairings at the node `666`. -/
def nodeLit666 : ℕ := precomputed% 26775 0x65b4ef616677aa70
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 666)
    (fun v ↦ residualKernel.profStage1 v 666) 666)

/-- The check of the node `666`. -/
theorem nodeLit666_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 666)
      (fun v ↦ residualKernel.profStage1 v 666) 666 nodeLit666 = true := by
  decide +kernel

/-- The packed pairings at the node `667`. -/
def nodeLit667 : ℕ := precomputed% 26775 0x8fb380cf7c5aa0c8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 667)
    (fun v ↦ residualKernel.profStage1 v 667) 667)

/-- The check of the node `667`. -/
theorem nodeLit667_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 667)
      (fun v ↦ residualKernel.profStage1 v 667) 667 nodeLit667 = true := by
  decide +kernel

/-- The packed pairings at the node `668`. -/
def nodeLit668 : ℕ := precomputed% 26775 0xb8c3c7147cde1258
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 668)
    (fun v ↦ residualKernel.profStage1 v 668) 668)

/-- The check of the node `668`. -/
theorem nodeLit668_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 668)
      (fun v ↦ residualKernel.profStage1 v 668) 668 nodeLit668 = true := by
  decide +kernel

/-- The packed pairings at the node `669`. -/
def nodeLit669 : ℕ := precomputed% 26775 0x135ddf275bdfc0a8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 669)
    (fun v ↦ residualKernel.profStage1 v 669) 669)

/-- The check of the node `669`. -/
theorem nodeLit669_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 669)
      (fun v ↦ residualKernel.profStage1 v 669) 669 nodeLit669 = true := by
  decide +kernel

/-- The packed pairings at the node `670`. -/
def nodeLit670 : ℕ := precomputed% 26775 0xb367f29dcfdaac71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 670)
    (fun v ↦ residualKernel.profStage1 v 670) 670)

/-- The check of the node `670`. -/
theorem nodeLit670_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 670)
      (fun v ↦ residualKernel.profStage1 v 670) 670 nodeLit670 = true := by
  decide +kernel

/-- The packed pairings at the node `671`. -/
def nodeLit671 : ℕ := precomputed% 26775 0xc9beec58c77a6e37
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 671)
    (fun v ↦ residualKernel.profStage1 v 671) 671)

/-- The check of the node `671`. -/
theorem nodeLit671_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 671)
      (fun v ↦ residualKernel.profStage1 v 671) 671 nodeLit671 = true := by
  decide +kernel

/-- The packed pairings at the node `672`. -/
def nodeLit672 : ℕ := precomputed% 26775 0x41d42b8a26c3efe9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 672)
    (fun v ↦ residualKernel.profStage1 v 672) 672)

/-- The check of the node `672`. -/
theorem nodeLit672_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 672)
      (fun v ↦ residualKernel.profStage1 v 672) 672 nodeLit672 = true := by
  decide +kernel

/-- The packed pairings at the node `673`. -/
def nodeLit673 : ℕ := precomputed% 26775 0x3d7630235c2b0645
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 673)
    (fun v ↦ residualKernel.profStage1 v 673) 673)

/-- The check of the node `673`. -/
theorem nodeLit673_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 673)
      (fun v ↦ residualKernel.profStage1 v 673) 673 nodeLit673 = true := by
  decide +kernel

/-- The packed pairings at the node `674`. -/
def nodeLit674 : ℕ := precomputed% 26775 0x6cd4ad9ca428bcd6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 674)
    (fun v ↦ residualKernel.profStage1 v 674) 674)

/-- The check of the node `674`. -/
theorem nodeLit674_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 674)
      (fun v ↦ residualKernel.profStage1 v 674) 674 nodeLit674 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
