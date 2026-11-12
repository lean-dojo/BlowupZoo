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
# The residual pairings of the lower family at the nodes 1635 to 1649

For every node `j` of this range, `nodeLit1635` to `nodeLit1649` store the packed pairings of the 25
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

/-- The packed pairings at the node `1635`. -/
def nodeLit1635 : ℕ := precomputed% 26775 0x89278cf29ff7923e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1635)
    (fun v ↦ residualKernel.profStage1 v 1635) 1635)

/-- The check of the node `1635`. -/
theorem nodeLit1635_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1635)
      (fun v ↦ residualKernel.profStage1 v 1635) 1635 nodeLit1635 = true := by
  decide +kernel

/-- The packed pairings at the node `1636`. -/
def nodeLit1636 : ℕ := precomputed% 26775 0xa763b09af9ca664d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1636)
    (fun v ↦ residualKernel.profStage1 v 1636) 1636)

/-- The check of the node `1636`. -/
theorem nodeLit1636_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1636)
      (fun v ↦ residualKernel.profStage1 v 1636) 1636 nodeLit1636 = true := by
  decide +kernel

/-- The packed pairings at the node `1637`. -/
def nodeLit1637 : ℕ := precomputed% 26775 0x85dfea1048ea0457
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1637)
    (fun v ↦ residualKernel.profStage1 v 1637) 1637)

/-- The check of the node `1637`. -/
theorem nodeLit1637_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1637)
      (fun v ↦ residualKernel.profStage1 v 1637) 1637 nodeLit1637 = true := by
  decide +kernel

/-- The packed pairings at the node `1638`. -/
def nodeLit1638 : ℕ := precomputed% 26775 0x035d1530091ed668
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1638)
    (fun v ↦ residualKernel.profStage1 v 1638) 1638)

/-- The check of the node `1638`. -/
theorem nodeLit1638_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1638)
      (fun v ↦ residualKernel.profStage1 v 1638) 1638 nodeLit1638 = true := by
  decide +kernel

/-- The packed pairings at the node `1639`. -/
def nodeLit1639 : ℕ := precomputed% 26775 0xbe0b1e11a291dab2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1639)
    (fun v ↦ residualKernel.profStage1 v 1639) 1639)

/-- The check of the node `1639`. -/
theorem nodeLit1639_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1639)
      (fun v ↦ residualKernel.profStage1 v 1639) 1639 nodeLit1639 = true := by
  decide +kernel

/-- The packed pairings at the node `1640`. -/
def nodeLit1640 : ℕ := precomputed% 26775 0x56e8bc93710dd8c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1640)
    (fun v ↦ residualKernel.profStage1 v 1640) 1640)

/-- The check of the node `1640`. -/
theorem nodeLit1640_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1640)
      (fun v ↦ residualKernel.profStage1 v 1640) 1640 nodeLit1640 = true := by
  decide +kernel

/-- The packed pairings at the node `1641`. -/
def nodeLit1641 : ℕ := precomputed% 26775 0x56c5f0b22fb51fea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1641)
    (fun v ↦ residualKernel.profStage1 v 1641) 1641)

/-- The check of the node `1641`. -/
theorem nodeLit1641_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1641)
      (fun v ↦ residualKernel.profStage1 v 1641) 1641 nodeLit1641 = true := by
  decide +kernel

/-- The packed pairings at the node `1642`. -/
def nodeLit1642 : ℕ := precomputed% 26775 0x22c2faa38d9e9a35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1642)
    (fun v ↦ residualKernel.profStage1 v 1642) 1642)

/-- The check of the node `1642`. -/
theorem nodeLit1642_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1642)
      (fun v ↦ residualKernel.profStage1 v 1642) 1642 nodeLit1642 = true := by
  decide +kernel

/-- The packed pairings at the node `1643`. -/
def nodeLit1643 : ℕ := precomputed% 26775 0x0a082db941dd50c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1643)
    (fun v ↦ residualKernel.profStage1 v 1643) 1643)

/-- The check of the node `1643`. -/
theorem nodeLit1643_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1643)
      (fun v ↦ residualKernel.profStage1 v 1643) 1643 nodeLit1643 = true := by
  decide +kernel

/-- The packed pairings at the node `1644`. -/
def nodeLit1644 : ℕ := precomputed% 26775 0x89b8d222cc82dd0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1644)
    (fun v ↦ residualKernel.profStage1 v 1644) 1644)

/-- The check of the node `1644`. -/
theorem nodeLit1644_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1644)
      (fun v ↦ residualKernel.profStage1 v 1644) 1644 nodeLit1644 = true := by
  decide +kernel

/-- The packed pairings at the node `1645`. -/
def nodeLit1645 : ℕ := precomputed% 26775 0x677ce952c387b550
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1645)
    (fun v ↦ residualKernel.profStage1 v 1645) 1645)

/-- The check of the node `1645`. -/
theorem nodeLit1645_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1645)
      (fun v ↦ residualKernel.profStage1 v 1645) 1645 nodeLit1645 = true := by
  decide +kernel

/-- The packed pairings at the node `1646`. -/
def nodeLit1646 : ℕ := precomputed% 26775 0x6b1662255c9f75dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1646)
    (fun v ↦ residualKernel.profStage1 v 1646) 1646)

/-- The check of the node `1646`. -/
theorem nodeLit1646_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1646)
      (fun v ↦ residualKernel.profStage1 v 1646) 1646 nodeLit1646 = true := by
  decide +kernel

/-- The packed pairings at the node `1647`. -/
def nodeLit1647 : ℕ := precomputed% 26775 0x2f93775b6df74e7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1647)
    (fun v ↦ residualKernel.profStage1 v 1647) 1647)

/-- The check of the node `1647`. -/
theorem nodeLit1647_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1647)
      (fun v ↦ residualKernel.profStage1 v 1647) 1647 nodeLit1647 = true := by
  decide +kernel

/-- The packed pairings at the node `1648`. -/
def nodeLit1648 : ℕ := precomputed% 26775 0x19c30aec8f93ac3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1648)
    (fun v ↦ residualKernel.profStage1 v 1648) 1648)

/-- The check of the node `1648`. -/
theorem nodeLit1648_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1648)
      (fun v ↦ residualKernel.profStage1 v 1648) 1648 nodeLit1648 = true := by
  decide +kernel

/-- The packed pairings at the node `1649`. -/
def nodeLit1649 : ℕ := precomputed% 26775 0x7421c131b95d1fa7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1649)
    (fun v ↦ residualKernel.profStage1 v 1649) 1649)

/-- The check of the node `1649`. -/
theorem nodeLit1649_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1649)
      (fun v ↦ residualKernel.profStage1 v 1649) 1649 nodeLit1649 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
