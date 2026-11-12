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
# The residual pairings of the lower family at the nodes 1620 to 1634

For every node `j` of this range, `nodeLit1620` to `nodeLit1634` store the packed pairings of the 25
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

/-- The packed pairings at the node `1620`. -/
def nodeLit1620 : ℕ := precomputed% 26775 0xcc8096cf134b3af5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1620)
    (fun v ↦ residualKernel.profStage1 v 1620) 1620)

/-- The check of the node `1620`. -/
theorem nodeLit1620_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1620)
      (fun v ↦ residualKernel.profStage1 v 1620) 1620 nodeLit1620 = true := by
  decide +kernel

/-- The packed pairings at the node `1621`. -/
def nodeLit1621 : ℕ := precomputed% 26775 0xe8868f527858f92f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1621)
    (fun v ↦ residualKernel.profStage1 v 1621) 1621)

/-- The check of the node `1621`. -/
theorem nodeLit1621_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1621)
      (fun v ↦ residualKernel.profStage1 v 1621) 1621 nodeLit1621 = true := by
  decide +kernel

/-- The packed pairings at the node `1622`. -/
def nodeLit1622 : ℕ := precomputed% 26775 0x7e4cd1e96cf6d0d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1622)
    (fun v ↦ residualKernel.profStage1 v 1622) 1622)

/-- The check of the node `1622`. -/
theorem nodeLit1622_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1622)
      (fun v ↦ residualKernel.profStage1 v 1622) 1622 nodeLit1622 = true := by
  decide +kernel

/-- The packed pairings at the node `1623`. -/
def nodeLit1623 : ℕ := precomputed% 26775 0x097fb7c13cc6183c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1623)
    (fun v ↦ residualKernel.profStage1 v 1623) 1623)

/-- The check of the node `1623`. -/
theorem nodeLit1623_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1623)
      (fun v ↦ residualKernel.profStage1 v 1623) 1623 nodeLit1623 = true := by
  decide +kernel

/-- The packed pairings at the node `1624`. -/
def nodeLit1624 : ℕ := precomputed% 26775 0x3bb662cfc52878e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1624)
    (fun v ↦ residualKernel.profStage1 v 1624) 1624)

/-- The check of the node `1624`. -/
theorem nodeLit1624_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1624)
      (fun v ↦ residualKernel.profStage1 v 1624) 1624 nodeLit1624 = true := by
  decide +kernel

/-- The packed pairings at the node `1625`. -/
def nodeLit1625 : ℕ := precomputed% 26775 0x316e8fa953f754eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1625)
    (fun v ↦ residualKernel.profStage1 v 1625) 1625)

/-- The check of the node `1625`. -/
theorem nodeLit1625_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1625)
      (fun v ↦ residualKernel.profStage1 v 1625) 1625 nodeLit1625 = true := by
  decide +kernel

/-- The packed pairings at the node `1626`. -/
def nodeLit1626 : ℕ := precomputed% 26775 0x652ec32badc91901
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1626)
    (fun v ↦ residualKernel.profStage1 v 1626) 1626)

/-- The check of the node `1626`. -/
theorem nodeLit1626_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1626)
      (fun v ↦ residualKernel.profStage1 v 1626) 1626 nodeLit1626 = true := by
  decide +kernel

/-- The packed pairings at the node `1627`. -/
def nodeLit1627 : ℕ := precomputed% 26775 0x5c32576ef80c9cbe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1627)
    (fun v ↦ residualKernel.profStage1 v 1627) 1627)

/-- The check of the node `1627`. -/
theorem nodeLit1627_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1627)
      (fun v ↦ residualKernel.profStage1 v 1627) 1627 nodeLit1627 = true := by
  decide +kernel

/-- The packed pairings at the node `1628`. -/
def nodeLit1628 : ℕ := precomputed% 26775 0x1682c93baf8db271
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1628)
    (fun v ↦ residualKernel.profStage1 v 1628) 1628)

/-- The check of the node `1628`. -/
theorem nodeLit1628_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1628)
      (fun v ↦ residualKernel.profStage1 v 1628) 1628 nodeLit1628 = true := by
  decide +kernel

/-- The packed pairings at the node `1629`. -/
def nodeLit1629 : ℕ := precomputed% 26775 0xa940567b48813119
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1629)
    (fun v ↦ residualKernel.profStage1 v 1629) 1629)

/-- The check of the node `1629`. -/
theorem nodeLit1629_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1629)
      (fun v ↦ residualKernel.profStage1 v 1629) 1629 nodeLit1629 = true := by
  decide +kernel

/-- The packed pairings at the node `1630`. -/
def nodeLit1630 : ℕ := precomputed% 26775 0x647533c60848a373
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1630)
    (fun v ↦ residualKernel.profStage1 v 1630) 1630)

/-- The check of the node `1630`. -/
theorem nodeLit1630_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1630)
      (fun v ↦ residualKernel.profStage1 v 1630) 1630 nodeLit1630 = true := by
  decide +kernel

/-- The packed pairings at the node `1631`. -/
def nodeLit1631 : ℕ := precomputed% 26775 0xffef05d21099d4c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1631)
    (fun v ↦ residualKernel.profStage1 v 1631) 1631)

/-- The check of the node `1631`. -/
theorem nodeLit1631_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1631)
      (fun v ↦ residualKernel.profStage1 v 1631) 1631 nodeLit1631 = true := by
  decide +kernel

/-- The packed pairings at the node `1632`. -/
def nodeLit1632 : ℕ := precomputed% 26775 0x8ddd54986a9034fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1632)
    (fun v ↦ residualKernel.profStage1 v 1632) 1632)

/-- The check of the node `1632`. -/
theorem nodeLit1632_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1632)
      (fun v ↦ residualKernel.profStage1 v 1632) 1632 nodeLit1632 = true := by
  decide +kernel

/-- The packed pairings at the node `1633`. -/
def nodeLit1633 : ℕ := precomputed% 26775 0xe649cadc86260fee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1633)
    (fun v ↦ residualKernel.profStage1 v 1633) 1633)

/-- The check of the node `1633`. -/
theorem nodeLit1633_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1633)
      (fun v ↦ residualKernel.profStage1 v 1633) 1633 nodeLit1633 = true := by
  decide +kernel

/-- The packed pairings at the node `1634`. -/
def nodeLit1634 : ℕ := precomputed% 26775 0x5ad7a9055ee2eebd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1634)
    (fun v ↦ residualKernel.profStage1 v 1634) 1634)

/-- The check of the node `1634`. -/
theorem nodeLit1634_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1634)
      (fun v ↦ residualKernel.profStage1 v 1634) 1634 nodeLit1634 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
