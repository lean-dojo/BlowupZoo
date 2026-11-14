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
# The residual pairings of the lower family at the nodes 1605 to 1619

For every node `j` of this range, `nodeLit1605` to `nodeLit1619` store the packed pairings of the 25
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

/-- The packed pairings at the node `1605`. -/
def nodeLit1605 : ℕ := precomputed% 26775 0xfff7b875fea8f844
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1605)
    (fun v ↦ residualKernel.profStage1 v 1605) 1605)

/-- The check of the node `1605`. -/
theorem nodeLit1605_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1605)
      (fun v ↦ residualKernel.profStage1 v 1605) 1605 nodeLit1605 = true := by
  decide +kernel

/-- The packed pairings at the node `1606`. -/
def nodeLit1606 : ℕ := precomputed% 26775 0xa96264f717ab1b71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1606)
    (fun v ↦ residualKernel.profStage1 v 1606) 1606)

/-- The check of the node `1606`. -/
theorem nodeLit1606_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1606)
      (fun v ↦ residualKernel.profStage1 v 1606) 1606 nodeLit1606 = true := by
  decide +kernel

/-- The packed pairings at the node `1607`. -/
def nodeLit1607 : ℕ := precomputed% 26775 0xf9de5a7ce2adefbf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1607)
    (fun v ↦ residualKernel.profStage1 v 1607) 1607)

/-- The check of the node `1607`. -/
theorem nodeLit1607_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1607)
      (fun v ↦ residualKernel.profStage1 v 1607) 1607 nodeLit1607 = true := by
  decide +kernel

/-- The packed pairings at the node `1608`. -/
def nodeLit1608 : ℕ := precomputed% 26775 0xb5775aa169bd45c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1608)
    (fun v ↦ residualKernel.profStage1 v 1608) 1608)

/-- The check of the node `1608`. -/
theorem nodeLit1608_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1608)
      (fun v ↦ residualKernel.profStage1 v 1608) 1608 nodeLit1608 = true := by
  decide +kernel

/-- The packed pairings at the node `1609`. -/
def nodeLit1609 : ℕ := precomputed% 26775 0x6aea802970e2336d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1609)
    (fun v ↦ residualKernel.profStage1 v 1609) 1609)

/-- The check of the node `1609`. -/
theorem nodeLit1609_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1609)
      (fun v ↦ residualKernel.profStage1 v 1609) 1609 nodeLit1609 = true := by
  decide +kernel

/-- The packed pairings at the node `1610`. -/
def nodeLit1610 : ℕ := precomputed% 26775 0xf28d112a886fb393
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1610)
    (fun v ↦ residualKernel.profStage1 v 1610) 1610)

/-- The check of the node `1610`. -/
theorem nodeLit1610_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1610)
      (fun v ↦ residualKernel.profStage1 v 1610) 1610 nodeLit1610 = true := by
  decide +kernel

/-- The packed pairings at the node `1611`. -/
def nodeLit1611 : ℕ := precomputed% 26775 0x3fe10008da89300a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1611)
    (fun v ↦ residualKernel.profStage1 v 1611) 1611)

/-- The check of the node `1611`. -/
theorem nodeLit1611_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1611)
      (fun v ↦ residualKernel.profStage1 v 1611) 1611 nodeLit1611 = true := by
  decide +kernel

/-- The packed pairings at the node `1612`. -/
def nodeLit1612 : ℕ := precomputed% 26775 0xfce73ed5d52c8bdf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1612)
    (fun v ↦ residualKernel.profStage1 v 1612) 1612)

/-- The check of the node `1612`. -/
theorem nodeLit1612_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1612)
      (fun v ↦ residualKernel.profStage1 v 1612) 1612 nodeLit1612 = true := by
  decide +kernel

/-- The packed pairings at the node `1613`. -/
def nodeLit1613 : ℕ := precomputed% 26775 0xfa58831f9a19c46b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1613)
    (fun v ↦ residualKernel.profStage1 v 1613) 1613)

/-- The check of the node `1613`. -/
theorem nodeLit1613_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1613)
      (fun v ↦ residualKernel.profStage1 v 1613) 1613 nodeLit1613 = true := by
  decide +kernel

/-- The packed pairings at the node `1614`. -/
def nodeLit1614 : ℕ := precomputed% 26775 0xccb6faff33181d52
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1614)
    (fun v ↦ residualKernel.profStage1 v 1614) 1614)

/-- The check of the node `1614`. -/
theorem nodeLit1614_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1614)
      (fun v ↦ residualKernel.profStage1 v 1614) 1614 nodeLit1614 = true := by
  decide +kernel

/-- The packed pairings at the node `1615`. -/
def nodeLit1615 : ℕ := precomputed% 26775 0x48635de28b14e36b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1615)
    (fun v ↦ residualKernel.profStage1 v 1615) 1615)

/-- The check of the node `1615`. -/
theorem nodeLit1615_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1615)
      (fun v ↦ residualKernel.profStage1 v 1615) 1615 nodeLit1615 = true := by
  decide +kernel

/-- The packed pairings at the node `1616`. -/
def nodeLit1616 : ℕ := precomputed% 26775 0xe35a67bdd228ba33
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1616)
    (fun v ↦ residualKernel.profStage1 v 1616) 1616)

/-- The check of the node `1616`. -/
theorem nodeLit1616_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1616)
      (fun v ↦ residualKernel.profStage1 v 1616) 1616 nodeLit1616 = true := by
  decide +kernel

/-- The packed pairings at the node `1617`. -/
def nodeLit1617 : ℕ := precomputed% 26775 0xba7acc993b85270c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1617)
    (fun v ↦ residualKernel.profStage1 v 1617) 1617)

/-- The check of the node `1617`. -/
theorem nodeLit1617_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1617)
      (fun v ↦ residualKernel.profStage1 v 1617) 1617 nodeLit1617 = true := by
  decide +kernel

/-- The packed pairings at the node `1618`. -/
def nodeLit1618 : ℕ := precomputed% 26775 0x00c0327a59dc7ac0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1618)
    (fun v ↦ residualKernel.profStage1 v 1618) 1618)

/-- The check of the node `1618`. -/
theorem nodeLit1618_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1618)
      (fun v ↦ residualKernel.profStage1 v 1618) 1618 nodeLit1618 = true := by
  decide +kernel

/-- The packed pairings at the node `1619`. -/
def nodeLit1619 : ℕ := precomputed% 26775 0x061849c512400953
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1619)
    (fun v ↦ residualKernel.profStage1 v 1619) 1619)

/-- The check of the node `1619`. -/
theorem nodeLit1619_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1619)
      (fun v ↦ residualKernel.profStage1 v 1619) 1619 nodeLit1619 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
