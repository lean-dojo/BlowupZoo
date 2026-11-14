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
# The residual pairings of the lower family at the nodes 1575 to 1589

For every node `j` of this range, `nodeLit1575` to `nodeLit1589` store the packed pairings of the 25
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

/-- The packed pairings at the node `1575`. -/
def nodeLit1575 : ℕ := precomputed% 26775 0x939d26579c0569d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1575)
    (fun v ↦ residualKernel.profStage1 v 1575) 1575)

/-- The check of the node `1575`. -/
theorem nodeLit1575_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1575)
      (fun v ↦ residualKernel.profStage1 v 1575) 1575 nodeLit1575 = true := by
  decide +kernel

/-- The packed pairings at the node `1576`. -/
def nodeLit1576 : ℕ := precomputed% 26775 0x4403172e0679b830
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1576)
    (fun v ↦ residualKernel.profStage1 v 1576) 1576)

/-- The check of the node `1576`. -/
theorem nodeLit1576_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1576)
      (fun v ↦ residualKernel.profStage1 v 1576) 1576 nodeLit1576 = true := by
  decide +kernel

/-- The packed pairings at the node `1577`. -/
def nodeLit1577 : ℕ := precomputed% 26775 0x922f150379f91fae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1577)
    (fun v ↦ residualKernel.profStage1 v 1577) 1577)

/-- The check of the node `1577`. -/
theorem nodeLit1577_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1577)
      (fun v ↦ residualKernel.profStage1 v 1577) 1577 nodeLit1577 = true := by
  decide +kernel

/-- The packed pairings at the node `1578`. -/
def nodeLit1578 : ℕ := precomputed% 26775 0x2c190f41b499e141
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1578)
    (fun v ↦ residualKernel.profStage1 v 1578) 1578)

/-- The check of the node `1578`. -/
theorem nodeLit1578_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1578)
      (fun v ↦ residualKernel.profStage1 v 1578) 1578 nodeLit1578 = true := by
  decide +kernel

/-- The packed pairings at the node `1579`. -/
def nodeLit1579 : ℕ := precomputed% 26775 0xfa475be0907c9cd5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1579)
    (fun v ↦ residualKernel.profStage1 v 1579) 1579)

/-- The check of the node `1579`. -/
theorem nodeLit1579_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1579)
      (fun v ↦ residualKernel.profStage1 v 1579) 1579 nodeLit1579 = true := by
  decide +kernel

/-- The packed pairings at the node `1580`. -/
def nodeLit1580 : ℕ := precomputed% 26775 0x2dcae2a4e1e3d5eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1580)
    (fun v ↦ residualKernel.profStage1 v 1580) 1580)

/-- The check of the node `1580`. -/
theorem nodeLit1580_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1580)
      (fun v ↦ residualKernel.profStage1 v 1580) 1580 nodeLit1580 = true := by
  decide +kernel

/-- The packed pairings at the node `1581`. -/
def nodeLit1581 : ℕ := precomputed% 26775 0x1035ba61d949937c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1581)
    (fun v ↦ residualKernel.profStage1 v 1581) 1581)

/-- The check of the node `1581`. -/
theorem nodeLit1581_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1581)
      (fun v ↦ residualKernel.profStage1 v 1581) 1581 nodeLit1581 = true := by
  decide +kernel

/-- The packed pairings at the node `1582`. -/
def nodeLit1582 : ℕ := precomputed% 26775 0xd03be40a15b3ffc0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1582)
    (fun v ↦ residualKernel.profStage1 v 1582) 1582)

/-- The check of the node `1582`. -/
theorem nodeLit1582_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1582)
      (fun v ↦ residualKernel.profStage1 v 1582) 1582 nodeLit1582 = true := by
  decide +kernel

/-- The packed pairings at the node `1583`. -/
def nodeLit1583 : ℕ := precomputed% 26775 0xcc01d52d5ace2b8c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1583)
    (fun v ↦ residualKernel.profStage1 v 1583) 1583)

/-- The check of the node `1583`. -/
theorem nodeLit1583_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1583)
      (fun v ↦ residualKernel.profStage1 v 1583) 1583 nodeLit1583 = true := by
  decide +kernel

/-- The packed pairings at the node `1584`. -/
def nodeLit1584 : ℕ := precomputed% 26775 0x96f26c88ec59d4ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1584)
    (fun v ↦ residualKernel.profStage1 v 1584) 1584)

/-- The check of the node `1584`. -/
theorem nodeLit1584_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1584)
      (fun v ↦ residualKernel.profStage1 v 1584) 1584 nodeLit1584 = true := by
  decide +kernel

/-- The packed pairings at the node `1585`. -/
def nodeLit1585 : ℕ := precomputed% 26775 0xb3a6bbcfa6289d04
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1585)
    (fun v ↦ residualKernel.profStage1 v 1585) 1585)

/-- The check of the node `1585`. -/
theorem nodeLit1585_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1585)
      (fun v ↦ residualKernel.profStage1 v 1585) 1585 nodeLit1585 = true := by
  decide +kernel

/-- The packed pairings at the node `1586`. -/
def nodeLit1586 : ℕ := precomputed% 26775 0xdc14a935785f2d6c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1586)
    (fun v ↦ residualKernel.profStage1 v 1586) 1586)

/-- The check of the node `1586`. -/
theorem nodeLit1586_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1586)
      (fun v ↦ residualKernel.profStage1 v 1586) 1586 nodeLit1586 = true := by
  decide +kernel

/-- The packed pairings at the node `1587`. -/
def nodeLit1587 : ℕ := precomputed% 26775 0x48f9dcba46b3c1c2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1587)
    (fun v ↦ residualKernel.profStage1 v 1587) 1587)

/-- The check of the node `1587`. -/
theorem nodeLit1587_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1587)
      (fun v ↦ residualKernel.profStage1 v 1587) 1587 nodeLit1587 = true := by
  decide +kernel

/-- The packed pairings at the node `1588`. -/
def nodeLit1588 : ℕ := precomputed% 26775 0xdae5df648e504559
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1588)
    (fun v ↦ residualKernel.profStage1 v 1588) 1588)

/-- The check of the node `1588`. -/
theorem nodeLit1588_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1588)
      (fun v ↦ residualKernel.profStage1 v 1588) 1588 nodeLit1588 = true := by
  decide +kernel

/-- The packed pairings at the node `1589`. -/
def nodeLit1589 : ℕ := precomputed% 26775 0xeff68a1c2bb67f13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1589)
    (fun v ↦ residualKernel.profStage1 v 1589) 1589)

/-- The check of the node `1589`. -/
theorem nodeLit1589_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1589)
      (fun v ↦ residualKernel.profStage1 v 1589) 1589 nodeLit1589 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
