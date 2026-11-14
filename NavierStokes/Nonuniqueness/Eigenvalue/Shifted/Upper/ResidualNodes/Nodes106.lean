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
# The residual pairings of the upper family at the nodes 1590 to 1604

For every node `j` of this range, `nodeLit1590` to `nodeLit1604` store the packed pairings of the 25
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

/-- The packed pairings at the node `1590`. -/
def nodeLit1590 : ℕ := precomputed% 26775 0xdd028aa09f21647c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1590)
    (fun v ↦ residualKernel.profStage1 v 1590) 1590)

/-- The check of the node `1590`. -/
theorem nodeLit1590_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1590)
      (fun v ↦ residualKernel.profStage1 v 1590) 1590 nodeLit1590 = true := by
  decide +kernel

/-- The packed pairings at the node `1591`. -/
def nodeLit1591 : ℕ := precomputed% 26775 0xebeabcde9de0e286
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1591)
    (fun v ↦ residualKernel.profStage1 v 1591) 1591)

/-- The check of the node `1591`. -/
theorem nodeLit1591_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1591)
      (fun v ↦ residualKernel.profStage1 v 1591) 1591 nodeLit1591 = true := by
  decide +kernel

/-- The packed pairings at the node `1592`. -/
def nodeLit1592 : ℕ := precomputed% 26775 0xb2e5e25e2542b4bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1592)
    (fun v ↦ residualKernel.profStage1 v 1592) 1592)

/-- The check of the node `1592`. -/
theorem nodeLit1592_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1592)
      (fun v ↦ residualKernel.profStage1 v 1592) 1592 nodeLit1592 = true := by
  decide +kernel

/-- The packed pairings at the node `1593`. -/
def nodeLit1593 : ℕ := precomputed% 26775 0xaaa9d08f40de80f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1593)
    (fun v ↦ residualKernel.profStage1 v 1593) 1593)

/-- The check of the node `1593`. -/
theorem nodeLit1593_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1593)
      (fun v ↦ residualKernel.profStage1 v 1593) 1593 nodeLit1593 = true := by
  decide +kernel

/-- The packed pairings at the node `1594`. -/
def nodeLit1594 : ℕ := precomputed% 26775 0x9b11e08168eee084
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1594)
    (fun v ↦ residualKernel.profStage1 v 1594) 1594)

/-- The check of the node `1594`. -/
theorem nodeLit1594_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1594)
      (fun v ↦ residualKernel.profStage1 v 1594) 1594 nodeLit1594 = true := by
  decide +kernel

/-- The packed pairings at the node `1595`. -/
def nodeLit1595 : ℕ := precomputed% 26775 0xd5c159f36947535c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1595)
    (fun v ↦ residualKernel.profStage1 v 1595) 1595)

/-- The check of the node `1595`. -/
theorem nodeLit1595_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1595)
      (fun v ↦ residualKernel.profStage1 v 1595) 1595 nodeLit1595 = true := by
  decide +kernel

/-- The packed pairings at the node `1596`. -/
def nodeLit1596 : ℕ := precomputed% 26775 0x3b73eae145e46711
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1596)
    (fun v ↦ residualKernel.profStage1 v 1596) 1596)

/-- The check of the node `1596`. -/
theorem nodeLit1596_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1596)
      (fun v ↦ residualKernel.profStage1 v 1596) 1596 nodeLit1596 = true := by
  decide +kernel

/-- The packed pairings at the node `1597`. -/
def nodeLit1597 : ℕ := precomputed% 26775 0xa2ba8d208ea043f2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1597)
    (fun v ↦ residualKernel.profStage1 v 1597) 1597)

/-- The check of the node `1597`. -/
theorem nodeLit1597_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1597)
      (fun v ↦ residualKernel.profStage1 v 1597) 1597 nodeLit1597 = true := by
  decide +kernel

/-- The packed pairings at the node `1598`. -/
def nodeLit1598 : ℕ := precomputed% 26775 0xe75c2164a7edfe44
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1598)
    (fun v ↦ residualKernel.profStage1 v 1598) 1598)

/-- The check of the node `1598`. -/
theorem nodeLit1598_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1598)
      (fun v ↦ residualKernel.profStage1 v 1598) 1598 nodeLit1598 = true := by
  decide +kernel

/-- The packed pairings at the node `1599`. -/
def nodeLit1599 : ℕ := precomputed% 26775 0x3ba9971ac9a7097f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1599)
    (fun v ↦ residualKernel.profStage1 v 1599) 1599)

/-- The check of the node `1599`. -/
theorem nodeLit1599_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1599)
      (fun v ↦ residualKernel.profStage1 v 1599) 1599 nodeLit1599 = true := by
  decide +kernel

/-- The packed pairings at the node `1600`. -/
def nodeLit1600 : ℕ := precomputed% 26775 0x5f3001219e0964c1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1600)
    (fun v ↦ residualKernel.profStage1 v 1600) 1600)

/-- The check of the node `1600`. -/
theorem nodeLit1600_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1600)
      (fun v ↦ residualKernel.profStage1 v 1600) 1600 nodeLit1600 = true := by
  decide +kernel

/-- The packed pairings at the node `1601`. -/
def nodeLit1601 : ℕ := precomputed% 26775 0x59d9a9afa46665f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1601)
    (fun v ↦ residualKernel.profStage1 v 1601) 1601)

/-- The check of the node `1601`. -/
theorem nodeLit1601_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1601)
      (fun v ↦ residualKernel.profStage1 v 1601) 1601 nodeLit1601 = true := by
  decide +kernel

/-- The packed pairings at the node `1602`. -/
def nodeLit1602 : ℕ := precomputed% 26775 0x78a031eef5fdca6b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1602)
    (fun v ↦ residualKernel.profStage1 v 1602) 1602)

/-- The check of the node `1602`. -/
theorem nodeLit1602_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1602)
      (fun v ↦ residualKernel.profStage1 v 1602) 1602 nodeLit1602 = true := by
  decide +kernel

/-- The packed pairings at the node `1603`. -/
def nodeLit1603 : ℕ := precomputed% 26775 0x968baed7a83e343c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1603)
    (fun v ↦ residualKernel.profStage1 v 1603) 1603)

/-- The check of the node `1603`. -/
theorem nodeLit1603_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1603)
      (fun v ↦ residualKernel.profStage1 v 1603) 1603 nodeLit1603 = true := by
  decide +kernel

/-- The packed pairings at the node `1604`. -/
def nodeLit1604 : ℕ := precomputed% 26775 0xebda9842b7d3c856
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1604)
    (fun v ↦ residualKernel.profStage1 v 1604) 1604)

/-- The check of the node `1604`. -/
theorem nodeLit1604_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1604)
      (fun v ↦ residualKernel.profStage1 v 1604) 1604 nodeLit1604 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
