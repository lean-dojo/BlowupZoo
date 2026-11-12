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
# The residual pairings of the upper family at the nodes 1515 to 1529

For every node `j` of this range, `nodeLit1515` to `nodeLit1529` store the packed pairings of the 25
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

/-- The packed pairings at the node `1515`. -/
def nodeLit1515 : ℕ := precomputed% 26775 0x2e63e9f22f42aa9b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1515)
    (fun v ↦ residualKernel.profStage1 v 1515) 1515)

/-- The check of the node `1515`. -/
theorem nodeLit1515_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1515)
      (fun v ↦ residualKernel.profStage1 v 1515) 1515 nodeLit1515 = true := by
  decide +kernel

/-- The packed pairings at the node `1516`. -/
def nodeLit1516 : ℕ := precomputed% 26775 0x7d192388739fa531
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1516)
    (fun v ↦ residualKernel.profStage1 v 1516) 1516)

/-- The check of the node `1516`. -/
theorem nodeLit1516_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1516)
      (fun v ↦ residualKernel.profStage1 v 1516) 1516 nodeLit1516 = true := by
  decide +kernel

/-- The packed pairings at the node `1517`. -/
def nodeLit1517 : ℕ := precomputed% 26775 0x16cb3a529fe033d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1517)
    (fun v ↦ residualKernel.profStage1 v 1517) 1517)

/-- The check of the node `1517`. -/
theorem nodeLit1517_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1517)
      (fun v ↦ residualKernel.profStage1 v 1517) 1517 nodeLit1517 = true := by
  decide +kernel

/-- The packed pairings at the node `1518`. -/
def nodeLit1518 : ℕ := precomputed% 26775 0xb95645fb5a405175
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1518)
    (fun v ↦ residualKernel.profStage1 v 1518) 1518)

/-- The check of the node `1518`. -/
theorem nodeLit1518_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1518)
      (fun v ↦ residualKernel.profStage1 v 1518) 1518 nodeLit1518 = true := by
  decide +kernel

/-- The packed pairings at the node `1519`. -/
def nodeLit1519 : ℕ := precomputed% 26775 0xd2c18ccafbf631dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1519)
    (fun v ↦ residualKernel.profStage1 v 1519) 1519)

/-- The check of the node `1519`. -/
theorem nodeLit1519_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1519)
      (fun v ↦ residualKernel.profStage1 v 1519) 1519 nodeLit1519 = true := by
  decide +kernel

/-- The packed pairings at the node `1520`. -/
def nodeLit1520 : ℕ := precomputed% 26775 0xf6e37a7726c80fd0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1520)
    (fun v ↦ residualKernel.profStage1 v 1520) 1520)

/-- The check of the node `1520`. -/
theorem nodeLit1520_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1520)
      (fun v ↦ residualKernel.profStage1 v 1520) 1520 nodeLit1520 = true := by
  decide +kernel

/-- The packed pairings at the node `1521`. -/
def nodeLit1521 : ℕ := precomputed% 26775 0xa50c5a5a3ab9ef46
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1521)
    (fun v ↦ residualKernel.profStage1 v 1521) 1521)

/-- The check of the node `1521`. -/
theorem nodeLit1521_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1521)
      (fun v ↦ residualKernel.profStage1 v 1521) 1521 nodeLit1521 = true := by
  decide +kernel

/-- The packed pairings at the node `1522`. -/
def nodeLit1522 : ℕ := precomputed% 26775 0x3b182cd16ba8c7eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1522)
    (fun v ↦ residualKernel.profStage1 v 1522) 1522)

/-- The check of the node `1522`. -/
theorem nodeLit1522_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1522)
      (fun v ↦ residualKernel.profStage1 v 1522) 1522 nodeLit1522 = true := by
  decide +kernel

/-- The packed pairings at the node `1523`. -/
def nodeLit1523 : ℕ := precomputed% 26775 0x229bcb74224ad640
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1523)
    (fun v ↦ residualKernel.profStage1 v 1523) 1523)

/-- The check of the node `1523`. -/
theorem nodeLit1523_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1523)
      (fun v ↦ residualKernel.profStage1 v 1523) 1523 nodeLit1523 = true := by
  decide +kernel

/-- The packed pairings at the node `1524`. -/
def nodeLit1524 : ℕ := precomputed% 26775 0x72b6439d58cb2e85
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1524)
    (fun v ↦ residualKernel.profStage1 v 1524) 1524)

/-- The check of the node `1524`. -/
theorem nodeLit1524_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1524)
      (fun v ↦ residualKernel.profStage1 v 1524) 1524 nodeLit1524 = true := by
  decide +kernel

/-- The packed pairings at the node `1525`. -/
def nodeLit1525 : ℕ := precomputed% 26775 0xf6966228874b4b64
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1525)
    (fun v ↦ residualKernel.profStage1 v 1525) 1525)

/-- The check of the node `1525`. -/
theorem nodeLit1525_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1525)
      (fun v ↦ residualKernel.profStage1 v 1525) 1525 nodeLit1525 = true := by
  decide +kernel

/-- The packed pairings at the node `1526`. -/
def nodeLit1526 : ℕ := precomputed% 26775 0x623bc9eb6512d00b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1526)
    (fun v ↦ residualKernel.profStage1 v 1526) 1526)

/-- The check of the node `1526`. -/
theorem nodeLit1526_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1526)
      (fun v ↦ residualKernel.profStage1 v 1526) 1526 nodeLit1526 = true := by
  decide +kernel

/-- The packed pairings at the node `1527`. -/
def nodeLit1527 : ℕ := precomputed% 26775 0xb5ecdafeff9dd621
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1527)
    (fun v ↦ residualKernel.profStage1 v 1527) 1527)

/-- The check of the node `1527`. -/
theorem nodeLit1527_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1527)
      (fun v ↦ residualKernel.profStage1 v 1527) 1527 nodeLit1527 = true := by
  decide +kernel

/-- The packed pairings at the node `1528`. -/
def nodeLit1528 : ℕ := precomputed% 26775 0x90053832be1e4063
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1528)
    (fun v ↦ residualKernel.profStage1 v 1528) 1528)

/-- The check of the node `1528`. -/
theorem nodeLit1528_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1528)
      (fun v ↦ residualKernel.profStage1 v 1528) 1528 nodeLit1528 = true := by
  decide +kernel

/-- The packed pairings at the node `1529`. -/
def nodeLit1529 : ℕ := precomputed% 26775 0xccef9d637cc63323
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1529)
    (fun v ↦ residualKernel.profStage1 v 1529) 1529)

/-- The check of the node `1529`. -/
theorem nodeLit1529_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1529)
      (fun v ↦ residualKernel.profStage1 v 1529) 1529 nodeLit1529 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
