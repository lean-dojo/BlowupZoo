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
# The residual pairings of the lower family at the nodes 1470 to 1499

For every node `j` of this range, `nodeLit1470` to `nodeLit1499` store the packed pairings of the 25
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

/-- The packed pairings at the node `1470`. -/
def nodeLit1470 : ℕ := precomputed% 26775 0x78c218cb149ccb2e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1470)
    (fun v ↦ residualKernel.profStage1 v 1470) 1470)

/-- The check of the node `1470`. -/
theorem nodeLit1470_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1470)
      (fun v ↦ residualKernel.profStage1 v 1470) 1470 nodeLit1470 = true := by
  decide +kernel

/-- The packed pairings at the node `1471`. -/
def nodeLit1471 : ℕ := precomputed% 26775 0x4e617d1bda195773
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1471)
    (fun v ↦ residualKernel.profStage1 v 1471) 1471)

/-- The check of the node `1471`. -/
theorem nodeLit1471_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1471)
      (fun v ↦ residualKernel.profStage1 v 1471) 1471 nodeLit1471 = true := by
  decide +kernel

/-- The packed pairings at the node `1472`. -/
def nodeLit1472 : ℕ := precomputed% 26775 0xfa5615ecd679fa8c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1472)
    (fun v ↦ residualKernel.profStage1 v 1472) 1472)

/-- The check of the node `1472`. -/
theorem nodeLit1472_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1472)
      (fun v ↦ residualKernel.profStage1 v 1472) 1472 nodeLit1472 = true := by
  decide +kernel

/-- The packed pairings at the node `1473`. -/
def nodeLit1473 : ℕ := precomputed% 26775 0x1a299a29e6914111
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1473)
    (fun v ↦ residualKernel.profStage1 v 1473) 1473)

/-- The check of the node `1473`. -/
theorem nodeLit1473_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1473)
      (fun v ↦ residualKernel.profStage1 v 1473) 1473 nodeLit1473 = true := by
  decide +kernel

/-- The packed pairings at the node `1474`. -/
def nodeLit1474 : ℕ := precomputed% 26775 0x2a26a65c419d338f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1474)
    (fun v ↦ residualKernel.profStage1 v 1474) 1474)

/-- The check of the node `1474`. -/
theorem nodeLit1474_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1474)
      (fun v ↦ residualKernel.profStage1 v 1474) 1474 nodeLit1474 = true := by
  decide +kernel

/-- The packed pairings at the node `1475`. -/
def nodeLit1475 : ℕ := precomputed% 26775 0x2790b1a3850e41af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1475)
    (fun v ↦ residualKernel.profStage1 v 1475) 1475)

/-- The check of the node `1475`. -/
theorem nodeLit1475_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1475)
      (fun v ↦ residualKernel.profStage1 v 1475) 1475 nodeLit1475 = true := by
  decide +kernel

/-- The packed pairings at the node `1476`. -/
def nodeLit1476 : ℕ := precomputed% 26775 0x841ac7138f086d19
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1476)
    (fun v ↦ residualKernel.profStage1 v 1476) 1476)

/-- The check of the node `1476`. -/
theorem nodeLit1476_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1476)
      (fun v ↦ residualKernel.profStage1 v 1476) 1476 nodeLit1476 = true := by
  decide +kernel

/-- The packed pairings at the node `1477`. -/
def nodeLit1477 : ℕ := precomputed% 26775 0x653be30db0414b4d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1477)
    (fun v ↦ residualKernel.profStage1 v 1477) 1477)

/-- The check of the node `1477`. -/
theorem nodeLit1477_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1477)
      (fun v ↦ residualKernel.profStage1 v 1477) 1477 nodeLit1477 = true := by
  decide +kernel

/-- The packed pairings at the node `1478`. -/
def nodeLit1478 : ℕ := precomputed% 26775 0x79bece5c9bb54dcf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1478)
    (fun v ↦ residualKernel.profStage1 v 1478) 1478)

/-- The check of the node `1478`. -/
theorem nodeLit1478_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1478)
      (fun v ↦ residualKernel.profStage1 v 1478) 1478 nodeLit1478 = true := by
  decide +kernel

/-- The packed pairings at the node `1479`. -/
def nodeLit1479 : ℕ := precomputed% 26775 0xcbfe056aa359970a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1479)
    (fun v ↦ residualKernel.profStage1 v 1479) 1479)

/-- The check of the node `1479`. -/
theorem nodeLit1479_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1479)
      (fun v ↦ residualKernel.profStage1 v 1479) 1479 nodeLit1479 = true := by
  decide +kernel

/-- The packed pairings at the node `1480`. -/
def nodeLit1480 : ℕ := precomputed% 26775 0x1450eb8261207b2a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1480)
    (fun v ↦ residualKernel.profStage1 v 1480) 1480)

/-- The check of the node `1480`. -/
theorem nodeLit1480_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1480)
      (fun v ↦ residualKernel.profStage1 v 1480) 1480 nodeLit1480 = true := by
  decide +kernel

/-- The packed pairings at the node `1481`. -/
def nodeLit1481 : ℕ := precomputed% 26775 0xc90ef1f1f42e5914
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1481)
    (fun v ↦ residualKernel.profStage1 v 1481) 1481)

/-- The check of the node `1481`. -/
theorem nodeLit1481_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1481)
      (fun v ↦ residualKernel.profStage1 v 1481) 1481 nodeLit1481 = true := by
  decide +kernel

/-- The packed pairings at the node `1482`. -/
def nodeLit1482 : ℕ := precomputed% 26775 0xda818bc592a7c5d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1482)
    (fun v ↦ residualKernel.profStage1 v 1482) 1482)

/-- The check of the node `1482`. -/
theorem nodeLit1482_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1482)
      (fun v ↦ residualKernel.profStage1 v 1482) 1482 nodeLit1482 = true := by
  decide +kernel

/-- The packed pairings at the node `1483`. -/
def nodeLit1483 : ℕ := precomputed% 26775 0xaf0b89e5c4a63c9f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1483)
    (fun v ↦ residualKernel.profStage1 v 1483) 1483)

/-- The check of the node `1483`. -/
theorem nodeLit1483_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1483)
      (fun v ↦ residualKernel.profStage1 v 1483) 1483 nodeLit1483 = true := by
  decide +kernel

/-- The packed pairings at the node `1484`. -/
def nodeLit1484 : ℕ := precomputed% 26775 0x408b1306a2d43fde
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1484)
    (fun v ↦ residualKernel.profStage1 v 1484) 1484)

/-- The check of the node `1484`. -/
theorem nodeLit1484_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1484)
      (fun v ↦ residualKernel.profStage1 v 1484) 1484 nodeLit1484 = true := by
  decide +kernel

/-- The packed pairings at the node `1485`. -/
def nodeLit1485 : ℕ := precomputed% 26775 0x7d39e686702ca42b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1485)
    (fun v ↦ residualKernel.profStage1 v 1485) 1485)

/-- The check of the node `1485`. -/
theorem nodeLit1485_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1485)
      (fun v ↦ residualKernel.profStage1 v 1485) 1485 nodeLit1485 = true := by
  decide +kernel

/-- The packed pairings at the node `1486`. -/
def nodeLit1486 : ℕ := precomputed% 26775 0x5fdd703cbb9296cb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1486)
    (fun v ↦ residualKernel.profStage1 v 1486) 1486)

/-- The check of the node `1486`. -/
theorem nodeLit1486_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1486)
      (fun v ↦ residualKernel.profStage1 v 1486) 1486 nodeLit1486 = true := by
  decide +kernel

/-- The packed pairings at the node `1487`. -/
def nodeLit1487 : ℕ := precomputed% 26775 0xdb86f0afeb4c61ce
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1487)
    (fun v ↦ residualKernel.profStage1 v 1487) 1487)

/-- The check of the node `1487`. -/
theorem nodeLit1487_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1487)
      (fun v ↦ residualKernel.profStage1 v 1487) 1487 nodeLit1487 = true := by
  decide +kernel

/-- The packed pairings at the node `1488`. -/
def nodeLit1488 : ℕ := precomputed% 26775 0x500ca2aea20b8f60
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1488)
    (fun v ↦ residualKernel.profStage1 v 1488) 1488)

/-- The check of the node `1488`. -/
theorem nodeLit1488_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1488)
      (fun v ↦ residualKernel.profStage1 v 1488) 1488 nodeLit1488 = true := by
  decide +kernel

/-- The packed pairings at the node `1489`. -/
def nodeLit1489 : ℕ := precomputed% 26775 0xdc1da263b61862cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1489)
    (fun v ↦ residualKernel.profStage1 v 1489) 1489)

/-- The check of the node `1489`. -/
theorem nodeLit1489_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1489)
      (fun v ↦ residualKernel.profStage1 v 1489) 1489 nodeLit1489 = true := by
  decide +kernel

/-- The packed pairings at the node `1490`. -/
def nodeLit1490 : ℕ := precomputed% 26775 0xb1546b1b9173e81e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1490)
    (fun v ↦ residualKernel.profStage1 v 1490) 1490)

/-- The check of the node `1490`. -/
theorem nodeLit1490_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1490)
      (fun v ↦ residualKernel.profStage1 v 1490) 1490 nodeLit1490 = true := by
  decide +kernel

/-- The packed pairings at the node `1491`. -/
def nodeLit1491 : ℕ := precomputed% 26775 0x85a40ee9f2b218fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1491)
    (fun v ↦ residualKernel.profStage1 v 1491) 1491)

/-- The check of the node `1491`. -/
theorem nodeLit1491_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1491)
      (fun v ↦ residualKernel.profStage1 v 1491) 1491 nodeLit1491 = true := by
  decide +kernel

/-- The packed pairings at the node `1492`. -/
def nodeLit1492 : ℕ := precomputed% 26775 0x9bf0582ffd1de6ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1492)
    (fun v ↦ residualKernel.profStage1 v 1492) 1492)

/-- The check of the node `1492`. -/
theorem nodeLit1492_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1492)
      (fun v ↦ residualKernel.profStage1 v 1492) 1492 nodeLit1492 = true := by
  decide +kernel

/-- The packed pairings at the node `1493`. -/
def nodeLit1493 : ℕ := precomputed% 26775 0x0eb2d5a53ef78b12
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1493)
    (fun v ↦ residualKernel.profStage1 v 1493) 1493)

/-- The check of the node `1493`. -/
theorem nodeLit1493_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1493)
      (fun v ↦ residualKernel.profStage1 v 1493) 1493 nodeLit1493 = true := by
  decide +kernel

/-- The packed pairings at the node `1494`. -/
def nodeLit1494 : ℕ := precomputed% 26775 0x44828801e7d1f94c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1494)
    (fun v ↦ residualKernel.profStage1 v 1494) 1494)

/-- The check of the node `1494`. -/
theorem nodeLit1494_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1494)
      (fun v ↦ residualKernel.profStage1 v 1494) 1494 nodeLit1494 = true := by
  decide +kernel

/-- The packed pairings at the node `1495`. -/
def nodeLit1495 : ℕ := precomputed% 26775 0xd5c3712970b4c61a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1495)
    (fun v ↦ residualKernel.profStage1 v 1495) 1495)

/-- The check of the node `1495`. -/
theorem nodeLit1495_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1495)
      (fun v ↦ residualKernel.profStage1 v 1495) 1495 nodeLit1495 = true := by
  decide +kernel

/-- The packed pairings at the node `1496`. -/
def nodeLit1496 : ℕ := precomputed% 26775 0x55f454cc84df2ecf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1496)
    (fun v ↦ residualKernel.profStage1 v 1496) 1496)

/-- The check of the node `1496`. -/
theorem nodeLit1496_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1496)
      (fun v ↦ residualKernel.profStage1 v 1496) 1496 nodeLit1496 = true := by
  decide +kernel

/-- The packed pairings at the node `1497`. -/
def nodeLit1497 : ℕ := precomputed% 26775 0xf07c7b1cdb4398fd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1497)
    (fun v ↦ residualKernel.profStage1 v 1497) 1497)

/-- The check of the node `1497`. -/
theorem nodeLit1497_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1497)
      (fun v ↦ residualKernel.profStage1 v 1497) 1497 nodeLit1497 = true := by
  decide +kernel

/-- The packed pairings at the node `1498`. -/
def nodeLit1498 : ℕ := precomputed% 26775 0xfbf47a10e6229bde
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1498)
    (fun v ↦ residualKernel.profStage1 v 1498) 1498)

/-- The check of the node `1498`. -/
theorem nodeLit1498_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1498)
      (fun v ↦ residualKernel.profStage1 v 1498) 1498 nodeLit1498 = true := by
  decide +kernel

/-- The packed pairings at the node `1499`. -/
def nodeLit1499 : ℕ := precomputed% 26775 0x145c721d11777d5d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1499)
    (fun v ↦ residualKernel.profStage1 v 1499) 1499)

/-- The check of the node `1499`. -/
theorem nodeLit1499_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1499)
      (fun v ↦ residualKernel.profStage1 v 1499) 1499 nodeLit1499 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
