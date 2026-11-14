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
# The residual pairings of the lower family at the nodes 1455 to 1469

For every node `j` of this range, `nodeLit1455` to `nodeLit1469` store the packed pairings of the 25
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

/-- The packed pairings at the node `1455`. -/
def nodeLit1455 : ℕ := precomputed% 26775 0x4590fa3b8b7b9d1f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1455)
    (fun v ↦ residualKernel.profStage1 v 1455) 1455)

/-- The check of the node `1455`. -/
theorem nodeLit1455_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1455)
      (fun v ↦ residualKernel.profStage1 v 1455) 1455 nodeLit1455 = true := by
  decide +kernel

/-- The packed pairings at the node `1456`. -/
def nodeLit1456 : ℕ := precomputed% 26775 0xd92107112db9d320
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1456)
    (fun v ↦ residualKernel.profStage1 v 1456) 1456)

/-- The check of the node `1456`. -/
theorem nodeLit1456_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1456)
      (fun v ↦ residualKernel.profStage1 v 1456) 1456 nodeLit1456 = true := by
  decide +kernel

/-- The packed pairings at the node `1457`. -/
def nodeLit1457 : ℕ := precomputed% 26775 0x570d4a4da01c8403
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1457)
    (fun v ↦ residualKernel.profStage1 v 1457) 1457)

/-- The check of the node `1457`. -/
theorem nodeLit1457_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1457)
      (fun v ↦ residualKernel.profStage1 v 1457) 1457 nodeLit1457 = true := by
  decide +kernel

/-- The packed pairings at the node `1458`. -/
def nodeLit1458 : ℕ := precomputed% 26775 0x6566344b8e42dc9c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1458)
    (fun v ↦ residualKernel.profStage1 v 1458) 1458)

/-- The check of the node `1458`. -/
theorem nodeLit1458_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1458)
      (fun v ↦ residualKernel.profStage1 v 1458) 1458 nodeLit1458 = true := by
  decide +kernel

/-- The packed pairings at the node `1459`. -/
def nodeLit1459 : ℕ := precomputed% 26775 0x8daa14e8c7addbae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1459)
    (fun v ↦ residualKernel.profStage1 v 1459) 1459)

/-- The check of the node `1459`. -/
theorem nodeLit1459_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1459)
      (fun v ↦ residualKernel.profStage1 v 1459) 1459 nodeLit1459 = true := by
  decide +kernel

/-- The packed pairings at the node `1460`. -/
def nodeLit1460 : ℕ := precomputed% 26775 0x5dbefbaa0130b840
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1460)
    (fun v ↦ residualKernel.profStage1 v 1460) 1460)

/-- The check of the node `1460`. -/
theorem nodeLit1460_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1460)
      (fun v ↦ residualKernel.profStage1 v 1460) 1460 nodeLit1460 = true := by
  decide +kernel

/-- The packed pairings at the node `1461`. -/
def nodeLit1461 : ℕ := precomputed% 26775 0x6c514f4199d67839
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1461)
    (fun v ↦ residualKernel.profStage1 v 1461) 1461)

/-- The check of the node `1461`. -/
theorem nodeLit1461_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1461)
      (fun v ↦ residualKernel.profStage1 v 1461) 1461 nodeLit1461 = true := by
  decide +kernel

/-- The packed pairings at the node `1462`. -/
def nodeLit1462 : ℕ := precomputed% 26775 0x0e4821a87ac9ba31
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1462)
    (fun v ↦ residualKernel.profStage1 v 1462) 1462)

/-- The check of the node `1462`. -/
theorem nodeLit1462_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1462)
      (fun v ↦ residualKernel.profStage1 v 1462) 1462 nodeLit1462 = true := by
  decide +kernel

/-- The packed pairings at the node `1463`. -/
def nodeLit1463 : ℕ := precomputed% 26775 0xb52afbf7752a764f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1463)
    (fun v ↦ residualKernel.profStage1 v 1463) 1463)

/-- The check of the node `1463`. -/
theorem nodeLit1463_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1463)
      (fun v ↦ residualKernel.profStage1 v 1463) 1463 nodeLit1463 = true := by
  decide +kernel

/-- The packed pairings at the node `1464`. -/
def nodeLit1464 : ℕ := precomputed% 26775 0x7703b1f3e929c56d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1464)
    (fun v ↦ residualKernel.profStage1 v 1464) 1464)

/-- The check of the node `1464`. -/
theorem nodeLit1464_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1464)
      (fun v ↦ residualKernel.profStage1 v 1464) 1464 nodeLit1464 = true := by
  decide +kernel

/-- The packed pairings at the node `1465`. -/
def nodeLit1465 : ℕ := precomputed% 26775 0x68b879092e39d23d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1465)
    (fun v ↦ residualKernel.profStage1 v 1465) 1465)

/-- The check of the node `1465`. -/
theorem nodeLit1465_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1465)
      (fun v ↦ residualKernel.profStage1 v 1465) 1465 nodeLit1465 = true := by
  decide +kernel

/-- The packed pairings at the node `1466`. -/
def nodeLit1466 : ℕ := precomputed% 26775 0xf044fcae2507bfc3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1466)
    (fun v ↦ residualKernel.profStage1 v 1466) 1466)

/-- The check of the node `1466`. -/
theorem nodeLit1466_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1466)
      (fun v ↦ residualKernel.profStage1 v 1466) 1466 nodeLit1466 = true := by
  decide +kernel

/-- The packed pairings at the node `1467`. -/
def nodeLit1467 : ℕ := precomputed% 26775 0x8cfb10968d10c1a5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1467)
    (fun v ↦ residualKernel.profStage1 v 1467) 1467)

/-- The check of the node `1467`. -/
theorem nodeLit1467_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1467)
      (fun v ↦ residualKernel.profStage1 v 1467) 1467 nodeLit1467 = true := by
  decide +kernel

/-- The packed pairings at the node `1468`. -/
def nodeLit1468 : ℕ := precomputed% 26775 0x15d488c0fd473106
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1468)
    (fun v ↦ residualKernel.profStage1 v 1468) 1468)

/-- The check of the node `1468`. -/
theorem nodeLit1468_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1468)
      (fun v ↦ residualKernel.profStage1 v 1468) 1468 nodeLit1468 = true := by
  decide +kernel

/-- The packed pairings at the node `1469`. -/
def nodeLit1469 : ℕ := precomputed% 26775 0x6ca004a84e04848e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1469)
    (fun v ↦ residualKernel.profStage1 v 1469) 1469)

/-- The check of the node `1469`. -/
theorem nodeLit1469_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1469)
      (fun v ↦ residualKernel.profStage1 v 1469) 1469 nodeLit1469 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
