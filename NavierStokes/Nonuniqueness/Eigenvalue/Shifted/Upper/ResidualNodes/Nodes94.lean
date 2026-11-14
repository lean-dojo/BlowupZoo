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
# The residual pairings of the upper family at the nodes 1410 to 1424

For every node `j` of this range, `nodeLit1410` to `nodeLit1424` store the packed pairings of the 25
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

/-- The packed pairings at the node `1410`. -/
def nodeLit1410 : ℕ := precomputed% 26775 0xc718a5b2d7af8b33
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1410)
    (fun v ↦ residualKernel.profStage1 v 1410) 1410)

/-- The check of the node `1410`. -/
theorem nodeLit1410_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1410)
      (fun v ↦ residualKernel.profStage1 v 1410) 1410 nodeLit1410 = true := by
  decide +kernel

/-- The packed pairings at the node `1411`. -/
def nodeLit1411 : ℕ := precomputed% 26775 0xdaa90b35f5b47b01
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1411)
    (fun v ↦ residualKernel.profStage1 v 1411) 1411)

/-- The check of the node `1411`. -/
theorem nodeLit1411_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1411)
      (fun v ↦ residualKernel.profStage1 v 1411) 1411 nodeLit1411 = true := by
  decide +kernel

/-- The packed pairings at the node `1412`. -/
def nodeLit1412 : ℕ := precomputed% 26775 0x3cdf0fe802ccb121
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1412)
    (fun v ↦ residualKernel.profStage1 v 1412) 1412)

/-- The check of the node `1412`. -/
theorem nodeLit1412_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1412)
      (fun v ↦ residualKernel.profStage1 v 1412) 1412 nodeLit1412 = true := by
  decide +kernel

/-- The packed pairings at the node `1413`. -/
def nodeLit1413 : ℕ := precomputed% 26775 0x723ede5f696df71c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1413)
    (fun v ↦ residualKernel.profStage1 v 1413) 1413)

/-- The check of the node `1413`. -/
theorem nodeLit1413_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1413)
      (fun v ↦ residualKernel.profStage1 v 1413) 1413 nodeLit1413 = true := by
  decide +kernel

/-- The packed pairings at the node `1414`. -/
def nodeLit1414 : ℕ := precomputed% 26775 0x3b02f715b2422df4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1414)
    (fun v ↦ residualKernel.profStage1 v 1414) 1414)

/-- The check of the node `1414`. -/
theorem nodeLit1414_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1414)
      (fun v ↦ residualKernel.profStage1 v 1414) 1414 nodeLit1414 = true := by
  decide +kernel

/-- The packed pairings at the node `1415`. -/
def nodeLit1415 : ℕ := precomputed% 26775 0xcf55200f532d6e2d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1415)
    (fun v ↦ residualKernel.profStage1 v 1415) 1415)

/-- The check of the node `1415`. -/
theorem nodeLit1415_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1415)
      (fun v ↦ residualKernel.profStage1 v 1415) 1415 nodeLit1415 = true := by
  decide +kernel

/-- The packed pairings at the node `1416`. -/
def nodeLit1416 : ℕ := precomputed% 26775 0x905d1778d5285b10
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1416)
    (fun v ↦ residualKernel.profStage1 v 1416) 1416)

/-- The check of the node `1416`. -/
theorem nodeLit1416_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1416)
      (fun v ↦ residualKernel.profStage1 v 1416) 1416 nodeLit1416 = true := by
  decide +kernel

/-- The packed pairings at the node `1417`. -/
def nodeLit1417 : ℕ := precomputed% 26775 0xe485a9bd68d0623f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1417)
    (fun v ↦ residualKernel.profStage1 v 1417) 1417)

/-- The check of the node `1417`. -/
theorem nodeLit1417_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1417)
      (fun v ↦ residualKernel.profStage1 v 1417) 1417 nodeLit1417 = true := by
  decide +kernel

/-- The packed pairings at the node `1418`. -/
def nodeLit1418 : ℕ := precomputed% 26775 0x62ac6dfde637698e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1418)
    (fun v ↦ residualKernel.profStage1 v 1418) 1418)

/-- The check of the node `1418`. -/
theorem nodeLit1418_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1418)
      (fun v ↦ residualKernel.profStage1 v 1418) 1418 nodeLit1418 = true := by
  decide +kernel

/-- The packed pairings at the node `1419`. -/
def nodeLit1419 : ℕ := precomputed% 26775 0x62575cf01899b4dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1419)
    (fun v ↦ residualKernel.profStage1 v 1419) 1419)

/-- The check of the node `1419`. -/
theorem nodeLit1419_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1419)
      (fun v ↦ residualKernel.profStage1 v 1419) 1419 nodeLit1419 = true := by
  decide +kernel

/-- The packed pairings at the node `1420`. -/
def nodeLit1420 : ℕ := precomputed% 26775 0xb3c64a5a8116a8c2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1420)
    (fun v ↦ residualKernel.profStage1 v 1420) 1420)

/-- The check of the node `1420`. -/
theorem nodeLit1420_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1420)
      (fun v ↦ residualKernel.profStage1 v 1420) 1420 nodeLit1420 = true := by
  decide +kernel

/-- The packed pairings at the node `1421`. -/
def nodeLit1421 : ℕ := precomputed% 26775 0x1bf5ca4a3ac81d78
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1421)
    (fun v ↦ residualKernel.profStage1 v 1421) 1421)

/-- The check of the node `1421`. -/
theorem nodeLit1421_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1421)
      (fun v ↦ residualKernel.profStage1 v 1421) 1421 nodeLit1421 = true := by
  decide +kernel

/-- The packed pairings at the node `1422`. -/
def nodeLit1422 : ℕ := precomputed% 26775 0x46ee10d0eded4751
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1422)
    (fun v ↦ residualKernel.profStage1 v 1422) 1422)

/-- The check of the node `1422`. -/
theorem nodeLit1422_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1422)
      (fun v ↦ residualKernel.profStage1 v 1422) 1422 nodeLit1422 = true := by
  decide +kernel

/-- The packed pairings at the node `1423`. -/
def nodeLit1423 : ℕ := precomputed% 26775 0x5dd2aed4f30ec6a5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1423)
    (fun v ↦ residualKernel.profStage1 v 1423) 1423)

/-- The check of the node `1423`. -/
theorem nodeLit1423_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1423)
      (fun v ↦ residualKernel.profStage1 v 1423) 1423 nodeLit1423 = true := by
  decide +kernel

/-- The packed pairings at the node `1424`. -/
def nodeLit1424 : ℕ := precomputed% 26775 0xb0e6c5f22003029c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1424)
    (fun v ↦ residualKernel.profStage1 v 1424) 1424)

/-- The check of the node `1424`. -/
theorem nodeLit1424_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1424)
      (fun v ↦ residualKernel.profStage1 v 1424) 1424 nodeLit1424 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
