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
# The residual pairings of the upper family at the nodes 1380 to 1394

For every node `j` of this range, `nodeLit1380` to `nodeLit1394` store the packed pairings of the 25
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

/-- The packed pairings at the node `1380`. -/
def nodeLit1380 : ℕ := precomputed% 26775 0xa2a5429a20342bac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1380)
    (fun v ↦ residualKernel.profStage1 v 1380) 1380)

/-- The check of the node `1380`. -/
theorem nodeLit1380_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1380)
      (fun v ↦ residualKernel.profStage1 v 1380) 1380 nodeLit1380 = true := by
  decide +kernel

/-- The packed pairings at the node `1381`. -/
def nodeLit1381 : ℕ := precomputed% 26775 0xb1c2e2c6a843ccbd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1381)
    (fun v ↦ residualKernel.profStage1 v 1381) 1381)

/-- The check of the node `1381`. -/
theorem nodeLit1381_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1381)
      (fun v ↦ residualKernel.profStage1 v 1381) 1381 nodeLit1381 = true := by
  decide +kernel

/-- The packed pairings at the node `1382`. -/
def nodeLit1382 : ℕ := precomputed% 26775 0x7c9e915245faaf33
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1382)
    (fun v ↦ residualKernel.profStage1 v 1382) 1382)

/-- The check of the node `1382`. -/
theorem nodeLit1382_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1382)
      (fun v ↦ residualKernel.profStage1 v 1382) 1382 nodeLit1382 = true := by
  decide +kernel

/-- The packed pairings at the node `1383`. -/
def nodeLit1383 : ℕ := precomputed% 26775 0xc1dd3df91ef27f52
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1383)
    (fun v ↦ residualKernel.profStage1 v 1383) 1383)

/-- The check of the node `1383`. -/
theorem nodeLit1383_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1383)
      (fun v ↦ residualKernel.profStage1 v 1383) 1383 nodeLit1383 = true := by
  decide +kernel

/-- The packed pairings at the node `1384`. -/
def nodeLit1384 : ℕ := precomputed% 26775 0x48d89ef73c1e6758
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1384)
    (fun v ↦ residualKernel.profStage1 v 1384) 1384)

/-- The check of the node `1384`. -/
theorem nodeLit1384_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1384)
      (fun v ↦ residualKernel.profStage1 v 1384) 1384 nodeLit1384 = true := by
  decide +kernel

/-- The packed pairings at the node `1385`. -/
def nodeLit1385 : ℕ := precomputed% 26775 0x0baa3cf2890100b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1385)
    (fun v ↦ residualKernel.profStage1 v 1385) 1385)

/-- The check of the node `1385`. -/
theorem nodeLit1385_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1385)
      (fun v ↦ residualKernel.profStage1 v 1385) 1385 nodeLit1385 = true := by
  decide +kernel

/-- The packed pairings at the node `1386`. -/
def nodeLit1386 : ℕ := precomputed% 26775 0xf847b02d2a68b405
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1386)
    (fun v ↦ residualKernel.profStage1 v 1386) 1386)

/-- The check of the node `1386`. -/
theorem nodeLit1386_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1386)
      (fun v ↦ residualKernel.profStage1 v 1386) 1386 nodeLit1386 = true := by
  decide +kernel

/-- The packed pairings at the node `1387`. -/
def nodeLit1387 : ℕ := precomputed% 26775 0x9a5f211613163680
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1387)
    (fun v ↦ residualKernel.profStage1 v 1387) 1387)

/-- The check of the node `1387`. -/
theorem nodeLit1387_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1387)
      (fun v ↦ residualKernel.profStage1 v 1387) 1387 nodeLit1387 = true := by
  decide +kernel

/-- The packed pairings at the node `1388`. -/
def nodeLit1388 : ℕ := precomputed% 26775 0x684364b7c45f8e4f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1388)
    (fun v ↦ residualKernel.profStage1 v 1388) 1388)

/-- The check of the node `1388`. -/
theorem nodeLit1388_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1388)
      (fun v ↦ residualKernel.profStage1 v 1388) 1388 nodeLit1388 = true := by
  decide +kernel

/-- The packed pairings at the node `1389`. -/
def nodeLit1389 : ℕ := precomputed% 26775 0xf2628427b49dc09e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1389)
    (fun v ↦ residualKernel.profStage1 v 1389) 1389)

/-- The check of the node `1389`. -/
theorem nodeLit1389_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1389)
      (fun v ↦ residualKernel.profStage1 v 1389) 1389 nodeLit1389 = true := by
  decide +kernel

/-- The packed pairings at the node `1390`. -/
def nodeLit1390 : ℕ := precomputed% 26775 0x20e2376023815eb5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1390)
    (fun v ↦ residualKernel.profStage1 v 1390) 1390)

/-- The check of the node `1390`. -/
theorem nodeLit1390_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1390)
      (fun v ↦ residualKernel.profStage1 v 1390) 1390 nodeLit1390 = true := by
  decide +kernel

/-- The packed pairings at the node `1391`. -/
def nodeLit1391 : ℕ := precomputed% 26775 0x9c9a12dfd9085afd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1391)
    (fun v ↦ residualKernel.profStage1 v 1391) 1391)

/-- The check of the node `1391`. -/
theorem nodeLit1391_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1391)
      (fun v ↦ residualKernel.profStage1 v 1391) 1391 nodeLit1391 = true := by
  decide +kernel

/-- The packed pairings at the node `1392`. -/
def nodeLit1392 : ℕ := precomputed% 26775 0x40e4f29c0d63ce10
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1392)
    (fun v ↦ residualKernel.profStage1 v 1392) 1392)

/-- The check of the node `1392`. -/
theorem nodeLit1392_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1392)
      (fun v ↦ residualKernel.profStage1 v 1392) 1392 nodeLit1392 = true := by
  decide +kernel

/-- The packed pairings at the node `1393`. -/
def nodeLit1393 : ℕ := precomputed% 26775 0x9f7632d614009d34
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1393)
    (fun v ↦ residualKernel.profStage1 v 1393) 1393)

/-- The check of the node `1393`. -/
theorem nodeLit1393_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1393)
      (fun v ↦ residualKernel.profStage1 v 1393) 1393 nodeLit1393 = true := by
  decide +kernel

/-- The packed pairings at the node `1394`. -/
def nodeLit1394 : ℕ := precomputed% 26775 0x5bc3d5bbc829eb73
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1394)
    (fun v ↦ residualKernel.profStage1 v 1394) 1394)

/-- The check of the node `1394`. -/
theorem nodeLit1394_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1394)
      (fun v ↦ residualKernel.profStage1 v 1394) 1394 nodeLit1394 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
