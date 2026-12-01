/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 1380 to 1409

For every node `j` of this range, `nodeLit1380` to `nodeLit1409` store the packed pairings of the 25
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

/-- The packed pairings at the node `1395`. -/
def nodeLit1395 : ℕ := precomputed% 26775 0x5dcd9ae46be247f7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1395)
    (fun v ↦ residualKernel.profStage1 v 1395) 1395)

/-- The check of the node `1395`. -/
theorem nodeLit1395_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1395)
      (fun v ↦ residualKernel.profStage1 v 1395) 1395 nodeLit1395 = true := by
  decide +kernel

/-- The packed pairings at the node `1396`. -/
def nodeLit1396 : ℕ := precomputed% 26775 0x1e2a93eb9e62caca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1396)
    (fun v ↦ residualKernel.profStage1 v 1396) 1396)

/-- The check of the node `1396`. -/
theorem nodeLit1396_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1396)
      (fun v ↦ residualKernel.profStage1 v 1396) 1396 nodeLit1396 = true := by
  decide +kernel

/-- The packed pairings at the node `1397`. -/
def nodeLit1397 : ℕ := precomputed% 26775 0xd7cf7e0ec4b1af93
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1397)
    (fun v ↦ residualKernel.profStage1 v 1397) 1397)

/-- The check of the node `1397`. -/
theorem nodeLit1397_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1397)
      (fun v ↦ residualKernel.profStage1 v 1397) 1397 nodeLit1397 = true := by
  decide +kernel

/-- The packed pairings at the node `1398`. -/
def nodeLit1398 : ℕ := precomputed% 26775 0x0fad83b79b013aba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1398)
    (fun v ↦ residualKernel.profStage1 v 1398) 1398)

/-- The check of the node `1398`. -/
theorem nodeLit1398_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1398)
      (fun v ↦ residualKernel.profStage1 v 1398) 1398 nodeLit1398 = true := by
  decide +kernel

/-- The packed pairings at the node `1399`. -/
def nodeLit1399 : ℕ := precomputed% 26775 0x7ac2355e45c886ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1399)
    (fun v ↦ residualKernel.profStage1 v 1399) 1399)

/-- The check of the node `1399`. -/
theorem nodeLit1399_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1399)
      (fun v ↦ residualKernel.profStage1 v 1399) 1399 nodeLit1399 = true := by
  decide +kernel

/-- The packed pairings at the node `1400`. -/
def nodeLit1400 : ℕ := precomputed% 26775 0x85885e2c461e5394
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1400)
    (fun v ↦ residualKernel.profStage1 v 1400) 1400)

/-- The check of the node `1400`. -/
theorem nodeLit1400_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1400)
      (fun v ↦ residualKernel.profStage1 v 1400) 1400 nodeLit1400 = true := by
  decide +kernel

/-- The packed pairings at the node `1401`. -/
def nodeLit1401 : ℕ := precomputed% 26775 0x6a5e87776c510ce3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1401)
    (fun v ↦ residualKernel.profStage1 v 1401) 1401)

/-- The check of the node `1401`. -/
theorem nodeLit1401_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1401)
      (fun v ↦ residualKernel.profStage1 v 1401) 1401 nodeLit1401 = true := by
  decide +kernel

/-- The packed pairings at the node `1402`. -/
def nodeLit1402 : ℕ := precomputed% 26775 0x848634e1ead34a3c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1402)
    (fun v ↦ residualKernel.profStage1 v 1402) 1402)

/-- The check of the node `1402`. -/
theorem nodeLit1402_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1402)
      (fun v ↦ residualKernel.profStage1 v 1402) 1402 nodeLit1402 = true := by
  decide +kernel

/-- The packed pairings at the node `1403`. -/
def nodeLit1403 : ℕ := precomputed% 26775 0x4c48078410b4dd5f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1403)
    (fun v ↦ residualKernel.profStage1 v 1403) 1403)

/-- The check of the node `1403`. -/
theorem nodeLit1403_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1403)
      (fun v ↦ residualKernel.profStage1 v 1403) 1403 nodeLit1403 = true := by
  decide +kernel

/-- The packed pairings at the node `1404`. -/
def nodeLit1404 : ℕ := precomputed% 26775 0xba9fe6271b406399
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1404)
    (fun v ↦ residualKernel.profStage1 v 1404) 1404)

/-- The check of the node `1404`. -/
theorem nodeLit1404_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1404)
      (fun v ↦ residualKernel.profStage1 v 1404) 1404 nodeLit1404 = true := by
  decide +kernel

/-- The packed pairings at the node `1405`. -/
def nodeLit1405 : ℕ := precomputed% 26775 0x1507279909665c2d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1405)
    (fun v ↦ residualKernel.profStage1 v 1405) 1405)

/-- The check of the node `1405`. -/
theorem nodeLit1405_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1405)
      (fun v ↦ residualKernel.profStage1 v 1405) 1405 nodeLit1405 = true := by
  decide +kernel

/-- The packed pairings at the node `1406`. -/
def nodeLit1406 : ℕ := precomputed% 26775 0xbe4c0c8547ccf672
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1406)
    (fun v ↦ residualKernel.profStage1 v 1406) 1406)

/-- The check of the node `1406`. -/
theorem nodeLit1406_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1406)
      (fun v ↦ residualKernel.profStage1 v 1406) 1406 nodeLit1406 = true := by
  decide +kernel

/-- The packed pairings at the node `1407`. -/
def nodeLit1407 : ℕ := precomputed% 26775 0x94ed9ba780ccbfe0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1407)
    (fun v ↦ residualKernel.profStage1 v 1407) 1407)

/-- The check of the node `1407`. -/
theorem nodeLit1407_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1407)
      (fun v ↦ residualKernel.profStage1 v 1407) 1407 nodeLit1407 = true := by
  decide +kernel

/-- The packed pairings at the node `1408`. -/
def nodeLit1408 : ℕ := precomputed% 26775 0xee301f9c9006bb56
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1408)
    (fun v ↦ residualKernel.profStage1 v 1408) 1408)

/-- The check of the node `1408`. -/
theorem nodeLit1408_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1408)
      (fun v ↦ residualKernel.profStage1 v 1408) 1408 nodeLit1408 = true := by
  decide +kernel

/-- The packed pairings at the node `1409`. -/
def nodeLit1409 : ℕ := precomputed% 26775 0x8f91aa711cf5bc88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1409)
    (fun v ↦ residualKernel.profStage1 v 1409) 1409)

/-- The check of the node `1409`. -/
theorem nodeLit1409_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1409)
      (fun v ↦ residualKernel.profStage1 v 1409) 1409 nodeLit1409 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
