/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes92
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes93

/-!
# The residual node checks of the lower family, nodes 1380 to 1409

The stored packed pairings of the node `1380 + i` (`nodeLitG46 i`) and the checks of the nodes 1380
to 1409 (`ResidualNodes.Nodes92` to `Nodes93`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1380 + i`. -/
def nodeLitG46 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1380
        else
          if i < 2 then
            nodeLit1381
          else
            nodeLit1382
      else
        if i < 5 then
          if i < 4 then
            nodeLit1383
          else
            nodeLit1384
        else
          if i < 6 then
            nodeLit1385
          else
            nodeLit1386
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1387
          else
            nodeLit1388
        else
          if i < 10 then
            nodeLit1389
          else
            nodeLit1390
      else
        if i < 13 then
          if i < 12 then
            nodeLit1391
          else
            nodeLit1392
        else
          if i < 14 then
            nodeLit1393
          else
            nodeLit1394
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1395
        else
          if i < 17 then
            nodeLit1396
          else
            nodeLit1397
      else
        if i < 20 then
          if i < 19 then
            nodeLit1398
          else
            nodeLit1399
        else
          if i < 21 then
            nodeLit1400
          else
            nodeLit1401
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1402
          else
            nodeLit1403
        else
          if i < 25 then
            nodeLit1404
          else
            nodeLit1405
      else
        if i < 28 then
          if i < 27 then
            nodeLit1406
          else
            nodeLit1407
        else
          if i < 29 then
            nodeLit1408
          else
            nodeLit1409

/-- The checks of the nodes `1380` to `1409`. -/
theorem shard46_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1380 + i))
      (fun v ↦ residualKernel.profStage1 v (1380 + i)) (1380 + i) (nodeLitG46 i) = true := by
  interval_cases i
  · exact nodeLit1380_check
  · exact nodeLit1381_check
  · exact nodeLit1382_check
  · exact nodeLit1383_check
  · exact nodeLit1384_check
  · exact nodeLit1385_check
  · exact nodeLit1386_check
  · exact nodeLit1387_check
  · exact nodeLit1388_check
  · exact nodeLit1389_check
  · exact nodeLit1390_check
  · exact nodeLit1391_check
  · exact nodeLit1392_check
  · exact nodeLit1393_check
  · exact nodeLit1394_check
  · exact nodeLit1395_check
  · exact nodeLit1396_check
  · exact nodeLit1397_check
  · exact nodeLit1398_check
  · exact nodeLit1399_check
  · exact nodeLit1400_check
  · exact nodeLit1401_check
  · exact nodeLit1402_check
  · exact nodeLit1403_check
  · exact nodeLit1404_check
  · exact nodeLit1405_check
  · exact nodeLit1406_check
  · exact nodeLit1407_check
  · exact nodeLit1408_check
  · exact nodeLit1409_check

end NavierStokes.Nonuniqueness.Shifted.Lower
