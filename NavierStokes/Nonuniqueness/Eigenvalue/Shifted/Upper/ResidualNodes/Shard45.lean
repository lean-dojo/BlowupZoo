/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes90
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes91

/-!
# The residual node checks of the upper family, nodes 1350 to 1379

The stored packed pairings of the node `1350 + i` (`nodeLitG45 i`) and the checks of the nodes 1350
to 1379 (`ResidualNodes.Nodes90` to `Nodes91`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1350 + i`. -/
def nodeLitG45 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1350
        else
          if i < 2 then
            nodeLit1351
          else
            nodeLit1352
      else
        if i < 5 then
          if i < 4 then
            nodeLit1353
          else
            nodeLit1354
        else
          if i < 6 then
            nodeLit1355
          else
            nodeLit1356
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1357
          else
            nodeLit1358
        else
          if i < 10 then
            nodeLit1359
          else
            nodeLit1360
      else
        if i < 13 then
          if i < 12 then
            nodeLit1361
          else
            nodeLit1362
        else
          if i < 14 then
            nodeLit1363
          else
            nodeLit1364
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1365
        else
          if i < 17 then
            nodeLit1366
          else
            nodeLit1367
      else
        if i < 20 then
          if i < 19 then
            nodeLit1368
          else
            nodeLit1369
        else
          if i < 21 then
            nodeLit1370
          else
            nodeLit1371
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1372
          else
            nodeLit1373
        else
          if i < 25 then
            nodeLit1374
          else
            nodeLit1375
      else
        if i < 28 then
          if i < 27 then
            nodeLit1376
          else
            nodeLit1377
        else
          if i < 29 then
            nodeLit1378
          else
            nodeLit1379

/-- The checks of the nodes `1350` to `1379`. -/
theorem shard45_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1350 + i))
      (fun v ↦ residualKernel.profStage1 v (1350 + i)) (1350 + i) (nodeLitG45 i) = true := by
  interval_cases i
  · exact nodeLit1350_check
  · exact nodeLit1351_check
  · exact nodeLit1352_check
  · exact nodeLit1353_check
  · exact nodeLit1354_check
  · exact nodeLit1355_check
  · exact nodeLit1356_check
  · exact nodeLit1357_check
  · exact nodeLit1358_check
  · exact nodeLit1359_check
  · exact nodeLit1360_check
  · exact nodeLit1361_check
  · exact nodeLit1362_check
  · exact nodeLit1363_check
  · exact nodeLit1364_check
  · exact nodeLit1365_check
  · exact nodeLit1366_check
  · exact nodeLit1367_check
  · exact nodeLit1368_check
  · exact nodeLit1369_check
  · exact nodeLit1370_check
  · exact nodeLit1371_check
  · exact nodeLit1372_check
  · exact nodeLit1373_check
  · exact nodeLit1374_check
  · exact nodeLit1375_check
  · exact nodeLit1376_check
  · exact nodeLit1377_check
  · exact nodeLit1378_check
  · exact nodeLit1379_check

end NavierStokes.Nonuniqueness.Shifted.Upper
