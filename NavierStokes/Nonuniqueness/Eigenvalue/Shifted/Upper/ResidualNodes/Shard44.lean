/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes88
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes89

/-!
# The residual node checks of the upper family, nodes 1320 to 1349

The stored packed pairings of the node `1320 + i` (`nodeLitG44 i`) and the checks of the nodes 1320
to 1349 (`ResidualNodes.Nodes88` to `Nodes89`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1320 + i`. -/
def nodeLitG44 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1320
        else
          if i < 2 then
            nodeLit1321
          else
            nodeLit1322
      else
        if i < 5 then
          if i < 4 then
            nodeLit1323
          else
            nodeLit1324
        else
          if i < 6 then
            nodeLit1325
          else
            nodeLit1326
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1327
          else
            nodeLit1328
        else
          if i < 10 then
            nodeLit1329
          else
            nodeLit1330
      else
        if i < 13 then
          if i < 12 then
            nodeLit1331
          else
            nodeLit1332
        else
          if i < 14 then
            nodeLit1333
          else
            nodeLit1334
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1335
        else
          if i < 17 then
            nodeLit1336
          else
            nodeLit1337
      else
        if i < 20 then
          if i < 19 then
            nodeLit1338
          else
            nodeLit1339
        else
          if i < 21 then
            nodeLit1340
          else
            nodeLit1341
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1342
          else
            nodeLit1343
        else
          if i < 25 then
            nodeLit1344
          else
            nodeLit1345
      else
        if i < 28 then
          if i < 27 then
            nodeLit1346
          else
            nodeLit1347
        else
          if i < 29 then
            nodeLit1348
          else
            nodeLit1349

/-- The checks of the nodes `1320` to `1349`. -/
theorem shard44_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1320 + i))
      (fun v ↦ residualKernel.profStage1 v (1320 + i)) (1320 + i) (nodeLitG44 i) = true := by
  interval_cases i
  · exact nodeLit1320_check
  · exact nodeLit1321_check
  · exact nodeLit1322_check
  · exact nodeLit1323_check
  · exact nodeLit1324_check
  · exact nodeLit1325_check
  · exact nodeLit1326_check
  · exact nodeLit1327_check
  · exact nodeLit1328_check
  · exact nodeLit1329_check
  · exact nodeLit1330_check
  · exact nodeLit1331_check
  · exact nodeLit1332_check
  · exact nodeLit1333_check
  · exact nodeLit1334_check
  · exact nodeLit1335_check
  · exact nodeLit1336_check
  · exact nodeLit1337_check
  · exact nodeLit1338_check
  · exact nodeLit1339_check
  · exact nodeLit1340_check
  · exact nodeLit1341_check
  · exact nodeLit1342_check
  · exact nodeLit1343_check
  · exact nodeLit1344_check
  · exact nodeLit1345_check
  · exact nodeLit1346_check
  · exact nodeLit1347_check
  · exact nodeLit1348_check
  · exact nodeLit1349_check

end NavierStokes.Nonuniqueness.Shifted.Upper
