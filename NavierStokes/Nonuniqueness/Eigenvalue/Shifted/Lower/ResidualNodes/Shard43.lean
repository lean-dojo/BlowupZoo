/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes86
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes87

/-!
# The residual node checks of the lower family, nodes 1290 to 1319

The stored packed pairings of the node `1290 + i` (`nodeLitG43 i`) and the checks of the nodes 1290
to 1319 (`ResidualNodes.Nodes86` to `Nodes87`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1290 + i`. -/
def nodeLitG43 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1290
        else
          if i < 2 then
            nodeLit1291
          else
            nodeLit1292
      else
        if i < 5 then
          if i < 4 then
            nodeLit1293
          else
            nodeLit1294
        else
          if i < 6 then
            nodeLit1295
          else
            nodeLit1296
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1297
          else
            nodeLit1298
        else
          if i < 10 then
            nodeLit1299
          else
            nodeLit1300
      else
        if i < 13 then
          if i < 12 then
            nodeLit1301
          else
            nodeLit1302
        else
          if i < 14 then
            nodeLit1303
          else
            nodeLit1304
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1305
        else
          if i < 17 then
            nodeLit1306
          else
            nodeLit1307
      else
        if i < 20 then
          if i < 19 then
            nodeLit1308
          else
            nodeLit1309
        else
          if i < 21 then
            nodeLit1310
          else
            nodeLit1311
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1312
          else
            nodeLit1313
        else
          if i < 25 then
            nodeLit1314
          else
            nodeLit1315
      else
        if i < 28 then
          if i < 27 then
            nodeLit1316
          else
            nodeLit1317
        else
          if i < 29 then
            nodeLit1318
          else
            nodeLit1319

/-- The checks of the nodes `1290` to `1319`. -/
theorem shard43_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1290 + i))
      (fun v ↦ residualKernel.profStage1 v (1290 + i)) (1290 + i) (nodeLitG43 i) = true := by
  interval_cases i
  · exact nodeLit1290_check
  · exact nodeLit1291_check
  · exact nodeLit1292_check
  · exact nodeLit1293_check
  · exact nodeLit1294_check
  · exact nodeLit1295_check
  · exact nodeLit1296_check
  · exact nodeLit1297_check
  · exact nodeLit1298_check
  · exact nodeLit1299_check
  · exact nodeLit1300_check
  · exact nodeLit1301_check
  · exact nodeLit1302_check
  · exact nodeLit1303_check
  · exact nodeLit1304_check
  · exact nodeLit1305_check
  · exact nodeLit1306_check
  · exact nodeLit1307_check
  · exact nodeLit1308_check
  · exact nodeLit1309_check
  · exact nodeLit1310_check
  · exact nodeLit1311_check
  · exact nodeLit1312_check
  · exact nodeLit1313_check
  · exact nodeLit1314_check
  · exact nodeLit1315_check
  · exact nodeLit1316_check
  · exact nodeLit1317_check
  · exact nodeLit1318_check
  · exact nodeLit1319_check

end NavierStokes.Nonuniqueness.Shifted.Lower
