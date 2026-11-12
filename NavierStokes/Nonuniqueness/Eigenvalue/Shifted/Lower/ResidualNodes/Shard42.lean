/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes84
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes85

/-!
# The residual node checks of the lower family, nodes 1260 to 1289

The stored packed pairings of the node `1260 + i` (`nodeLitG42 i`) and the checks of the nodes 1260
to 1289 (`ResidualNodes.Nodes84` to `Nodes85`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1260 + i`. -/
def nodeLitG42 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1260
        else
          if i < 2 then
            nodeLit1261
          else
            nodeLit1262
      else
        if i < 5 then
          if i < 4 then
            nodeLit1263
          else
            nodeLit1264
        else
          if i < 6 then
            nodeLit1265
          else
            nodeLit1266
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1267
          else
            nodeLit1268
        else
          if i < 10 then
            nodeLit1269
          else
            nodeLit1270
      else
        if i < 13 then
          if i < 12 then
            nodeLit1271
          else
            nodeLit1272
        else
          if i < 14 then
            nodeLit1273
          else
            nodeLit1274
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1275
        else
          if i < 17 then
            nodeLit1276
          else
            nodeLit1277
      else
        if i < 20 then
          if i < 19 then
            nodeLit1278
          else
            nodeLit1279
        else
          if i < 21 then
            nodeLit1280
          else
            nodeLit1281
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1282
          else
            nodeLit1283
        else
          if i < 25 then
            nodeLit1284
          else
            nodeLit1285
      else
        if i < 28 then
          if i < 27 then
            nodeLit1286
          else
            nodeLit1287
        else
          if i < 29 then
            nodeLit1288
          else
            nodeLit1289

/-- The checks of the nodes `1260` to `1289`. -/
theorem shard42_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1260 + i))
      (fun v ↦ residualKernel.profStage1 v (1260 + i)) (1260 + i) (nodeLitG42 i) = true := by
  interval_cases i
  · exact nodeLit1260_check
  · exact nodeLit1261_check
  · exact nodeLit1262_check
  · exact nodeLit1263_check
  · exact nodeLit1264_check
  · exact nodeLit1265_check
  · exact nodeLit1266_check
  · exact nodeLit1267_check
  · exact nodeLit1268_check
  · exact nodeLit1269_check
  · exact nodeLit1270_check
  · exact nodeLit1271_check
  · exact nodeLit1272_check
  · exact nodeLit1273_check
  · exact nodeLit1274_check
  · exact nodeLit1275_check
  · exact nodeLit1276_check
  · exact nodeLit1277_check
  · exact nodeLit1278_check
  · exact nodeLit1279_check
  · exact nodeLit1280_check
  · exact nodeLit1281_check
  · exact nodeLit1282_check
  · exact nodeLit1283_check
  · exact nodeLit1284_check
  · exact nodeLit1285_check
  · exact nodeLit1286_check
  · exact nodeLit1287_check
  · exact nodeLit1288_check
  · exact nodeLit1289_check

end NavierStokes.Nonuniqueness.Shifted.Lower
