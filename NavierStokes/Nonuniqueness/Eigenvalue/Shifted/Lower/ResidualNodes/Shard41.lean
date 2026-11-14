/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes82
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes83

/-!
# The residual node checks of the lower family, nodes 1230 to 1259

The stored packed pairings of the node `1230 + i` (`nodeLitG41 i`) and the checks of the nodes 1230
to 1259 (`ResidualNodes.Nodes82` to `Nodes83`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1230 + i`. -/
def nodeLitG41 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1230
        else
          if i < 2 then
            nodeLit1231
          else
            nodeLit1232
      else
        if i < 5 then
          if i < 4 then
            nodeLit1233
          else
            nodeLit1234
        else
          if i < 6 then
            nodeLit1235
          else
            nodeLit1236
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1237
          else
            nodeLit1238
        else
          if i < 10 then
            nodeLit1239
          else
            nodeLit1240
      else
        if i < 13 then
          if i < 12 then
            nodeLit1241
          else
            nodeLit1242
        else
          if i < 14 then
            nodeLit1243
          else
            nodeLit1244
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1245
        else
          if i < 17 then
            nodeLit1246
          else
            nodeLit1247
      else
        if i < 20 then
          if i < 19 then
            nodeLit1248
          else
            nodeLit1249
        else
          if i < 21 then
            nodeLit1250
          else
            nodeLit1251
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1252
          else
            nodeLit1253
        else
          if i < 25 then
            nodeLit1254
          else
            nodeLit1255
      else
        if i < 28 then
          if i < 27 then
            nodeLit1256
          else
            nodeLit1257
        else
          if i < 29 then
            nodeLit1258
          else
            nodeLit1259

/-- The checks of the nodes `1230` to `1259`. -/
theorem shard41_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1230 + i))
      (fun v ↦ residualKernel.profStage1 v (1230 + i)) (1230 + i) (nodeLitG41 i) = true := by
  interval_cases i
  · exact nodeLit1230_check
  · exact nodeLit1231_check
  · exact nodeLit1232_check
  · exact nodeLit1233_check
  · exact nodeLit1234_check
  · exact nodeLit1235_check
  · exact nodeLit1236_check
  · exact nodeLit1237_check
  · exact nodeLit1238_check
  · exact nodeLit1239_check
  · exact nodeLit1240_check
  · exact nodeLit1241_check
  · exact nodeLit1242_check
  · exact nodeLit1243_check
  · exact nodeLit1244_check
  · exact nodeLit1245_check
  · exact nodeLit1246_check
  · exact nodeLit1247_check
  · exact nodeLit1248_check
  · exact nodeLit1249_check
  · exact nodeLit1250_check
  · exact nodeLit1251_check
  · exact nodeLit1252_check
  · exact nodeLit1253_check
  · exact nodeLit1254_check
  · exact nodeLit1255_check
  · exact nodeLit1256_check
  · exact nodeLit1257_check
  · exact nodeLit1258_check
  · exact nodeLit1259_check

end NavierStokes.Nonuniqueness.Shifted.Lower
