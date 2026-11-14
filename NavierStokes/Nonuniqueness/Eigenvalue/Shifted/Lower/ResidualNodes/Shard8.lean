/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes16
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes17

/-!
# The residual node checks of the lower family, nodes 240 to 269

The stored packed pairings of the node `240 + i` (`nodeLitG8 i`) and the checks of the nodes 240 to
269 (`ResidualNodes.Nodes16` to `Nodes17`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `240 + i`. -/
def nodeLitG8 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit240
        else
          if i < 2 then
            nodeLit241
          else
            nodeLit242
      else
        if i < 5 then
          if i < 4 then
            nodeLit243
          else
            nodeLit244
        else
          if i < 6 then
            nodeLit245
          else
            nodeLit246
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit247
          else
            nodeLit248
        else
          if i < 10 then
            nodeLit249
          else
            nodeLit250
      else
        if i < 13 then
          if i < 12 then
            nodeLit251
          else
            nodeLit252
        else
          if i < 14 then
            nodeLit253
          else
            nodeLit254
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit255
        else
          if i < 17 then
            nodeLit256
          else
            nodeLit257
      else
        if i < 20 then
          if i < 19 then
            nodeLit258
          else
            nodeLit259
        else
          if i < 21 then
            nodeLit260
          else
            nodeLit261
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit262
          else
            nodeLit263
        else
          if i < 25 then
            nodeLit264
          else
            nodeLit265
      else
        if i < 28 then
          if i < 27 then
            nodeLit266
          else
            nodeLit267
        else
          if i < 29 then
            nodeLit268
          else
            nodeLit269

/-- The checks of the nodes `240` to `269`. -/
theorem shard8_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (240 + i))
      (fun v ↦ residualKernel.profStage1 v (240 + i)) (240 + i) (nodeLitG8 i) = true := by
  interval_cases i
  · exact nodeLit240_check
  · exact nodeLit241_check
  · exact nodeLit242_check
  · exact nodeLit243_check
  · exact nodeLit244_check
  · exact nodeLit245_check
  · exact nodeLit246_check
  · exact nodeLit247_check
  · exact nodeLit248_check
  · exact nodeLit249_check
  · exact nodeLit250_check
  · exact nodeLit251_check
  · exact nodeLit252_check
  · exact nodeLit253_check
  · exact nodeLit254_check
  · exact nodeLit255_check
  · exact nodeLit256_check
  · exact nodeLit257_check
  · exact nodeLit258_check
  · exact nodeLit259_check
  · exact nodeLit260_check
  · exact nodeLit261_check
  · exact nodeLit262_check
  · exact nodeLit263_check
  · exact nodeLit264_check
  · exact nodeLit265_check
  · exact nodeLit266_check
  · exact nodeLit267_check
  · exact nodeLit268_check
  · exact nodeLit269_check

end NavierStokes.Nonuniqueness.Shifted.Lower
