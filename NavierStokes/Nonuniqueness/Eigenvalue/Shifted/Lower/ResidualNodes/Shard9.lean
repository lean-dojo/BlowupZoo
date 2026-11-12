/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes18
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes19

/-!
# The residual node checks of the lower family, nodes 270 to 299

The stored packed pairings of the node `270 + i` (`nodeLitG9 i`) and the checks of the nodes 270 to
299 (`ResidualNodes.Nodes18` to `Nodes19`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `270 + i`. -/
def nodeLitG9 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit270
        else
          if i < 2 then
            nodeLit271
          else
            nodeLit272
      else
        if i < 5 then
          if i < 4 then
            nodeLit273
          else
            nodeLit274
        else
          if i < 6 then
            nodeLit275
          else
            nodeLit276
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit277
          else
            nodeLit278
        else
          if i < 10 then
            nodeLit279
          else
            nodeLit280
      else
        if i < 13 then
          if i < 12 then
            nodeLit281
          else
            nodeLit282
        else
          if i < 14 then
            nodeLit283
          else
            nodeLit284
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit285
        else
          if i < 17 then
            nodeLit286
          else
            nodeLit287
      else
        if i < 20 then
          if i < 19 then
            nodeLit288
          else
            nodeLit289
        else
          if i < 21 then
            nodeLit290
          else
            nodeLit291
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit292
          else
            nodeLit293
        else
          if i < 25 then
            nodeLit294
          else
            nodeLit295
      else
        if i < 28 then
          if i < 27 then
            nodeLit296
          else
            nodeLit297
        else
          if i < 29 then
            nodeLit298
          else
            nodeLit299

/-- The checks of the nodes `270` to `299`. -/
theorem shard9_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (270 + i))
      (fun v ↦ residualKernel.profStage1 v (270 + i)) (270 + i) (nodeLitG9 i) = true := by
  interval_cases i
  · exact nodeLit270_check
  · exact nodeLit271_check
  · exact nodeLit272_check
  · exact nodeLit273_check
  · exact nodeLit274_check
  · exact nodeLit275_check
  · exact nodeLit276_check
  · exact nodeLit277_check
  · exact nodeLit278_check
  · exact nodeLit279_check
  · exact nodeLit280_check
  · exact nodeLit281_check
  · exact nodeLit282_check
  · exact nodeLit283_check
  · exact nodeLit284_check
  · exact nodeLit285_check
  · exact nodeLit286_check
  · exact nodeLit287_check
  · exact nodeLit288_check
  · exact nodeLit289_check
  · exact nodeLit290_check
  · exact nodeLit291_check
  · exact nodeLit292_check
  · exact nodeLit293_check
  · exact nodeLit294_check
  · exact nodeLit295_check
  · exact nodeLit296_check
  · exact nodeLit297_check
  · exact nodeLit298_check
  · exact nodeLit299_check

end NavierStokes.Nonuniqueness.Shifted.Lower
