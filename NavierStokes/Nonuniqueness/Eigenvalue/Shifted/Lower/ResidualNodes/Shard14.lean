/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes28
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes29

/-!
# The residual node checks of the lower family, nodes 420 to 449

The stored packed pairings of the node `420 + i` (`nodeLitG14 i`) and the checks of the nodes 420 to
449 (`ResidualNodes.Nodes28` to `Nodes29`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `420 + i`. -/
def nodeLitG14 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit420
        else
          if i < 2 then
            nodeLit421
          else
            nodeLit422
      else
        if i < 5 then
          if i < 4 then
            nodeLit423
          else
            nodeLit424
        else
          if i < 6 then
            nodeLit425
          else
            nodeLit426
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit427
          else
            nodeLit428
        else
          if i < 10 then
            nodeLit429
          else
            nodeLit430
      else
        if i < 13 then
          if i < 12 then
            nodeLit431
          else
            nodeLit432
        else
          if i < 14 then
            nodeLit433
          else
            nodeLit434
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit435
        else
          if i < 17 then
            nodeLit436
          else
            nodeLit437
      else
        if i < 20 then
          if i < 19 then
            nodeLit438
          else
            nodeLit439
        else
          if i < 21 then
            nodeLit440
          else
            nodeLit441
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit442
          else
            nodeLit443
        else
          if i < 25 then
            nodeLit444
          else
            nodeLit445
      else
        if i < 28 then
          if i < 27 then
            nodeLit446
          else
            nodeLit447
        else
          if i < 29 then
            nodeLit448
          else
            nodeLit449

/-- The checks of the nodes `420` to `449`. -/
theorem shard14_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (420 + i))
      (fun v ↦ residualKernel.profStage1 v (420 + i)) (420 + i) (nodeLitG14 i) = true := by
  interval_cases i
  · exact nodeLit420_check
  · exact nodeLit421_check
  · exact nodeLit422_check
  · exact nodeLit423_check
  · exact nodeLit424_check
  · exact nodeLit425_check
  · exact nodeLit426_check
  · exact nodeLit427_check
  · exact nodeLit428_check
  · exact nodeLit429_check
  · exact nodeLit430_check
  · exact nodeLit431_check
  · exact nodeLit432_check
  · exact nodeLit433_check
  · exact nodeLit434_check
  · exact nodeLit435_check
  · exact nodeLit436_check
  · exact nodeLit437_check
  · exact nodeLit438_check
  · exact nodeLit439_check
  · exact nodeLit440_check
  · exact nodeLit441_check
  · exact nodeLit442_check
  · exact nodeLit443_check
  · exact nodeLit444_check
  · exact nodeLit445_check
  · exact nodeLit446_check
  · exact nodeLit447_check
  · exact nodeLit448_check
  · exact nodeLit449_check

end NavierStokes.Nonuniqueness.Shifted.Lower
