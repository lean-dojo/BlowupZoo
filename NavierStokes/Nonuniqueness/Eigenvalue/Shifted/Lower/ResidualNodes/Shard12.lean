/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes24
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes25

/-!
# The residual node checks of the lower family, nodes 360 to 389

The stored packed pairings of the node `360 + i` (`nodeLitG12 i`) and the checks of the nodes 360 to
389 (`ResidualNodes.Nodes24` to `Nodes25`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `360 + i`. -/
def nodeLitG12 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit360
        else
          if i < 2 then
            nodeLit361
          else
            nodeLit362
      else
        if i < 5 then
          if i < 4 then
            nodeLit363
          else
            nodeLit364
        else
          if i < 6 then
            nodeLit365
          else
            nodeLit366
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit367
          else
            nodeLit368
        else
          if i < 10 then
            nodeLit369
          else
            nodeLit370
      else
        if i < 13 then
          if i < 12 then
            nodeLit371
          else
            nodeLit372
        else
          if i < 14 then
            nodeLit373
          else
            nodeLit374
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit375
        else
          if i < 17 then
            nodeLit376
          else
            nodeLit377
      else
        if i < 20 then
          if i < 19 then
            nodeLit378
          else
            nodeLit379
        else
          if i < 21 then
            nodeLit380
          else
            nodeLit381
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit382
          else
            nodeLit383
        else
          if i < 25 then
            nodeLit384
          else
            nodeLit385
      else
        if i < 28 then
          if i < 27 then
            nodeLit386
          else
            nodeLit387
        else
          if i < 29 then
            nodeLit388
          else
            nodeLit389

/-- The checks of the nodes `360` to `389`. -/
theorem shard12_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (360 + i))
      (fun v ↦ residualKernel.profStage1 v (360 + i)) (360 + i) (nodeLitG12 i) = true := by
  interval_cases i
  · exact nodeLit360_check
  · exact nodeLit361_check
  · exact nodeLit362_check
  · exact nodeLit363_check
  · exact nodeLit364_check
  · exact nodeLit365_check
  · exact nodeLit366_check
  · exact nodeLit367_check
  · exact nodeLit368_check
  · exact nodeLit369_check
  · exact nodeLit370_check
  · exact nodeLit371_check
  · exact nodeLit372_check
  · exact nodeLit373_check
  · exact nodeLit374_check
  · exact nodeLit375_check
  · exact nodeLit376_check
  · exact nodeLit377_check
  · exact nodeLit378_check
  · exact nodeLit379_check
  · exact nodeLit380_check
  · exact nodeLit381_check
  · exact nodeLit382_check
  · exact nodeLit383_check
  · exact nodeLit384_check
  · exact nodeLit385_check
  · exact nodeLit386_check
  · exact nodeLit387_check
  · exact nodeLit388_check
  · exact nodeLit389_check

end NavierStokes.Nonuniqueness.Shifted.Lower
