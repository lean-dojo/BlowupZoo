/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes26
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes27

/-!
# The residual node checks of the upper family, nodes 390 to 419

The stored packed pairings of the node `390 + i` (`nodeLitG13 i`) and the checks of the nodes 390 to
419 (`ResidualNodes.Nodes26` to `Nodes27`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `390 + i`. -/
def nodeLitG13 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit390
        else
          if i < 2 then
            nodeLit391
          else
            nodeLit392
      else
        if i < 5 then
          if i < 4 then
            nodeLit393
          else
            nodeLit394
        else
          if i < 6 then
            nodeLit395
          else
            nodeLit396
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit397
          else
            nodeLit398
        else
          if i < 10 then
            nodeLit399
          else
            nodeLit400
      else
        if i < 13 then
          if i < 12 then
            nodeLit401
          else
            nodeLit402
        else
          if i < 14 then
            nodeLit403
          else
            nodeLit404
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit405
        else
          if i < 17 then
            nodeLit406
          else
            nodeLit407
      else
        if i < 20 then
          if i < 19 then
            nodeLit408
          else
            nodeLit409
        else
          if i < 21 then
            nodeLit410
          else
            nodeLit411
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit412
          else
            nodeLit413
        else
          if i < 25 then
            nodeLit414
          else
            nodeLit415
      else
        if i < 28 then
          if i < 27 then
            nodeLit416
          else
            nodeLit417
        else
          if i < 29 then
            nodeLit418
          else
            nodeLit419

/-- The checks of the nodes `390` to `419`. -/
theorem shard13_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (390 + i))
      (fun v ↦ residualKernel.profStage1 v (390 + i)) (390 + i) (nodeLitG13 i) = true := by
  interval_cases i
  · exact nodeLit390_check
  · exact nodeLit391_check
  · exact nodeLit392_check
  · exact nodeLit393_check
  · exact nodeLit394_check
  · exact nodeLit395_check
  · exact nodeLit396_check
  · exact nodeLit397_check
  · exact nodeLit398_check
  · exact nodeLit399_check
  · exact nodeLit400_check
  · exact nodeLit401_check
  · exact nodeLit402_check
  · exact nodeLit403_check
  · exact nodeLit404_check
  · exact nodeLit405_check
  · exact nodeLit406_check
  · exact nodeLit407_check
  · exact nodeLit408_check
  · exact nodeLit409_check
  · exact nodeLit410_check
  · exact nodeLit411_check
  · exact nodeLit412_check
  · exact nodeLit413_check
  · exact nodeLit414_check
  · exact nodeLit415_check
  · exact nodeLit416_check
  · exact nodeLit417_check
  · exact nodeLit418_check
  · exact nodeLit419_check

end NavierStokes.Nonuniqueness.Shifted.Upper
