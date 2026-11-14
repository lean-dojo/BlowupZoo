/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes34
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes35

/-!
# The residual node checks of the lower family, nodes 510 to 539

The stored packed pairings of the node `510 + i` (`nodeLitG17 i`) and the checks of the nodes 510 to
539 (`ResidualNodes.Nodes34` to `Nodes35`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `510 + i`. -/
def nodeLitG17 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit510
        else
          if i < 2 then
            nodeLit511
          else
            nodeLit512
      else
        if i < 5 then
          if i < 4 then
            nodeLit513
          else
            nodeLit514
        else
          if i < 6 then
            nodeLit515
          else
            nodeLit516
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit517
          else
            nodeLit518
        else
          if i < 10 then
            nodeLit519
          else
            nodeLit520
      else
        if i < 13 then
          if i < 12 then
            nodeLit521
          else
            nodeLit522
        else
          if i < 14 then
            nodeLit523
          else
            nodeLit524
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit525
        else
          if i < 17 then
            nodeLit526
          else
            nodeLit527
      else
        if i < 20 then
          if i < 19 then
            nodeLit528
          else
            nodeLit529
        else
          if i < 21 then
            nodeLit530
          else
            nodeLit531
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit532
          else
            nodeLit533
        else
          if i < 25 then
            nodeLit534
          else
            nodeLit535
      else
        if i < 28 then
          if i < 27 then
            nodeLit536
          else
            nodeLit537
        else
          if i < 29 then
            nodeLit538
          else
            nodeLit539

/-- The checks of the nodes `510` to `539`. -/
theorem shard17_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (510 + i))
      (fun v ↦ residualKernel.profStage1 v (510 + i)) (510 + i) (nodeLitG17 i) = true := by
  interval_cases i
  · exact nodeLit510_check
  · exact nodeLit511_check
  · exact nodeLit512_check
  · exact nodeLit513_check
  · exact nodeLit514_check
  · exact nodeLit515_check
  · exact nodeLit516_check
  · exact nodeLit517_check
  · exact nodeLit518_check
  · exact nodeLit519_check
  · exact nodeLit520_check
  · exact nodeLit521_check
  · exact nodeLit522_check
  · exact nodeLit523_check
  · exact nodeLit524_check
  · exact nodeLit525_check
  · exact nodeLit526_check
  · exact nodeLit527_check
  · exact nodeLit528_check
  · exact nodeLit529_check
  · exact nodeLit530_check
  · exact nodeLit531_check
  · exact nodeLit532_check
  · exact nodeLit533_check
  · exact nodeLit534_check
  · exact nodeLit535_check
  · exact nodeLit536_check
  · exact nodeLit537_check
  · exact nodeLit538_check
  · exact nodeLit539_check

end NavierStokes.Nonuniqueness.Shifted.Lower
