/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes36
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes37

/-!
# The residual node checks of the lower family, nodes 540 to 569

The stored packed pairings of the node `540 + i` (`nodeLitG18 i`) and the checks of the nodes 540 to
569 (`ResidualNodes.Nodes36` to `Nodes37`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `540 + i`. -/
def nodeLitG18 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit540
        else
          if i < 2 then
            nodeLit541
          else
            nodeLit542
      else
        if i < 5 then
          if i < 4 then
            nodeLit543
          else
            nodeLit544
        else
          if i < 6 then
            nodeLit545
          else
            nodeLit546
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit547
          else
            nodeLit548
        else
          if i < 10 then
            nodeLit549
          else
            nodeLit550
      else
        if i < 13 then
          if i < 12 then
            nodeLit551
          else
            nodeLit552
        else
          if i < 14 then
            nodeLit553
          else
            nodeLit554
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit555
        else
          if i < 17 then
            nodeLit556
          else
            nodeLit557
      else
        if i < 20 then
          if i < 19 then
            nodeLit558
          else
            nodeLit559
        else
          if i < 21 then
            nodeLit560
          else
            nodeLit561
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit562
          else
            nodeLit563
        else
          if i < 25 then
            nodeLit564
          else
            nodeLit565
      else
        if i < 28 then
          if i < 27 then
            nodeLit566
          else
            nodeLit567
        else
          if i < 29 then
            nodeLit568
          else
            nodeLit569

/-- The checks of the nodes `540` to `569`. -/
theorem shard18_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (540 + i))
      (fun v ↦ residualKernel.profStage1 v (540 + i)) (540 + i) (nodeLitG18 i) = true := by
  interval_cases i
  · exact nodeLit540_check
  · exact nodeLit541_check
  · exact nodeLit542_check
  · exact nodeLit543_check
  · exact nodeLit544_check
  · exact nodeLit545_check
  · exact nodeLit546_check
  · exact nodeLit547_check
  · exact nodeLit548_check
  · exact nodeLit549_check
  · exact nodeLit550_check
  · exact nodeLit551_check
  · exact nodeLit552_check
  · exact nodeLit553_check
  · exact nodeLit554_check
  · exact nodeLit555_check
  · exact nodeLit556_check
  · exact nodeLit557_check
  · exact nodeLit558_check
  · exact nodeLit559_check
  · exact nodeLit560_check
  · exact nodeLit561_check
  · exact nodeLit562_check
  · exact nodeLit563_check
  · exact nodeLit564_check
  · exact nodeLit565_check
  · exact nodeLit566_check
  · exact nodeLit567_check
  · exact nodeLit568_check
  · exact nodeLit569_check

end NavierStokes.Nonuniqueness.Shifted.Lower
