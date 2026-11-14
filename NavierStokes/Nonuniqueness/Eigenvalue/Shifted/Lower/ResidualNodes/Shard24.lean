/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes48
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes49

/-!
# The residual node checks of the lower family, nodes 720 to 749

The stored packed pairings of the node `720 + i` (`nodeLitG24 i`) and the checks of the nodes 720 to
749 (`ResidualNodes.Nodes48` to `Nodes49`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `720 + i`. -/
def nodeLitG24 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit720
        else
          if i < 2 then
            nodeLit721
          else
            nodeLit722
      else
        if i < 5 then
          if i < 4 then
            nodeLit723
          else
            nodeLit724
        else
          if i < 6 then
            nodeLit725
          else
            nodeLit726
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit727
          else
            nodeLit728
        else
          if i < 10 then
            nodeLit729
          else
            nodeLit730
      else
        if i < 13 then
          if i < 12 then
            nodeLit731
          else
            nodeLit732
        else
          if i < 14 then
            nodeLit733
          else
            nodeLit734
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit735
        else
          if i < 17 then
            nodeLit736
          else
            nodeLit737
      else
        if i < 20 then
          if i < 19 then
            nodeLit738
          else
            nodeLit739
        else
          if i < 21 then
            nodeLit740
          else
            nodeLit741
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit742
          else
            nodeLit743
        else
          if i < 25 then
            nodeLit744
          else
            nodeLit745
      else
        if i < 28 then
          if i < 27 then
            nodeLit746
          else
            nodeLit747
        else
          if i < 29 then
            nodeLit748
          else
            nodeLit749

/-- The checks of the nodes `720` to `749`. -/
theorem shard24_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (720 + i))
      (fun v ↦ residualKernel.profStage1 v (720 + i)) (720 + i) (nodeLitG24 i) = true := by
  interval_cases i
  · exact nodeLit720_check
  · exact nodeLit721_check
  · exact nodeLit722_check
  · exact nodeLit723_check
  · exact nodeLit724_check
  · exact nodeLit725_check
  · exact nodeLit726_check
  · exact nodeLit727_check
  · exact nodeLit728_check
  · exact nodeLit729_check
  · exact nodeLit730_check
  · exact nodeLit731_check
  · exact nodeLit732_check
  · exact nodeLit733_check
  · exact nodeLit734_check
  · exact nodeLit735_check
  · exact nodeLit736_check
  · exact nodeLit737_check
  · exact nodeLit738_check
  · exact nodeLit739_check
  · exact nodeLit740_check
  · exact nodeLit741_check
  · exact nodeLit742_check
  · exact nodeLit743_check
  · exact nodeLit744_check
  · exact nodeLit745_check
  · exact nodeLit746_check
  · exact nodeLit747_check
  · exact nodeLit748_check
  · exact nodeLit749_check

end NavierStokes.Nonuniqueness.Shifted.Lower
