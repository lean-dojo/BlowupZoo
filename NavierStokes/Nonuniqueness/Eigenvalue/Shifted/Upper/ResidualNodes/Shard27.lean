/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes54
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes55

/-!
# The residual node checks of the upper family, nodes 810 to 839

The stored packed pairings of the node `810 + i` (`nodeLitG27 i`) and the checks of the nodes 810 to
839 (`ResidualNodes.Nodes54` to `Nodes55`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `810 + i`. -/
def nodeLitG27 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit810
        else
          if i < 2 then
            nodeLit811
          else
            nodeLit812
      else
        if i < 5 then
          if i < 4 then
            nodeLit813
          else
            nodeLit814
        else
          if i < 6 then
            nodeLit815
          else
            nodeLit816
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit817
          else
            nodeLit818
        else
          if i < 10 then
            nodeLit819
          else
            nodeLit820
      else
        if i < 13 then
          if i < 12 then
            nodeLit821
          else
            nodeLit822
        else
          if i < 14 then
            nodeLit823
          else
            nodeLit824
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit825
        else
          if i < 17 then
            nodeLit826
          else
            nodeLit827
      else
        if i < 20 then
          if i < 19 then
            nodeLit828
          else
            nodeLit829
        else
          if i < 21 then
            nodeLit830
          else
            nodeLit831
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit832
          else
            nodeLit833
        else
          if i < 25 then
            nodeLit834
          else
            nodeLit835
      else
        if i < 28 then
          if i < 27 then
            nodeLit836
          else
            nodeLit837
        else
          if i < 29 then
            nodeLit838
          else
            nodeLit839

/-- The checks of the nodes `810` to `839`. -/
theorem shard27_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (810 + i))
      (fun v ↦ residualKernel.profStage1 v (810 + i)) (810 + i) (nodeLitG27 i) = true := by
  interval_cases i
  · exact nodeLit810_check
  · exact nodeLit811_check
  · exact nodeLit812_check
  · exact nodeLit813_check
  · exact nodeLit814_check
  · exact nodeLit815_check
  · exact nodeLit816_check
  · exact nodeLit817_check
  · exact nodeLit818_check
  · exact nodeLit819_check
  · exact nodeLit820_check
  · exact nodeLit821_check
  · exact nodeLit822_check
  · exact nodeLit823_check
  · exact nodeLit824_check
  · exact nodeLit825_check
  · exact nodeLit826_check
  · exact nodeLit827_check
  · exact nodeLit828_check
  · exact nodeLit829_check
  · exact nodeLit830_check
  · exact nodeLit831_check
  · exact nodeLit832_check
  · exact nodeLit833_check
  · exact nodeLit834_check
  · exact nodeLit835_check
  · exact nodeLit836_check
  · exact nodeLit837_check
  · exact nodeLit838_check
  · exact nodeLit839_check

end NavierStokes.Nonuniqueness.Shifted.Upper
