/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes3

/-!
# The residual node checks of the upper family, nodes 30 to 59

The stored packed pairings of the node `30 + i` (`nodeLitG1 i`) and the checks of the nodes 30 to 59
(`ResidualNodes.Nodes2` to `Nodes3`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `30 + i`. -/
def nodeLitG1 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit30
        else
          if i < 2 then
            nodeLit31
          else
            nodeLit32
      else
        if i < 5 then
          if i < 4 then
            nodeLit33
          else
            nodeLit34
        else
          if i < 6 then
            nodeLit35
          else
            nodeLit36
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit37
          else
            nodeLit38
        else
          if i < 10 then
            nodeLit39
          else
            nodeLit40
      else
        if i < 13 then
          if i < 12 then
            nodeLit41
          else
            nodeLit42
        else
          if i < 14 then
            nodeLit43
          else
            nodeLit44
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit45
        else
          if i < 17 then
            nodeLit46
          else
            nodeLit47
      else
        if i < 20 then
          if i < 19 then
            nodeLit48
          else
            nodeLit49
        else
          if i < 21 then
            nodeLit50
          else
            nodeLit51
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit52
          else
            nodeLit53
        else
          if i < 25 then
            nodeLit54
          else
            nodeLit55
      else
        if i < 28 then
          if i < 27 then
            nodeLit56
          else
            nodeLit57
        else
          if i < 29 then
            nodeLit58
          else
            nodeLit59

/-- The checks of the nodes `30` to `59`. -/
theorem shard1_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (30 + i))
      (fun v ↦ residualKernel.profStage1 v (30 + i)) (30 + i) (nodeLitG1 i) = true := by
  interval_cases i
  · exact nodeLit30_check
  · exact nodeLit31_check
  · exact nodeLit32_check
  · exact nodeLit33_check
  · exact nodeLit34_check
  · exact nodeLit35_check
  · exact nodeLit36_check
  · exact nodeLit37_check
  · exact nodeLit38_check
  · exact nodeLit39_check
  · exact nodeLit40_check
  · exact nodeLit41_check
  · exact nodeLit42_check
  · exact nodeLit43_check
  · exact nodeLit44_check
  · exact nodeLit45_check
  · exact nodeLit46_check
  · exact nodeLit47_check
  · exact nodeLit48_check
  · exact nodeLit49_check
  · exact nodeLit50_check
  · exact nodeLit51_check
  · exact nodeLit52_check
  · exact nodeLit53_check
  · exact nodeLit54_check
  · exact nodeLit55_check
  · exact nodeLit56_check
  · exact nodeLit57_check
  · exact nodeLit58_check
  · exact nodeLit59_check

end NavierStokes.Nonuniqueness.Shifted.Upper
