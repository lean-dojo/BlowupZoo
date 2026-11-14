/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes6
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes7

/-!
# The residual node checks of the upper family, nodes 90 to 119

The stored packed pairings of the node `90 + i` (`nodeLitG3 i`) and the checks of the nodes 90 to
119 (`ResidualNodes.Nodes6` to `Nodes7`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `90 + i`. -/
def nodeLitG3 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit90
        else
          if i < 2 then
            nodeLit91
          else
            nodeLit92
      else
        if i < 5 then
          if i < 4 then
            nodeLit93
          else
            nodeLit94
        else
          if i < 6 then
            nodeLit95
          else
            nodeLit96
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit97
          else
            nodeLit98
        else
          if i < 10 then
            nodeLit99
          else
            nodeLit100
      else
        if i < 13 then
          if i < 12 then
            nodeLit101
          else
            nodeLit102
        else
          if i < 14 then
            nodeLit103
          else
            nodeLit104
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit105
        else
          if i < 17 then
            nodeLit106
          else
            nodeLit107
      else
        if i < 20 then
          if i < 19 then
            nodeLit108
          else
            nodeLit109
        else
          if i < 21 then
            nodeLit110
          else
            nodeLit111
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit112
          else
            nodeLit113
        else
          if i < 25 then
            nodeLit114
          else
            nodeLit115
      else
        if i < 28 then
          if i < 27 then
            nodeLit116
          else
            nodeLit117
        else
          if i < 29 then
            nodeLit118
          else
            nodeLit119

/-- The checks of the nodes `90` to `119`. -/
theorem shard3_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (90 + i))
      (fun v ↦ residualKernel.profStage1 v (90 + i)) (90 + i) (nodeLitG3 i) = true := by
  interval_cases i
  · exact nodeLit90_check
  · exact nodeLit91_check
  · exact nodeLit92_check
  · exact nodeLit93_check
  · exact nodeLit94_check
  · exact nodeLit95_check
  · exact nodeLit96_check
  · exact nodeLit97_check
  · exact nodeLit98_check
  · exact nodeLit99_check
  · exact nodeLit100_check
  · exact nodeLit101_check
  · exact nodeLit102_check
  · exact nodeLit103_check
  · exact nodeLit104_check
  · exact nodeLit105_check
  · exact nodeLit106_check
  · exact nodeLit107_check
  · exact nodeLit108_check
  · exact nodeLit109_check
  · exact nodeLit110_check
  · exact nodeLit111_check
  · exact nodeLit112_check
  · exact nodeLit113_check
  · exact nodeLit114_check
  · exact nodeLit115_check
  · exact nodeLit116_check
  · exact nodeLit117_check
  · exact nodeLit118_check
  · exact nodeLit119_check

end NavierStokes.Nonuniqueness.Shifted.Upper
