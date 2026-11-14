/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes10
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes11

/-!
# The residual node checks of the upper family, nodes 150 to 179

The stored packed pairings of the node `150 + i` (`nodeLitG5 i`) and the checks of the nodes 150 to
179 (`ResidualNodes.Nodes10` to `Nodes11`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `150 + i`. -/
def nodeLitG5 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit150
        else
          if i < 2 then
            nodeLit151
          else
            nodeLit152
      else
        if i < 5 then
          if i < 4 then
            nodeLit153
          else
            nodeLit154
        else
          if i < 6 then
            nodeLit155
          else
            nodeLit156
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit157
          else
            nodeLit158
        else
          if i < 10 then
            nodeLit159
          else
            nodeLit160
      else
        if i < 13 then
          if i < 12 then
            nodeLit161
          else
            nodeLit162
        else
          if i < 14 then
            nodeLit163
          else
            nodeLit164
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit165
        else
          if i < 17 then
            nodeLit166
          else
            nodeLit167
      else
        if i < 20 then
          if i < 19 then
            nodeLit168
          else
            nodeLit169
        else
          if i < 21 then
            nodeLit170
          else
            nodeLit171
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit172
          else
            nodeLit173
        else
          if i < 25 then
            nodeLit174
          else
            nodeLit175
      else
        if i < 28 then
          if i < 27 then
            nodeLit176
          else
            nodeLit177
        else
          if i < 29 then
            nodeLit178
          else
            nodeLit179

/-- The checks of the nodes `150` to `179`. -/
theorem shard5_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (150 + i))
      (fun v ↦ residualKernel.profStage1 v (150 + i)) (150 + i) (nodeLitG5 i) = true := by
  interval_cases i
  · exact nodeLit150_check
  · exact nodeLit151_check
  · exact nodeLit152_check
  · exact nodeLit153_check
  · exact nodeLit154_check
  · exact nodeLit155_check
  · exact nodeLit156_check
  · exact nodeLit157_check
  · exact nodeLit158_check
  · exact nodeLit159_check
  · exact nodeLit160_check
  · exact nodeLit161_check
  · exact nodeLit162_check
  · exact nodeLit163_check
  · exact nodeLit164_check
  · exact nodeLit165_check
  · exact nodeLit166_check
  · exact nodeLit167_check
  · exact nodeLit168_check
  · exact nodeLit169_check
  · exact nodeLit170_check
  · exact nodeLit171_check
  · exact nodeLit172_check
  · exact nodeLit173_check
  · exact nodeLit174_check
  · exact nodeLit175_check
  · exact nodeLit176_check
  · exact nodeLit177_check
  · exact nodeLit178_check
  · exact nodeLit179_check

end NavierStokes.Nonuniqueness.Shifted.Upper
