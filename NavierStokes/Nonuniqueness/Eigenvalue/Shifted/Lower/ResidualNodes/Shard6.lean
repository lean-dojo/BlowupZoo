/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes12
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes13

/-!
# The residual node checks of the lower family, nodes 180 to 209

The stored packed pairings of the node `180 + i` (`nodeLitG6 i`) and the checks of the nodes 180 to
209 (`ResidualNodes.Nodes12` to `Nodes13`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `180 + i`. -/
def nodeLitG6 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit180
        else
          if i < 2 then
            nodeLit181
          else
            nodeLit182
      else
        if i < 5 then
          if i < 4 then
            nodeLit183
          else
            nodeLit184
        else
          if i < 6 then
            nodeLit185
          else
            nodeLit186
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit187
          else
            nodeLit188
        else
          if i < 10 then
            nodeLit189
          else
            nodeLit190
      else
        if i < 13 then
          if i < 12 then
            nodeLit191
          else
            nodeLit192
        else
          if i < 14 then
            nodeLit193
          else
            nodeLit194
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit195
        else
          if i < 17 then
            nodeLit196
          else
            nodeLit197
      else
        if i < 20 then
          if i < 19 then
            nodeLit198
          else
            nodeLit199
        else
          if i < 21 then
            nodeLit200
          else
            nodeLit201
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit202
          else
            nodeLit203
        else
          if i < 25 then
            nodeLit204
          else
            nodeLit205
      else
        if i < 28 then
          if i < 27 then
            nodeLit206
          else
            nodeLit207
        else
          if i < 29 then
            nodeLit208
          else
            nodeLit209

/-- The checks of the nodes `180` to `209`. -/
theorem shard6_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (180 + i))
      (fun v ↦ residualKernel.profStage1 v (180 + i)) (180 + i) (nodeLitG6 i) = true := by
  interval_cases i
  · exact nodeLit180_check
  · exact nodeLit181_check
  · exact nodeLit182_check
  · exact nodeLit183_check
  · exact nodeLit184_check
  · exact nodeLit185_check
  · exact nodeLit186_check
  · exact nodeLit187_check
  · exact nodeLit188_check
  · exact nodeLit189_check
  · exact nodeLit190_check
  · exact nodeLit191_check
  · exact nodeLit192_check
  · exact nodeLit193_check
  · exact nodeLit194_check
  · exact nodeLit195_check
  · exact nodeLit196_check
  · exact nodeLit197_check
  · exact nodeLit198_check
  · exact nodeLit199_check
  · exact nodeLit200_check
  · exact nodeLit201_check
  · exact nodeLit202_check
  · exact nodeLit203_check
  · exact nodeLit204_check
  · exact nodeLit205_check
  · exact nodeLit206_check
  · exact nodeLit207_check
  · exact nodeLit208_check
  · exact nodeLit209_check

end NavierStokes.Nonuniqueness.Shifted.Lower
