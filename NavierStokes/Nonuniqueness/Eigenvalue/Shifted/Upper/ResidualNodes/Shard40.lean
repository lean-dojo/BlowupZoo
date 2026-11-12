/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes80
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes81

/-!
# The residual node checks of the upper family, nodes 1200 to 1229

The stored packed pairings of the node `1200 + i` (`nodeLitG40 i`) and the checks of the nodes 1200
to 1229 (`ResidualNodes.Nodes80` to `Nodes81`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1200 + i`. -/
def nodeLitG40 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1200
        else
          if i < 2 then
            nodeLit1201
          else
            nodeLit1202
      else
        if i < 5 then
          if i < 4 then
            nodeLit1203
          else
            nodeLit1204
        else
          if i < 6 then
            nodeLit1205
          else
            nodeLit1206
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1207
          else
            nodeLit1208
        else
          if i < 10 then
            nodeLit1209
          else
            nodeLit1210
      else
        if i < 13 then
          if i < 12 then
            nodeLit1211
          else
            nodeLit1212
        else
          if i < 14 then
            nodeLit1213
          else
            nodeLit1214
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1215
        else
          if i < 17 then
            nodeLit1216
          else
            nodeLit1217
      else
        if i < 20 then
          if i < 19 then
            nodeLit1218
          else
            nodeLit1219
        else
          if i < 21 then
            nodeLit1220
          else
            nodeLit1221
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1222
          else
            nodeLit1223
        else
          if i < 25 then
            nodeLit1224
          else
            nodeLit1225
      else
        if i < 28 then
          if i < 27 then
            nodeLit1226
          else
            nodeLit1227
        else
          if i < 29 then
            nodeLit1228
          else
            nodeLit1229

/-- The checks of the nodes `1200` to `1229`. -/
theorem shard40_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1200 + i))
      (fun v ↦ residualKernel.profStage1 v (1200 + i)) (1200 + i) (nodeLitG40 i) = true := by
  interval_cases i
  · exact nodeLit1200_check
  · exact nodeLit1201_check
  · exact nodeLit1202_check
  · exact nodeLit1203_check
  · exact nodeLit1204_check
  · exact nodeLit1205_check
  · exact nodeLit1206_check
  · exact nodeLit1207_check
  · exact nodeLit1208_check
  · exact nodeLit1209_check
  · exact nodeLit1210_check
  · exact nodeLit1211_check
  · exact nodeLit1212_check
  · exact nodeLit1213_check
  · exact nodeLit1214_check
  · exact nodeLit1215_check
  · exact nodeLit1216_check
  · exact nodeLit1217_check
  · exact nodeLit1218_check
  · exact nodeLit1219_check
  · exact nodeLit1220_check
  · exact nodeLit1221_check
  · exact nodeLit1222_check
  · exact nodeLit1223_check
  · exact nodeLit1224_check
  · exact nodeLit1225_check
  · exact nodeLit1226_check
  · exact nodeLit1227_check
  · exact nodeLit1228_check
  · exact nodeLit1229_check

end NavierStokes.Nonuniqueness.Shifted.Upper
