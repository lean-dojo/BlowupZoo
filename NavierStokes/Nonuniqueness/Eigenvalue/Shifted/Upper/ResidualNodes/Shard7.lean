/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes14
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes15

/-!
# The residual node checks of the upper family, nodes 210 to 239

The stored packed pairings of the node `210 + i` (`nodeLitG7 i`) and the checks of the nodes 210 to
239 (`ResidualNodes.Nodes14` to `Nodes15`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `210 + i`. -/
def nodeLitG7 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit210
        else
          if i < 2 then
            nodeLit211
          else
            nodeLit212
      else
        if i < 5 then
          if i < 4 then
            nodeLit213
          else
            nodeLit214
        else
          if i < 6 then
            nodeLit215
          else
            nodeLit216
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit217
          else
            nodeLit218
        else
          if i < 10 then
            nodeLit219
          else
            nodeLit220
      else
        if i < 13 then
          if i < 12 then
            nodeLit221
          else
            nodeLit222
        else
          if i < 14 then
            nodeLit223
          else
            nodeLit224
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit225
        else
          if i < 17 then
            nodeLit226
          else
            nodeLit227
      else
        if i < 20 then
          if i < 19 then
            nodeLit228
          else
            nodeLit229
        else
          if i < 21 then
            nodeLit230
          else
            nodeLit231
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit232
          else
            nodeLit233
        else
          if i < 25 then
            nodeLit234
          else
            nodeLit235
      else
        if i < 28 then
          if i < 27 then
            nodeLit236
          else
            nodeLit237
        else
          if i < 29 then
            nodeLit238
          else
            nodeLit239

/-- The checks of the nodes `210` to `239`. -/
theorem shard7_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (210 + i))
      (fun v ↦ residualKernel.profStage1 v (210 + i)) (210 + i) (nodeLitG7 i) = true := by
  interval_cases i
  · exact nodeLit210_check
  · exact nodeLit211_check
  · exact nodeLit212_check
  · exact nodeLit213_check
  · exact nodeLit214_check
  · exact nodeLit215_check
  · exact nodeLit216_check
  · exact nodeLit217_check
  · exact nodeLit218_check
  · exact nodeLit219_check
  · exact nodeLit220_check
  · exact nodeLit221_check
  · exact nodeLit222_check
  · exact nodeLit223_check
  · exact nodeLit224_check
  · exact nodeLit225_check
  · exact nodeLit226_check
  · exact nodeLit227_check
  · exact nodeLit228_check
  · exact nodeLit229_check
  · exact nodeLit230_check
  · exact nodeLit231_check
  · exact nodeLit232_check
  · exact nodeLit233_check
  · exact nodeLit234_check
  · exact nodeLit235_check
  · exact nodeLit236_check
  · exact nodeLit237_check
  · exact nodeLit238_check
  · exact nodeLit239_check

end NavierStokes.Nonuniqueness.Shifted.Upper
