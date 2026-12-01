/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes8
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes9
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 200 to 249

The stored packed pairings of the node `200 + i` (`resNodeLitG4 i`) and the checks of the nodes 200
to 249 (`Certificates/ResidualNodes/Nodes8` to `Nodes9`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `200 + i`. -/
def resNodeLitG4 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode200
          else
            if i < 2 then
              resNode201
            else
              resNode202
        else
          if i < 4 then
            resNode203
          else
            if i < 5 then
              resNode204
            else
              resNode205
      else
        if i < 9 then
          if i < 7 then
            resNode206
          else
            if i < 8 then
              resNode207
            else
              resNode208
        else
          if i < 10 then
            resNode209
          else
            if i < 11 then
              resNode210
            else
              resNode211
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode212
          else
            if i < 14 then
              resNode213
            else
              resNode214
        else
          if i < 16 then
            resNode215
          else
            if i < 17 then
              resNode216
            else
              resNode217
      else
        if i < 21 then
          if i < 19 then
            resNode218
          else
            if i < 20 then
              resNode219
            else
              resNode220
        else
          if i < 23 then
            if i < 22 then
              resNode221
            else
              resNode222
          else
            if i < 24 then
              resNode223
            else
              resNode224
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode225
          else
            if i < 27 then
              resNode226
            else
              resNode227
        else
          if i < 29 then
            resNode228
          else
            if i < 30 then
              resNode229
            else
              resNode230
      else
        if i < 34 then
          if i < 32 then
            resNode231
          else
            if i < 33 then
              resNode232
            else
              resNode233
        else
          if i < 35 then
            resNode234
          else
            if i < 36 then
              resNode235
            else
              resNode236
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode237
          else
            if i < 39 then
              resNode238
            else
              resNode239
        else
          if i < 41 then
            resNode240
          else
            if i < 42 then
              resNode241
            else
              resNode242
      else
        if i < 46 then
          if i < 44 then
            resNode243
          else
            if i < 45 then
              resNode244
            else
              resNode245
        else
          if i < 48 then
            if i < 47 then
              resNode246
            else
              resNode247
          else
            if i < 49 then
              resNode248
            else
              resNode249

/-- For `i < 50`, node `200 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG4 i`. -/
theorem resShard4_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (200 + i))
      (fun v ↦ residualKernel.profStage1 v (200 + i)) (200 + i) (resNodeLitG4 i) = true := by
  interval_cases i
  · exact resNode200_check
  · exact resNode201_check
  · exact resNode202_check
  · exact resNode203_check
  · exact resNode204_check
  · exact resNode205_check
  · exact resNode206_check
  · exact resNode207_check
  · exact resNode208_check
  · exact resNode209_check
  · exact resNode210_check
  · exact resNode211_check
  · exact resNode212_check
  · exact resNode213_check
  · exact resNode214_check
  · exact resNode215_check
  · exact resNode216_check
  · exact resNode217_check
  · exact resNode218_check
  · exact resNode219_check
  · exact resNode220_check
  · exact resNode221_check
  · exact resNode222_check
  · exact resNode223_check
  · exact resNode224_check
  · exact resNode225_check
  · exact resNode226_check
  · exact resNode227_check
  · exact resNode228_check
  · exact resNode229_check
  · exact resNode230_check
  · exact resNode231_check
  · exact resNode232_check
  · exact resNode233_check
  · exact resNode234_check
  · exact resNode235_check
  · exact resNode236_check
  · exact resNode237_check
  · exact resNode238_check
  · exact resNode239_check
  · exact resNode240_check
  · exact resNode241_check
  · exact resNode242_check
  · exact resNode243_check
  · exact resNode244_check
  · exact resNode245_check
  · exact resNode246_check
  · exact resNode247_check
  · exact resNode248_check
  · exact resNode249_check

end NavierStokes.Nonuniqueness.Determinant
