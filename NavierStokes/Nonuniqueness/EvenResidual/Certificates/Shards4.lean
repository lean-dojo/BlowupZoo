/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes8
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes9
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 200 to 249

The stored packed pairings of the node `200 + i` (`evNodeLitG4 i`) and the checks of the nodes 200
to 249 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `200 + i`. -/
def evNodeLitG4 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode200
          else
            if i < 2 then
              evNode201
            else
              evNode202
        else
          if i < 4 then
            evNode203
          else
            if i < 5 then
              evNode204
            else
              evNode205
      else
        if i < 9 then
          if i < 7 then
            evNode206
          else
            if i < 8 then
              evNode207
            else
              evNode208
        else
          if i < 10 then
            evNode209
          else
            if i < 11 then
              evNode210
            else
              evNode211
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode212
          else
            if i < 14 then
              evNode213
            else
              evNode214
        else
          if i < 16 then
            evNode215
          else
            if i < 17 then
              evNode216
            else
              evNode217
      else
        if i < 21 then
          if i < 19 then
            evNode218
          else
            if i < 20 then
              evNode219
            else
              evNode220
        else
          if i < 23 then
            if i < 22 then
              evNode221
            else
              evNode222
          else
            if i < 24 then
              evNode223
            else
              evNode224
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode225
          else
            if i < 27 then
              evNode226
            else
              evNode227
        else
          if i < 29 then
            evNode228
          else
            if i < 30 then
              evNode229
            else
              evNode230
      else
        if i < 34 then
          if i < 32 then
            evNode231
          else
            if i < 33 then
              evNode232
            else
              evNode233
        else
          if i < 35 then
            evNode234
          else
            if i < 36 then
              evNode235
            else
              evNode236
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode237
          else
            if i < 39 then
              evNode238
            else
              evNode239
        else
          if i < 41 then
            evNode240
          else
            if i < 42 then
              evNode241
            else
              evNode242
      else
        if i < 46 then
          if i < 44 then
            evNode243
          else
            if i < 45 then
              evNode244
            else
              evNode245
        else
          if i < 48 then
            if i < 47 then
              evNode246
            else
              evNode247
          else
            if i < 49 then
              evNode248
            else
              evNode249

/-- For `i < 50`, the stored values of node `200 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG4 i`. -/
theorem evShard4_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (200 + i))
      (fun v ↦ evenKernel.profStage1 v (200 + i)) (200 + i) (evNodeLitG4 i) = true := by
  interval_cases i
  · exact evNode200_check
  · exact evNode201_check
  · exact evNode202_check
  · exact evNode203_check
  · exact evNode204_check
  · exact evNode205_check
  · exact evNode206_check
  · exact evNode207_check
  · exact evNode208_check
  · exact evNode209_check
  · exact evNode210_check
  · exact evNode211_check
  · exact evNode212_check
  · exact evNode213_check
  · exact evNode214_check
  · exact evNode215_check
  · exact evNode216_check
  · exact evNode217_check
  · exact evNode218_check
  · exact evNode219_check
  · exact evNode220_check
  · exact evNode221_check
  · exact evNode222_check
  · exact evNode223_check
  · exact evNode224_check
  · exact evNode225_check
  · exact evNode226_check
  · exact evNode227_check
  · exact evNode228_check
  · exact evNode229_check
  · exact evNode230_check
  · exact evNode231_check
  · exact evNode232_check
  · exact evNode233_check
  · exact evNode234_check
  · exact evNode235_check
  · exact evNode236_check
  · exact evNode237_check
  · exact evNode238_check
  · exact evNode239_check
  · exact evNode240_check
  · exact evNode241_check
  · exact evNode242_check
  · exact evNode243_check
  · exact evNode244_check
  · exact evNode245_check
  · exact evNode246_check
  · exact evNode247_check
  · exact evNode248_check
  · exact evNode249_check

end NavierStokes.Nonuniqueness.EvenResidual
