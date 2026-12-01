/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes48
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes49
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1200 to 1249

The stored packed pairings of the node `1200 + i` (`evNodeLitG24 i`) and the checks of the nodes
1200 to 1249 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1200 + i`. -/
def evNodeLitG24 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1200
          else
            if i < 2 then
              evNode1201
            else
              evNode1202
        else
          if i < 4 then
            evNode1203
          else
            if i < 5 then
              evNode1204
            else
              evNode1205
      else
        if i < 9 then
          if i < 7 then
            evNode1206
          else
            if i < 8 then
              evNode1207
            else
              evNode1208
        else
          if i < 10 then
            evNode1209
          else
            if i < 11 then
              evNode1210
            else
              evNode1211
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1212
          else
            if i < 14 then
              evNode1213
            else
              evNode1214
        else
          if i < 16 then
            evNode1215
          else
            if i < 17 then
              evNode1216
            else
              evNode1217
      else
        if i < 21 then
          if i < 19 then
            evNode1218
          else
            if i < 20 then
              evNode1219
            else
              evNode1220
        else
          if i < 23 then
            if i < 22 then
              evNode1221
            else
              evNode1222
          else
            if i < 24 then
              evNode1223
            else
              evNode1224
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1225
          else
            if i < 27 then
              evNode1226
            else
              evNode1227
        else
          if i < 29 then
            evNode1228
          else
            if i < 30 then
              evNode1229
            else
              evNode1230
      else
        if i < 34 then
          if i < 32 then
            evNode1231
          else
            if i < 33 then
              evNode1232
            else
              evNode1233
        else
          if i < 35 then
            evNode1234
          else
            if i < 36 then
              evNode1235
            else
              evNode1236
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1237
          else
            if i < 39 then
              evNode1238
            else
              evNode1239
        else
          if i < 41 then
            evNode1240
          else
            if i < 42 then
              evNode1241
            else
              evNode1242
      else
        if i < 46 then
          if i < 44 then
            evNode1243
          else
            if i < 45 then
              evNode1244
            else
              evNode1245
        else
          if i < 48 then
            if i < 47 then
              evNode1246
            else
              evNode1247
          else
            if i < 49 then
              evNode1248
            else
              evNode1249

/-- For `i < 50`, the stored values of node `1200 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG24 i`. -/
theorem evShard24_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1200 + i))
      (fun v ↦ evenKernel.profStage1 v (1200 + i)) (1200 + i) (evNodeLitG24 i) = true := by
  interval_cases i
  · exact evNode1200_check
  · exact evNode1201_check
  · exact evNode1202_check
  · exact evNode1203_check
  · exact evNode1204_check
  · exact evNode1205_check
  · exact evNode1206_check
  · exact evNode1207_check
  · exact evNode1208_check
  · exact evNode1209_check
  · exact evNode1210_check
  · exact evNode1211_check
  · exact evNode1212_check
  · exact evNode1213_check
  · exact evNode1214_check
  · exact evNode1215_check
  · exact evNode1216_check
  · exact evNode1217_check
  · exact evNode1218_check
  · exact evNode1219_check
  · exact evNode1220_check
  · exact evNode1221_check
  · exact evNode1222_check
  · exact evNode1223_check
  · exact evNode1224_check
  · exact evNode1225_check
  · exact evNode1226_check
  · exact evNode1227_check
  · exact evNode1228_check
  · exact evNode1229_check
  · exact evNode1230_check
  · exact evNode1231_check
  · exact evNode1232_check
  · exact evNode1233_check
  · exact evNode1234_check
  · exact evNode1235_check
  · exact evNode1236_check
  · exact evNode1237_check
  · exact evNode1238_check
  · exact evNode1239_check
  · exact evNode1240_check
  · exact evNode1241_check
  · exact evNode1242_check
  · exact evNode1243_check
  · exact evNode1244_check
  · exact evNode1245_check
  · exact evNode1246_check
  · exact evNode1247_check
  · exact evNode1248_check
  · exact evNode1249_check

end NavierStokes.Nonuniqueness.EvenResidual
