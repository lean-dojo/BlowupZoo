/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes48
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes49
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1200 to 1249

The stored packed pairings of the node `1200 + i` (`resNodeLitG24 i`) and the checks of the nodes
1200 to 1249 (`Certificates/ResidualNodes/Nodes48` to `Nodes49`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1200 + i`. -/
def resNodeLitG24 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1200
          else
            if i < 2 then
              resNode1201
            else
              resNode1202
        else
          if i < 4 then
            resNode1203
          else
            if i < 5 then
              resNode1204
            else
              resNode1205
      else
        if i < 9 then
          if i < 7 then
            resNode1206
          else
            if i < 8 then
              resNode1207
            else
              resNode1208
        else
          if i < 10 then
            resNode1209
          else
            if i < 11 then
              resNode1210
            else
              resNode1211
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1212
          else
            if i < 14 then
              resNode1213
            else
              resNode1214
        else
          if i < 16 then
            resNode1215
          else
            if i < 17 then
              resNode1216
            else
              resNode1217
      else
        if i < 21 then
          if i < 19 then
            resNode1218
          else
            if i < 20 then
              resNode1219
            else
              resNode1220
        else
          if i < 23 then
            if i < 22 then
              resNode1221
            else
              resNode1222
          else
            if i < 24 then
              resNode1223
            else
              resNode1224
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1225
          else
            if i < 27 then
              resNode1226
            else
              resNode1227
        else
          if i < 29 then
            resNode1228
          else
            if i < 30 then
              resNode1229
            else
              resNode1230
      else
        if i < 34 then
          if i < 32 then
            resNode1231
          else
            if i < 33 then
              resNode1232
            else
              resNode1233
        else
          if i < 35 then
            resNode1234
          else
            if i < 36 then
              resNode1235
            else
              resNode1236
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1237
          else
            if i < 39 then
              resNode1238
            else
              resNode1239
        else
          if i < 41 then
            resNode1240
          else
            if i < 42 then
              resNode1241
            else
              resNode1242
      else
        if i < 46 then
          if i < 44 then
            resNode1243
          else
            if i < 45 then
              resNode1244
            else
              resNode1245
        else
          if i < 48 then
            if i < 47 then
              resNode1246
            else
              resNode1247
          else
            if i < 49 then
              resNode1248
            else
              resNode1249

/-- For `i < 50`, node `1200 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG24 i`. -/
theorem resShard24_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1200 + i))
      (fun v ↦ residualKernel.profStage1 v (1200 + i)) (1200 + i) (resNodeLitG24 i) = true := by
  interval_cases i
  · exact resNode1200_check
  · exact resNode1201_check
  · exact resNode1202_check
  · exact resNode1203_check
  · exact resNode1204_check
  · exact resNode1205_check
  · exact resNode1206_check
  · exact resNode1207_check
  · exact resNode1208_check
  · exact resNode1209_check
  · exact resNode1210_check
  · exact resNode1211_check
  · exact resNode1212_check
  · exact resNode1213_check
  · exact resNode1214_check
  · exact resNode1215_check
  · exact resNode1216_check
  · exact resNode1217_check
  · exact resNode1218_check
  · exact resNode1219_check
  · exact resNode1220_check
  · exact resNode1221_check
  · exact resNode1222_check
  · exact resNode1223_check
  · exact resNode1224_check
  · exact resNode1225_check
  · exact resNode1226_check
  · exact resNode1227_check
  · exact resNode1228_check
  · exact resNode1229_check
  · exact resNode1230_check
  · exact resNode1231_check
  · exact resNode1232_check
  · exact resNode1233_check
  · exact resNode1234_check
  · exact resNode1235_check
  · exact resNode1236_check
  · exact resNode1237_check
  · exact resNode1238_check
  · exact resNode1239_check
  · exact resNode1240_check
  · exact resNode1241_check
  · exact resNode1242_check
  · exact resNode1243_check
  · exact resNode1244_check
  · exact resNode1245_check
  · exact resNode1246_check
  · exact resNode1247_check
  · exact resNode1248_check
  · exact resNode1249_check

end NavierStokes.Nonuniqueness.Determinant
