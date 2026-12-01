/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes50
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes51
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1250 to 1299

The stored packed pairings of the node `1250 + i` (`resNodeLitG25 i`) and the checks of the nodes
1250 to 1299 (`Certificates/ResidualNodes/Nodes50` to `Nodes51`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1250 + i`. -/
def resNodeLitG25 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1250
          else
            if i < 2 then
              resNode1251
            else
              resNode1252
        else
          if i < 4 then
            resNode1253
          else
            if i < 5 then
              resNode1254
            else
              resNode1255
      else
        if i < 9 then
          if i < 7 then
            resNode1256
          else
            if i < 8 then
              resNode1257
            else
              resNode1258
        else
          if i < 10 then
            resNode1259
          else
            if i < 11 then
              resNode1260
            else
              resNode1261
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1262
          else
            if i < 14 then
              resNode1263
            else
              resNode1264
        else
          if i < 16 then
            resNode1265
          else
            if i < 17 then
              resNode1266
            else
              resNode1267
      else
        if i < 21 then
          if i < 19 then
            resNode1268
          else
            if i < 20 then
              resNode1269
            else
              resNode1270
        else
          if i < 23 then
            if i < 22 then
              resNode1271
            else
              resNode1272
          else
            if i < 24 then
              resNode1273
            else
              resNode1274
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1275
          else
            if i < 27 then
              resNode1276
            else
              resNode1277
        else
          if i < 29 then
            resNode1278
          else
            if i < 30 then
              resNode1279
            else
              resNode1280
      else
        if i < 34 then
          if i < 32 then
            resNode1281
          else
            if i < 33 then
              resNode1282
            else
              resNode1283
        else
          if i < 35 then
            resNode1284
          else
            if i < 36 then
              resNode1285
            else
              resNode1286
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1287
          else
            if i < 39 then
              resNode1288
            else
              resNode1289
        else
          if i < 41 then
            resNode1290
          else
            if i < 42 then
              resNode1291
            else
              resNode1292
      else
        if i < 46 then
          if i < 44 then
            resNode1293
          else
            if i < 45 then
              resNode1294
            else
              resNode1295
        else
          if i < 48 then
            if i < 47 then
              resNode1296
            else
              resNode1297
          else
            if i < 49 then
              resNode1298
            else
              resNode1299

/-- For `i < 50`, node `1250 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG25 i`. -/
theorem resShard25_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1250 + i))
      (fun v ↦ residualKernel.profStage1 v (1250 + i)) (1250 + i) (resNodeLitG25 i) = true := by
  interval_cases i
  · exact resNode1250_check
  · exact resNode1251_check
  · exact resNode1252_check
  · exact resNode1253_check
  · exact resNode1254_check
  · exact resNode1255_check
  · exact resNode1256_check
  · exact resNode1257_check
  · exact resNode1258_check
  · exact resNode1259_check
  · exact resNode1260_check
  · exact resNode1261_check
  · exact resNode1262_check
  · exact resNode1263_check
  · exact resNode1264_check
  · exact resNode1265_check
  · exact resNode1266_check
  · exact resNode1267_check
  · exact resNode1268_check
  · exact resNode1269_check
  · exact resNode1270_check
  · exact resNode1271_check
  · exact resNode1272_check
  · exact resNode1273_check
  · exact resNode1274_check
  · exact resNode1275_check
  · exact resNode1276_check
  · exact resNode1277_check
  · exact resNode1278_check
  · exact resNode1279_check
  · exact resNode1280_check
  · exact resNode1281_check
  · exact resNode1282_check
  · exact resNode1283_check
  · exact resNode1284_check
  · exact resNode1285_check
  · exact resNode1286_check
  · exact resNode1287_check
  · exact resNode1288_check
  · exact resNode1289_check
  · exact resNode1290_check
  · exact resNode1291_check
  · exact resNode1292_check
  · exact resNode1293_check
  · exact resNode1294_check
  · exact resNode1295_check
  · exact resNode1296_check
  · exact resNode1297_check
  · exact resNode1298_check
  · exact resNode1299_check

end NavierStokes.Nonuniqueness.Determinant
