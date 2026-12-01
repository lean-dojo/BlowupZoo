/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes50
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes51
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1250 to 1299

The stored packed pairings of the node `1250 + i` (`evNodeLitG25 i`) and the checks of the nodes
1250 to 1299 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1250 + i`. -/
def evNodeLitG25 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1250
          else
            if i < 2 then
              evNode1251
            else
              evNode1252
        else
          if i < 4 then
            evNode1253
          else
            if i < 5 then
              evNode1254
            else
              evNode1255
      else
        if i < 9 then
          if i < 7 then
            evNode1256
          else
            if i < 8 then
              evNode1257
            else
              evNode1258
        else
          if i < 10 then
            evNode1259
          else
            if i < 11 then
              evNode1260
            else
              evNode1261
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1262
          else
            if i < 14 then
              evNode1263
            else
              evNode1264
        else
          if i < 16 then
            evNode1265
          else
            if i < 17 then
              evNode1266
            else
              evNode1267
      else
        if i < 21 then
          if i < 19 then
            evNode1268
          else
            if i < 20 then
              evNode1269
            else
              evNode1270
        else
          if i < 23 then
            if i < 22 then
              evNode1271
            else
              evNode1272
          else
            if i < 24 then
              evNode1273
            else
              evNode1274
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1275
          else
            if i < 27 then
              evNode1276
            else
              evNode1277
        else
          if i < 29 then
            evNode1278
          else
            if i < 30 then
              evNode1279
            else
              evNode1280
      else
        if i < 34 then
          if i < 32 then
            evNode1281
          else
            if i < 33 then
              evNode1282
            else
              evNode1283
        else
          if i < 35 then
            evNode1284
          else
            if i < 36 then
              evNode1285
            else
              evNode1286
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1287
          else
            if i < 39 then
              evNode1288
            else
              evNode1289
        else
          if i < 41 then
            evNode1290
          else
            if i < 42 then
              evNode1291
            else
              evNode1292
      else
        if i < 46 then
          if i < 44 then
            evNode1293
          else
            if i < 45 then
              evNode1294
            else
              evNode1295
        else
          if i < 48 then
            if i < 47 then
              evNode1296
            else
              evNode1297
          else
            if i < 49 then
              evNode1298
            else
              evNode1299

/-- For `i < 50`, the stored values of node `1250 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG25 i`. -/
theorem evShard25_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1250 + i))
      (fun v ↦ evenKernel.profStage1 v (1250 + i)) (1250 + i) (evNodeLitG25 i) = true := by
  interval_cases i
  · exact evNode1250_check
  · exact evNode1251_check
  · exact evNode1252_check
  · exact evNode1253_check
  · exact evNode1254_check
  · exact evNode1255_check
  · exact evNode1256_check
  · exact evNode1257_check
  · exact evNode1258_check
  · exact evNode1259_check
  · exact evNode1260_check
  · exact evNode1261_check
  · exact evNode1262_check
  · exact evNode1263_check
  · exact evNode1264_check
  · exact evNode1265_check
  · exact evNode1266_check
  · exact evNode1267_check
  · exact evNode1268_check
  · exact evNode1269_check
  · exact evNode1270_check
  · exact evNode1271_check
  · exact evNode1272_check
  · exact evNode1273_check
  · exact evNode1274_check
  · exact evNode1275_check
  · exact evNode1276_check
  · exact evNode1277_check
  · exact evNode1278_check
  · exact evNode1279_check
  · exact evNode1280_check
  · exact evNode1281_check
  · exact evNode1282_check
  · exact evNode1283_check
  · exact evNode1284_check
  · exact evNode1285_check
  · exact evNode1286_check
  · exact evNode1287_check
  · exact evNode1288_check
  · exact evNode1289_check
  · exact evNode1290_check
  · exact evNode1291_check
  · exact evNode1292_check
  · exact evNode1293_check
  · exact evNode1294_check
  · exact evNode1295_check
  · exact evNode1296_check
  · exact evNode1297_check
  · exact evNode1298_check
  · exact evNode1299_check

end NavierStokes.Nonuniqueness.EvenResidual
