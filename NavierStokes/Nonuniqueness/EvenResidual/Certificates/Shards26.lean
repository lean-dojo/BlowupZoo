/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes52
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes53
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1300 to 1349

The stored packed pairings of the node `1300 + i` (`evNodeLitG26 i`) and the checks of the nodes
1300 to 1349 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1300 + i`. -/
def evNodeLitG26 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1300
          else
            if i < 2 then
              evNode1301
            else
              evNode1302
        else
          if i < 4 then
            evNode1303
          else
            if i < 5 then
              evNode1304
            else
              evNode1305
      else
        if i < 9 then
          if i < 7 then
            evNode1306
          else
            if i < 8 then
              evNode1307
            else
              evNode1308
        else
          if i < 10 then
            evNode1309
          else
            if i < 11 then
              evNode1310
            else
              evNode1311
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1312
          else
            if i < 14 then
              evNode1313
            else
              evNode1314
        else
          if i < 16 then
            evNode1315
          else
            if i < 17 then
              evNode1316
            else
              evNode1317
      else
        if i < 21 then
          if i < 19 then
            evNode1318
          else
            if i < 20 then
              evNode1319
            else
              evNode1320
        else
          if i < 23 then
            if i < 22 then
              evNode1321
            else
              evNode1322
          else
            if i < 24 then
              evNode1323
            else
              evNode1324
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1325
          else
            if i < 27 then
              evNode1326
            else
              evNode1327
        else
          if i < 29 then
            evNode1328
          else
            if i < 30 then
              evNode1329
            else
              evNode1330
      else
        if i < 34 then
          if i < 32 then
            evNode1331
          else
            if i < 33 then
              evNode1332
            else
              evNode1333
        else
          if i < 35 then
            evNode1334
          else
            if i < 36 then
              evNode1335
            else
              evNode1336
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1337
          else
            if i < 39 then
              evNode1338
            else
              evNode1339
        else
          if i < 41 then
            evNode1340
          else
            if i < 42 then
              evNode1341
            else
              evNode1342
      else
        if i < 46 then
          if i < 44 then
            evNode1343
          else
            if i < 45 then
              evNode1344
            else
              evNode1345
        else
          if i < 48 then
            if i < 47 then
              evNode1346
            else
              evNode1347
          else
            if i < 49 then
              evNode1348
            else
              evNode1349

/-- For `i < 50`, the stored values of node `1300 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG26 i`. -/
theorem evShard26_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1300 + i))
      (fun v ↦ evenKernel.profStage1 v (1300 + i)) (1300 + i) (evNodeLitG26 i) = true := by
  interval_cases i
  · exact evNode1300_check
  · exact evNode1301_check
  · exact evNode1302_check
  · exact evNode1303_check
  · exact evNode1304_check
  · exact evNode1305_check
  · exact evNode1306_check
  · exact evNode1307_check
  · exact evNode1308_check
  · exact evNode1309_check
  · exact evNode1310_check
  · exact evNode1311_check
  · exact evNode1312_check
  · exact evNode1313_check
  · exact evNode1314_check
  · exact evNode1315_check
  · exact evNode1316_check
  · exact evNode1317_check
  · exact evNode1318_check
  · exact evNode1319_check
  · exact evNode1320_check
  · exact evNode1321_check
  · exact evNode1322_check
  · exact evNode1323_check
  · exact evNode1324_check
  · exact evNode1325_check
  · exact evNode1326_check
  · exact evNode1327_check
  · exact evNode1328_check
  · exact evNode1329_check
  · exact evNode1330_check
  · exact evNode1331_check
  · exact evNode1332_check
  · exact evNode1333_check
  · exact evNode1334_check
  · exact evNode1335_check
  · exact evNode1336_check
  · exact evNode1337_check
  · exact evNode1338_check
  · exact evNode1339_check
  · exact evNode1340_check
  · exact evNode1341_check
  · exact evNode1342_check
  · exact evNode1343_check
  · exact evNode1344_check
  · exact evNode1345_check
  · exact evNode1346_check
  · exact evNode1347_check
  · exact evNode1348_check
  · exact evNode1349_check

end NavierStokes.Nonuniqueness.EvenResidual
