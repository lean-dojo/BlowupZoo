/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes52
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes53
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1300 to 1349

The stored packed pairings of the node `1300 + i` (`resNodeLitG26 i`) and the checks of the nodes
1300 to 1349 (`Certificates/ResidualNodes/Nodes52` to `Nodes53`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1300 + i`. -/
def resNodeLitG26 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1300
          else
            if i < 2 then
              resNode1301
            else
              resNode1302
        else
          if i < 4 then
            resNode1303
          else
            if i < 5 then
              resNode1304
            else
              resNode1305
      else
        if i < 9 then
          if i < 7 then
            resNode1306
          else
            if i < 8 then
              resNode1307
            else
              resNode1308
        else
          if i < 10 then
            resNode1309
          else
            if i < 11 then
              resNode1310
            else
              resNode1311
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1312
          else
            if i < 14 then
              resNode1313
            else
              resNode1314
        else
          if i < 16 then
            resNode1315
          else
            if i < 17 then
              resNode1316
            else
              resNode1317
      else
        if i < 21 then
          if i < 19 then
            resNode1318
          else
            if i < 20 then
              resNode1319
            else
              resNode1320
        else
          if i < 23 then
            if i < 22 then
              resNode1321
            else
              resNode1322
          else
            if i < 24 then
              resNode1323
            else
              resNode1324
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1325
          else
            if i < 27 then
              resNode1326
            else
              resNode1327
        else
          if i < 29 then
            resNode1328
          else
            if i < 30 then
              resNode1329
            else
              resNode1330
      else
        if i < 34 then
          if i < 32 then
            resNode1331
          else
            if i < 33 then
              resNode1332
            else
              resNode1333
        else
          if i < 35 then
            resNode1334
          else
            if i < 36 then
              resNode1335
            else
              resNode1336
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1337
          else
            if i < 39 then
              resNode1338
            else
              resNode1339
        else
          if i < 41 then
            resNode1340
          else
            if i < 42 then
              resNode1341
            else
              resNode1342
      else
        if i < 46 then
          if i < 44 then
            resNode1343
          else
            if i < 45 then
              resNode1344
            else
              resNode1345
        else
          if i < 48 then
            if i < 47 then
              resNode1346
            else
              resNode1347
          else
            if i < 49 then
              resNode1348
            else
              resNode1349

/-- For `i < 50`, node `1300 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG26 i`. -/
theorem resShard26_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1300 + i))
      (fun v ↦ residualKernel.profStage1 v (1300 + i)) (1300 + i) (resNodeLitG26 i) = true := by
  interval_cases i
  · exact resNode1300_check
  · exact resNode1301_check
  · exact resNode1302_check
  · exact resNode1303_check
  · exact resNode1304_check
  · exact resNode1305_check
  · exact resNode1306_check
  · exact resNode1307_check
  · exact resNode1308_check
  · exact resNode1309_check
  · exact resNode1310_check
  · exact resNode1311_check
  · exact resNode1312_check
  · exact resNode1313_check
  · exact resNode1314_check
  · exact resNode1315_check
  · exact resNode1316_check
  · exact resNode1317_check
  · exact resNode1318_check
  · exact resNode1319_check
  · exact resNode1320_check
  · exact resNode1321_check
  · exact resNode1322_check
  · exact resNode1323_check
  · exact resNode1324_check
  · exact resNode1325_check
  · exact resNode1326_check
  · exact resNode1327_check
  · exact resNode1328_check
  · exact resNode1329_check
  · exact resNode1330_check
  · exact resNode1331_check
  · exact resNode1332_check
  · exact resNode1333_check
  · exact resNode1334_check
  · exact resNode1335_check
  · exact resNode1336_check
  · exact resNode1337_check
  · exact resNode1338_check
  · exact resNode1339_check
  · exact resNode1340_check
  · exact resNode1341_check
  · exact resNode1342_check
  · exact resNode1343_check
  · exact resNode1344_check
  · exact resNode1345_check
  · exact resNode1346_check
  · exact resNode1347_check
  · exact resNode1348_check
  · exact resNode1349_check

end NavierStokes.Nonuniqueness.Determinant
