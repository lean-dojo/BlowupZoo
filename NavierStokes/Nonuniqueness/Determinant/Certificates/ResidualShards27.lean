/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes54
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes55
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1350 to 1399

The stored packed pairings of the node `1350 + i` (`resNodeLitG27 i`) and the checks of the nodes
1350 to 1399 (`Certificates/ResidualNodes/Nodes54` to `Nodes55`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1350 + i`. -/
def resNodeLitG27 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1350
          else
            if i < 2 then
              resNode1351
            else
              resNode1352
        else
          if i < 4 then
            resNode1353
          else
            if i < 5 then
              resNode1354
            else
              resNode1355
      else
        if i < 9 then
          if i < 7 then
            resNode1356
          else
            if i < 8 then
              resNode1357
            else
              resNode1358
        else
          if i < 10 then
            resNode1359
          else
            if i < 11 then
              resNode1360
            else
              resNode1361
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1362
          else
            if i < 14 then
              resNode1363
            else
              resNode1364
        else
          if i < 16 then
            resNode1365
          else
            if i < 17 then
              resNode1366
            else
              resNode1367
      else
        if i < 21 then
          if i < 19 then
            resNode1368
          else
            if i < 20 then
              resNode1369
            else
              resNode1370
        else
          if i < 23 then
            if i < 22 then
              resNode1371
            else
              resNode1372
          else
            if i < 24 then
              resNode1373
            else
              resNode1374
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1375
          else
            if i < 27 then
              resNode1376
            else
              resNode1377
        else
          if i < 29 then
            resNode1378
          else
            if i < 30 then
              resNode1379
            else
              resNode1380
      else
        if i < 34 then
          if i < 32 then
            resNode1381
          else
            if i < 33 then
              resNode1382
            else
              resNode1383
        else
          if i < 35 then
            resNode1384
          else
            if i < 36 then
              resNode1385
            else
              resNode1386
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1387
          else
            if i < 39 then
              resNode1388
            else
              resNode1389
        else
          if i < 41 then
            resNode1390
          else
            if i < 42 then
              resNode1391
            else
              resNode1392
      else
        if i < 46 then
          if i < 44 then
            resNode1393
          else
            if i < 45 then
              resNode1394
            else
              resNode1395
        else
          if i < 48 then
            if i < 47 then
              resNode1396
            else
              resNode1397
          else
            if i < 49 then
              resNode1398
            else
              resNode1399

/-- For `i < 50`, node `1350 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG27 i`. -/
theorem resShard27_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1350 + i))
      (fun v ↦ residualKernel.profStage1 v (1350 + i)) (1350 + i) (resNodeLitG27 i) = true := by
  interval_cases i
  · exact resNode1350_check
  · exact resNode1351_check
  · exact resNode1352_check
  · exact resNode1353_check
  · exact resNode1354_check
  · exact resNode1355_check
  · exact resNode1356_check
  · exact resNode1357_check
  · exact resNode1358_check
  · exact resNode1359_check
  · exact resNode1360_check
  · exact resNode1361_check
  · exact resNode1362_check
  · exact resNode1363_check
  · exact resNode1364_check
  · exact resNode1365_check
  · exact resNode1366_check
  · exact resNode1367_check
  · exact resNode1368_check
  · exact resNode1369_check
  · exact resNode1370_check
  · exact resNode1371_check
  · exact resNode1372_check
  · exact resNode1373_check
  · exact resNode1374_check
  · exact resNode1375_check
  · exact resNode1376_check
  · exact resNode1377_check
  · exact resNode1378_check
  · exact resNode1379_check
  · exact resNode1380_check
  · exact resNode1381_check
  · exact resNode1382_check
  · exact resNode1383_check
  · exact resNode1384_check
  · exact resNode1385_check
  · exact resNode1386_check
  · exact resNode1387_check
  · exact resNode1388_check
  · exact resNode1389_check
  · exact resNode1390_check
  · exact resNode1391_check
  · exact resNode1392_check
  · exact resNode1393_check
  · exact resNode1394_check
  · exact resNode1395_check
  · exact resNode1396_check
  · exact resNode1397_check
  · exact resNode1398_check
  · exact resNode1399_check

end NavierStokes.Nonuniqueness.Determinant
