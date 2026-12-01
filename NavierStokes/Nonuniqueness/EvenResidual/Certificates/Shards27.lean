/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes54
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes55
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1350 to 1399

The stored packed pairings of the node `1350 + i` (`evNodeLitG27 i`) and the checks of the nodes
1350 to 1399 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1350 + i`. -/
def evNodeLitG27 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1350
          else
            if i < 2 then
              evNode1351
            else
              evNode1352
        else
          if i < 4 then
            evNode1353
          else
            if i < 5 then
              evNode1354
            else
              evNode1355
      else
        if i < 9 then
          if i < 7 then
            evNode1356
          else
            if i < 8 then
              evNode1357
            else
              evNode1358
        else
          if i < 10 then
            evNode1359
          else
            if i < 11 then
              evNode1360
            else
              evNode1361
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1362
          else
            if i < 14 then
              evNode1363
            else
              evNode1364
        else
          if i < 16 then
            evNode1365
          else
            if i < 17 then
              evNode1366
            else
              evNode1367
      else
        if i < 21 then
          if i < 19 then
            evNode1368
          else
            if i < 20 then
              evNode1369
            else
              evNode1370
        else
          if i < 23 then
            if i < 22 then
              evNode1371
            else
              evNode1372
          else
            if i < 24 then
              evNode1373
            else
              evNode1374
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1375
          else
            if i < 27 then
              evNode1376
            else
              evNode1377
        else
          if i < 29 then
            evNode1378
          else
            if i < 30 then
              evNode1379
            else
              evNode1380
      else
        if i < 34 then
          if i < 32 then
            evNode1381
          else
            if i < 33 then
              evNode1382
            else
              evNode1383
        else
          if i < 35 then
            evNode1384
          else
            if i < 36 then
              evNode1385
            else
              evNode1386
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1387
          else
            if i < 39 then
              evNode1388
            else
              evNode1389
        else
          if i < 41 then
            evNode1390
          else
            if i < 42 then
              evNode1391
            else
              evNode1392
      else
        if i < 46 then
          if i < 44 then
            evNode1393
          else
            if i < 45 then
              evNode1394
            else
              evNode1395
        else
          if i < 48 then
            if i < 47 then
              evNode1396
            else
              evNode1397
          else
            if i < 49 then
              evNode1398
            else
              evNode1399

/-- For `i < 50`, the stored values of node `1350 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG27 i`. -/
theorem evShard27_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1350 + i))
      (fun v ↦ evenKernel.profStage1 v (1350 + i)) (1350 + i) (evNodeLitG27 i) = true := by
  interval_cases i
  · exact evNode1350_check
  · exact evNode1351_check
  · exact evNode1352_check
  · exact evNode1353_check
  · exact evNode1354_check
  · exact evNode1355_check
  · exact evNode1356_check
  · exact evNode1357_check
  · exact evNode1358_check
  · exact evNode1359_check
  · exact evNode1360_check
  · exact evNode1361_check
  · exact evNode1362_check
  · exact evNode1363_check
  · exact evNode1364_check
  · exact evNode1365_check
  · exact evNode1366_check
  · exact evNode1367_check
  · exact evNode1368_check
  · exact evNode1369_check
  · exact evNode1370_check
  · exact evNode1371_check
  · exact evNode1372_check
  · exact evNode1373_check
  · exact evNode1374_check
  · exact evNode1375_check
  · exact evNode1376_check
  · exact evNode1377_check
  · exact evNode1378_check
  · exact evNode1379_check
  · exact evNode1380_check
  · exact evNode1381_check
  · exact evNode1382_check
  · exact evNode1383_check
  · exact evNode1384_check
  · exact evNode1385_check
  · exact evNode1386_check
  · exact evNode1387_check
  · exact evNode1388_check
  · exact evNode1389_check
  · exact evNode1390_check
  · exact evNode1391_check
  · exact evNode1392_check
  · exact evNode1393_check
  · exact evNode1394_check
  · exact evNode1395_check
  · exact evNode1396_check
  · exact evNode1397_check
  · exact evNode1398_check
  · exact evNode1399_check

end NavierStokes.Nonuniqueness.EvenResidual
