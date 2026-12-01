/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes56
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes57
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1400 to 1449

The stored packed pairings of the node `1400 + i` (`evNodeLitG28 i`) and the checks of the nodes
1400 to 1449 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1400 + i`. -/
def evNodeLitG28 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1400
          else
            if i < 2 then
              evNode1401
            else
              evNode1402
        else
          if i < 4 then
            evNode1403
          else
            if i < 5 then
              evNode1404
            else
              evNode1405
      else
        if i < 9 then
          if i < 7 then
            evNode1406
          else
            if i < 8 then
              evNode1407
            else
              evNode1408
        else
          if i < 10 then
            evNode1409
          else
            if i < 11 then
              evNode1410
            else
              evNode1411
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1412
          else
            if i < 14 then
              evNode1413
            else
              evNode1414
        else
          if i < 16 then
            evNode1415
          else
            if i < 17 then
              evNode1416
            else
              evNode1417
      else
        if i < 21 then
          if i < 19 then
            evNode1418
          else
            if i < 20 then
              evNode1419
            else
              evNode1420
        else
          if i < 23 then
            if i < 22 then
              evNode1421
            else
              evNode1422
          else
            if i < 24 then
              evNode1423
            else
              evNode1424
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1425
          else
            if i < 27 then
              evNode1426
            else
              evNode1427
        else
          if i < 29 then
            evNode1428
          else
            if i < 30 then
              evNode1429
            else
              evNode1430
      else
        if i < 34 then
          if i < 32 then
            evNode1431
          else
            if i < 33 then
              evNode1432
            else
              evNode1433
        else
          if i < 35 then
            evNode1434
          else
            if i < 36 then
              evNode1435
            else
              evNode1436
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1437
          else
            if i < 39 then
              evNode1438
            else
              evNode1439
        else
          if i < 41 then
            evNode1440
          else
            if i < 42 then
              evNode1441
            else
              evNode1442
      else
        if i < 46 then
          if i < 44 then
            evNode1443
          else
            if i < 45 then
              evNode1444
            else
              evNode1445
        else
          if i < 48 then
            if i < 47 then
              evNode1446
            else
              evNode1447
          else
            if i < 49 then
              evNode1448
            else
              evNode1449

/-- For `i < 50`, the stored values of node `1400 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG28 i`. -/
theorem evShard28_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1400 + i))
      (fun v ↦ evenKernel.profStage1 v (1400 + i)) (1400 + i) (evNodeLitG28 i) = true := by
  interval_cases i
  · exact evNode1400_check
  · exact evNode1401_check
  · exact evNode1402_check
  · exact evNode1403_check
  · exact evNode1404_check
  · exact evNode1405_check
  · exact evNode1406_check
  · exact evNode1407_check
  · exact evNode1408_check
  · exact evNode1409_check
  · exact evNode1410_check
  · exact evNode1411_check
  · exact evNode1412_check
  · exact evNode1413_check
  · exact evNode1414_check
  · exact evNode1415_check
  · exact evNode1416_check
  · exact evNode1417_check
  · exact evNode1418_check
  · exact evNode1419_check
  · exact evNode1420_check
  · exact evNode1421_check
  · exact evNode1422_check
  · exact evNode1423_check
  · exact evNode1424_check
  · exact evNode1425_check
  · exact evNode1426_check
  · exact evNode1427_check
  · exact evNode1428_check
  · exact evNode1429_check
  · exact evNode1430_check
  · exact evNode1431_check
  · exact evNode1432_check
  · exact evNode1433_check
  · exact evNode1434_check
  · exact evNode1435_check
  · exact evNode1436_check
  · exact evNode1437_check
  · exact evNode1438_check
  · exact evNode1439_check
  · exact evNode1440_check
  · exact evNode1441_check
  · exact evNode1442_check
  · exact evNode1443_check
  · exact evNode1444_check
  · exact evNode1445_check
  · exact evNode1446_check
  · exact evNode1447_check
  · exact evNode1448_check
  · exact evNode1449_check

end NavierStokes.Nonuniqueness.EvenResidual
