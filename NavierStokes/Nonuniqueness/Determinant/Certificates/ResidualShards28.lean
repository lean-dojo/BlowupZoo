/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes56
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes57
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1400 to 1449

The stored packed pairings of the node `1400 + i` (`resNodeLitG28 i`) and the checks of the nodes
1400 to 1449 (`Certificates/ResidualNodes/Nodes56` to `Nodes57`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1400 + i`. -/
def resNodeLitG28 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1400
          else
            if i < 2 then
              resNode1401
            else
              resNode1402
        else
          if i < 4 then
            resNode1403
          else
            if i < 5 then
              resNode1404
            else
              resNode1405
      else
        if i < 9 then
          if i < 7 then
            resNode1406
          else
            if i < 8 then
              resNode1407
            else
              resNode1408
        else
          if i < 10 then
            resNode1409
          else
            if i < 11 then
              resNode1410
            else
              resNode1411
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1412
          else
            if i < 14 then
              resNode1413
            else
              resNode1414
        else
          if i < 16 then
            resNode1415
          else
            if i < 17 then
              resNode1416
            else
              resNode1417
      else
        if i < 21 then
          if i < 19 then
            resNode1418
          else
            if i < 20 then
              resNode1419
            else
              resNode1420
        else
          if i < 23 then
            if i < 22 then
              resNode1421
            else
              resNode1422
          else
            if i < 24 then
              resNode1423
            else
              resNode1424
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1425
          else
            if i < 27 then
              resNode1426
            else
              resNode1427
        else
          if i < 29 then
            resNode1428
          else
            if i < 30 then
              resNode1429
            else
              resNode1430
      else
        if i < 34 then
          if i < 32 then
            resNode1431
          else
            if i < 33 then
              resNode1432
            else
              resNode1433
        else
          if i < 35 then
            resNode1434
          else
            if i < 36 then
              resNode1435
            else
              resNode1436
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1437
          else
            if i < 39 then
              resNode1438
            else
              resNode1439
        else
          if i < 41 then
            resNode1440
          else
            if i < 42 then
              resNode1441
            else
              resNode1442
      else
        if i < 46 then
          if i < 44 then
            resNode1443
          else
            if i < 45 then
              resNode1444
            else
              resNode1445
        else
          if i < 48 then
            if i < 47 then
              resNode1446
            else
              resNode1447
          else
            if i < 49 then
              resNode1448
            else
              resNode1449

/-- For `i < 50`, node `1400 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG28 i`. -/
theorem resShard28_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1400 + i))
      (fun v ↦ residualKernel.profStage1 v (1400 + i)) (1400 + i) (resNodeLitG28 i) = true := by
  interval_cases i
  · exact resNode1400_check
  · exact resNode1401_check
  · exact resNode1402_check
  · exact resNode1403_check
  · exact resNode1404_check
  · exact resNode1405_check
  · exact resNode1406_check
  · exact resNode1407_check
  · exact resNode1408_check
  · exact resNode1409_check
  · exact resNode1410_check
  · exact resNode1411_check
  · exact resNode1412_check
  · exact resNode1413_check
  · exact resNode1414_check
  · exact resNode1415_check
  · exact resNode1416_check
  · exact resNode1417_check
  · exact resNode1418_check
  · exact resNode1419_check
  · exact resNode1420_check
  · exact resNode1421_check
  · exact resNode1422_check
  · exact resNode1423_check
  · exact resNode1424_check
  · exact resNode1425_check
  · exact resNode1426_check
  · exact resNode1427_check
  · exact resNode1428_check
  · exact resNode1429_check
  · exact resNode1430_check
  · exact resNode1431_check
  · exact resNode1432_check
  · exact resNode1433_check
  · exact resNode1434_check
  · exact resNode1435_check
  · exact resNode1436_check
  · exact resNode1437_check
  · exact resNode1438_check
  · exact resNode1439_check
  · exact resNode1440_check
  · exact resNode1441_check
  · exact resNode1442_check
  · exact resNode1443_check
  · exact resNode1444_check
  · exact resNode1445_check
  · exact resNode1446_check
  · exact resNode1447_check
  · exact resNode1448_check
  · exact resNode1449_check

end NavierStokes.Nonuniqueness.Determinant
