/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes58
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes59
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1450 to 1499

The stored packed pairings of the node `1450 + i` (`evNodeLitG29 i`) and the checks of the nodes
1450 to 1499 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1450 + i`. -/
def evNodeLitG29 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1450
          else
            if i < 2 then
              evNode1451
            else
              evNode1452
        else
          if i < 4 then
            evNode1453
          else
            if i < 5 then
              evNode1454
            else
              evNode1455
      else
        if i < 9 then
          if i < 7 then
            evNode1456
          else
            if i < 8 then
              evNode1457
            else
              evNode1458
        else
          if i < 10 then
            evNode1459
          else
            if i < 11 then
              evNode1460
            else
              evNode1461
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1462
          else
            if i < 14 then
              evNode1463
            else
              evNode1464
        else
          if i < 16 then
            evNode1465
          else
            if i < 17 then
              evNode1466
            else
              evNode1467
      else
        if i < 21 then
          if i < 19 then
            evNode1468
          else
            if i < 20 then
              evNode1469
            else
              evNode1470
        else
          if i < 23 then
            if i < 22 then
              evNode1471
            else
              evNode1472
          else
            if i < 24 then
              evNode1473
            else
              evNode1474
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1475
          else
            if i < 27 then
              evNode1476
            else
              evNode1477
        else
          if i < 29 then
            evNode1478
          else
            if i < 30 then
              evNode1479
            else
              evNode1480
      else
        if i < 34 then
          if i < 32 then
            evNode1481
          else
            if i < 33 then
              evNode1482
            else
              evNode1483
        else
          if i < 35 then
            evNode1484
          else
            if i < 36 then
              evNode1485
            else
              evNode1486
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1487
          else
            if i < 39 then
              evNode1488
            else
              evNode1489
        else
          if i < 41 then
            evNode1490
          else
            if i < 42 then
              evNode1491
            else
              evNode1492
      else
        if i < 46 then
          if i < 44 then
            evNode1493
          else
            if i < 45 then
              evNode1494
            else
              evNode1495
        else
          if i < 48 then
            if i < 47 then
              evNode1496
            else
              evNode1497
          else
            if i < 49 then
              evNode1498
            else
              evNode1499

/-- For `i < 50`, the stored values of node `1450 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG29 i`. -/
theorem evShard29_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1450 + i))
      (fun v ↦ evenKernel.profStage1 v (1450 + i)) (1450 + i) (evNodeLitG29 i) = true := by
  interval_cases i
  · exact evNode1450_check
  · exact evNode1451_check
  · exact evNode1452_check
  · exact evNode1453_check
  · exact evNode1454_check
  · exact evNode1455_check
  · exact evNode1456_check
  · exact evNode1457_check
  · exact evNode1458_check
  · exact evNode1459_check
  · exact evNode1460_check
  · exact evNode1461_check
  · exact evNode1462_check
  · exact evNode1463_check
  · exact evNode1464_check
  · exact evNode1465_check
  · exact evNode1466_check
  · exact evNode1467_check
  · exact evNode1468_check
  · exact evNode1469_check
  · exact evNode1470_check
  · exact evNode1471_check
  · exact evNode1472_check
  · exact evNode1473_check
  · exact evNode1474_check
  · exact evNode1475_check
  · exact evNode1476_check
  · exact evNode1477_check
  · exact evNode1478_check
  · exact evNode1479_check
  · exact evNode1480_check
  · exact evNode1481_check
  · exact evNode1482_check
  · exact evNode1483_check
  · exact evNode1484_check
  · exact evNode1485_check
  · exact evNode1486_check
  · exact evNode1487_check
  · exact evNode1488_check
  · exact evNode1489_check
  · exact evNode1490_check
  · exact evNode1491_check
  · exact evNode1492_check
  · exact evNode1493_check
  · exact evNode1494_check
  · exact evNode1495_check
  · exact evNode1496_check
  · exact evNode1497_check
  · exact evNode1498_check
  · exact evNode1499_check

end NavierStokes.Nonuniqueness.EvenResidual
