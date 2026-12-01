/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes60
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes61
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1500 to 1549

The stored packed pairings of the node `1500 + i` (`evNodeLitG30 i`) and the checks of the nodes
1500 to 1549 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1500 + i`. -/
def evNodeLitG30 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1500
          else
            if i < 2 then
              evNode1501
            else
              evNode1502
        else
          if i < 4 then
            evNode1503
          else
            if i < 5 then
              evNode1504
            else
              evNode1505
      else
        if i < 9 then
          if i < 7 then
            evNode1506
          else
            if i < 8 then
              evNode1507
            else
              evNode1508
        else
          if i < 10 then
            evNode1509
          else
            if i < 11 then
              evNode1510
            else
              evNode1511
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1512
          else
            if i < 14 then
              evNode1513
            else
              evNode1514
        else
          if i < 16 then
            evNode1515
          else
            if i < 17 then
              evNode1516
            else
              evNode1517
      else
        if i < 21 then
          if i < 19 then
            evNode1518
          else
            if i < 20 then
              evNode1519
            else
              evNode1520
        else
          if i < 23 then
            if i < 22 then
              evNode1521
            else
              evNode1522
          else
            if i < 24 then
              evNode1523
            else
              evNode1524
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1525
          else
            if i < 27 then
              evNode1526
            else
              evNode1527
        else
          if i < 29 then
            evNode1528
          else
            if i < 30 then
              evNode1529
            else
              evNode1530
      else
        if i < 34 then
          if i < 32 then
            evNode1531
          else
            if i < 33 then
              evNode1532
            else
              evNode1533
        else
          if i < 35 then
            evNode1534
          else
            if i < 36 then
              evNode1535
            else
              evNode1536
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1537
          else
            if i < 39 then
              evNode1538
            else
              evNode1539
        else
          if i < 41 then
            evNode1540
          else
            if i < 42 then
              evNode1541
            else
              evNode1542
      else
        if i < 46 then
          if i < 44 then
            evNode1543
          else
            if i < 45 then
              evNode1544
            else
              evNode1545
        else
          if i < 48 then
            if i < 47 then
              evNode1546
            else
              evNode1547
          else
            if i < 49 then
              evNode1548
            else
              evNode1549

/-- For `i < 50`, the stored values of node `1500 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG30 i`. -/
theorem evShard30_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1500 + i))
      (fun v ↦ evenKernel.profStage1 v (1500 + i)) (1500 + i) (evNodeLitG30 i) = true := by
  interval_cases i
  · exact evNode1500_check
  · exact evNode1501_check
  · exact evNode1502_check
  · exact evNode1503_check
  · exact evNode1504_check
  · exact evNode1505_check
  · exact evNode1506_check
  · exact evNode1507_check
  · exact evNode1508_check
  · exact evNode1509_check
  · exact evNode1510_check
  · exact evNode1511_check
  · exact evNode1512_check
  · exact evNode1513_check
  · exact evNode1514_check
  · exact evNode1515_check
  · exact evNode1516_check
  · exact evNode1517_check
  · exact evNode1518_check
  · exact evNode1519_check
  · exact evNode1520_check
  · exact evNode1521_check
  · exact evNode1522_check
  · exact evNode1523_check
  · exact evNode1524_check
  · exact evNode1525_check
  · exact evNode1526_check
  · exact evNode1527_check
  · exact evNode1528_check
  · exact evNode1529_check
  · exact evNode1530_check
  · exact evNode1531_check
  · exact evNode1532_check
  · exact evNode1533_check
  · exact evNode1534_check
  · exact evNode1535_check
  · exact evNode1536_check
  · exact evNode1537_check
  · exact evNode1538_check
  · exact evNode1539_check
  · exact evNode1540_check
  · exact evNode1541_check
  · exact evNode1542_check
  · exact evNode1543_check
  · exact evNode1544_check
  · exact evNode1545_check
  · exact evNode1546_check
  · exact evNode1547_check
  · exact evNode1548_check
  · exact evNode1549_check

end NavierStokes.Nonuniqueness.EvenResidual
