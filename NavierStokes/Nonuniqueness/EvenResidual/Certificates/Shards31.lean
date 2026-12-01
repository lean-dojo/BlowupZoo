/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes62
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes63
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1550 to 1599

The stored packed pairings of the node `1550 + i` (`evNodeLitG31 i`) and the checks of the nodes
1550 to 1599 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1550 + i`. -/
def evNodeLitG31 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1550
          else
            if i < 2 then
              evNode1551
            else
              evNode1552
        else
          if i < 4 then
            evNode1553
          else
            if i < 5 then
              evNode1554
            else
              evNode1555
      else
        if i < 9 then
          if i < 7 then
            evNode1556
          else
            if i < 8 then
              evNode1557
            else
              evNode1558
        else
          if i < 10 then
            evNode1559
          else
            if i < 11 then
              evNode1560
            else
              evNode1561
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1562
          else
            if i < 14 then
              evNode1563
            else
              evNode1564
        else
          if i < 16 then
            evNode1565
          else
            if i < 17 then
              evNode1566
            else
              evNode1567
      else
        if i < 21 then
          if i < 19 then
            evNode1568
          else
            if i < 20 then
              evNode1569
            else
              evNode1570
        else
          if i < 23 then
            if i < 22 then
              evNode1571
            else
              evNode1572
          else
            if i < 24 then
              evNode1573
            else
              evNode1574
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1575
          else
            if i < 27 then
              evNode1576
            else
              evNode1577
        else
          if i < 29 then
            evNode1578
          else
            if i < 30 then
              evNode1579
            else
              evNode1580
      else
        if i < 34 then
          if i < 32 then
            evNode1581
          else
            if i < 33 then
              evNode1582
            else
              evNode1583
        else
          if i < 35 then
            evNode1584
          else
            if i < 36 then
              evNode1585
            else
              evNode1586
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1587
          else
            if i < 39 then
              evNode1588
            else
              evNode1589
        else
          if i < 41 then
            evNode1590
          else
            if i < 42 then
              evNode1591
            else
              evNode1592
      else
        if i < 46 then
          if i < 44 then
            evNode1593
          else
            if i < 45 then
              evNode1594
            else
              evNode1595
        else
          if i < 48 then
            if i < 47 then
              evNode1596
            else
              evNode1597
          else
            if i < 49 then
              evNode1598
            else
              evNode1599

/-- For `i < 50`, the stored values of node `1550 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG31 i`. -/
theorem evShard31_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1550 + i))
      (fun v ↦ evenKernel.profStage1 v (1550 + i)) (1550 + i) (evNodeLitG31 i) = true := by
  interval_cases i
  · exact evNode1550_check
  · exact evNode1551_check
  · exact evNode1552_check
  · exact evNode1553_check
  · exact evNode1554_check
  · exact evNode1555_check
  · exact evNode1556_check
  · exact evNode1557_check
  · exact evNode1558_check
  · exact evNode1559_check
  · exact evNode1560_check
  · exact evNode1561_check
  · exact evNode1562_check
  · exact evNode1563_check
  · exact evNode1564_check
  · exact evNode1565_check
  · exact evNode1566_check
  · exact evNode1567_check
  · exact evNode1568_check
  · exact evNode1569_check
  · exact evNode1570_check
  · exact evNode1571_check
  · exact evNode1572_check
  · exact evNode1573_check
  · exact evNode1574_check
  · exact evNode1575_check
  · exact evNode1576_check
  · exact evNode1577_check
  · exact evNode1578_check
  · exact evNode1579_check
  · exact evNode1580_check
  · exact evNode1581_check
  · exact evNode1582_check
  · exact evNode1583_check
  · exact evNode1584_check
  · exact evNode1585_check
  · exact evNode1586_check
  · exact evNode1587_check
  · exact evNode1588_check
  · exact evNode1589_check
  · exact evNode1590_check
  · exact evNode1591_check
  · exact evNode1592_check
  · exact evNode1593_check
  · exact evNode1594_check
  · exact evNode1595_check
  · exact evNode1596_check
  · exact evNode1597_check
  · exact evNode1598_check
  · exact evNode1599_check

end NavierStokes.Nonuniqueness.EvenResidual
