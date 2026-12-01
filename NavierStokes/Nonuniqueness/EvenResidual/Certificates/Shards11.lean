/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes22
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes23
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 550 to 599

The stored packed pairings of the node `550 + i` (`evNodeLitG11 i`) and the checks of the nodes 550
to 599 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `550 + i`. -/
def evNodeLitG11 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode550
          else
            if i < 2 then
              evNode551
            else
              evNode552
        else
          if i < 4 then
            evNode553
          else
            if i < 5 then
              evNode554
            else
              evNode555
      else
        if i < 9 then
          if i < 7 then
            evNode556
          else
            if i < 8 then
              evNode557
            else
              evNode558
        else
          if i < 10 then
            evNode559
          else
            if i < 11 then
              evNode560
            else
              evNode561
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode562
          else
            if i < 14 then
              evNode563
            else
              evNode564
        else
          if i < 16 then
            evNode565
          else
            if i < 17 then
              evNode566
            else
              evNode567
      else
        if i < 21 then
          if i < 19 then
            evNode568
          else
            if i < 20 then
              evNode569
            else
              evNode570
        else
          if i < 23 then
            if i < 22 then
              evNode571
            else
              evNode572
          else
            if i < 24 then
              evNode573
            else
              evNode574
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode575
          else
            if i < 27 then
              evNode576
            else
              evNode577
        else
          if i < 29 then
            evNode578
          else
            if i < 30 then
              evNode579
            else
              evNode580
      else
        if i < 34 then
          if i < 32 then
            evNode581
          else
            if i < 33 then
              evNode582
            else
              evNode583
        else
          if i < 35 then
            evNode584
          else
            if i < 36 then
              evNode585
            else
              evNode586
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode587
          else
            if i < 39 then
              evNode588
            else
              evNode589
        else
          if i < 41 then
            evNode590
          else
            if i < 42 then
              evNode591
            else
              evNode592
      else
        if i < 46 then
          if i < 44 then
            evNode593
          else
            if i < 45 then
              evNode594
            else
              evNode595
        else
          if i < 48 then
            if i < 47 then
              evNode596
            else
              evNode597
          else
            if i < 49 then
              evNode598
            else
              evNode599

/-- For `i < 50`, the stored values of node `550 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG11 i`. -/
theorem evShard11_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (550 + i))
      (fun v ↦ evenKernel.profStage1 v (550 + i)) (550 + i) (evNodeLitG11 i) = true := by
  interval_cases i
  · exact evNode550_check
  · exact evNode551_check
  · exact evNode552_check
  · exact evNode553_check
  · exact evNode554_check
  · exact evNode555_check
  · exact evNode556_check
  · exact evNode557_check
  · exact evNode558_check
  · exact evNode559_check
  · exact evNode560_check
  · exact evNode561_check
  · exact evNode562_check
  · exact evNode563_check
  · exact evNode564_check
  · exact evNode565_check
  · exact evNode566_check
  · exact evNode567_check
  · exact evNode568_check
  · exact evNode569_check
  · exact evNode570_check
  · exact evNode571_check
  · exact evNode572_check
  · exact evNode573_check
  · exact evNode574_check
  · exact evNode575_check
  · exact evNode576_check
  · exact evNode577_check
  · exact evNode578_check
  · exact evNode579_check
  · exact evNode580_check
  · exact evNode581_check
  · exact evNode582_check
  · exact evNode583_check
  · exact evNode584_check
  · exact evNode585_check
  · exact evNode586_check
  · exact evNode587_check
  · exact evNode588_check
  · exact evNode589_check
  · exact evNode590_check
  · exact evNode591_check
  · exact evNode592_check
  · exact evNode593_check
  · exact evNode594_check
  · exact evNode595_check
  · exact evNode596_check
  · exact evNode597_check
  · exact evNode598_check
  · exact evNode599_check

end NavierStokes.Nonuniqueness.EvenResidual
