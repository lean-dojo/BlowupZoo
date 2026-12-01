/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes22
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes23
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 550 to 599

The stored packed pairings of the node `550 + i` (`resNodeLitG11 i`) and the checks of the nodes 550
to 599 (`Certificates/ResidualNodes/Nodes22` to `Nodes23`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `550 + i`. -/
def resNodeLitG11 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode550
          else
            if i < 2 then
              resNode551
            else
              resNode552
        else
          if i < 4 then
            resNode553
          else
            if i < 5 then
              resNode554
            else
              resNode555
      else
        if i < 9 then
          if i < 7 then
            resNode556
          else
            if i < 8 then
              resNode557
            else
              resNode558
        else
          if i < 10 then
            resNode559
          else
            if i < 11 then
              resNode560
            else
              resNode561
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode562
          else
            if i < 14 then
              resNode563
            else
              resNode564
        else
          if i < 16 then
            resNode565
          else
            if i < 17 then
              resNode566
            else
              resNode567
      else
        if i < 21 then
          if i < 19 then
            resNode568
          else
            if i < 20 then
              resNode569
            else
              resNode570
        else
          if i < 23 then
            if i < 22 then
              resNode571
            else
              resNode572
          else
            if i < 24 then
              resNode573
            else
              resNode574
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode575
          else
            if i < 27 then
              resNode576
            else
              resNode577
        else
          if i < 29 then
            resNode578
          else
            if i < 30 then
              resNode579
            else
              resNode580
      else
        if i < 34 then
          if i < 32 then
            resNode581
          else
            if i < 33 then
              resNode582
            else
              resNode583
        else
          if i < 35 then
            resNode584
          else
            if i < 36 then
              resNode585
            else
              resNode586
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode587
          else
            if i < 39 then
              resNode588
            else
              resNode589
        else
          if i < 41 then
            resNode590
          else
            if i < 42 then
              resNode591
            else
              resNode592
      else
        if i < 46 then
          if i < 44 then
            resNode593
          else
            if i < 45 then
              resNode594
            else
              resNode595
        else
          if i < 48 then
            if i < 47 then
              resNode596
            else
              resNode597
          else
            if i < 49 then
              resNode598
            else
              resNode599

/-- For `i < 50`, node `550 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG11 i`. -/
theorem resShard11_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (550 + i))
      (fun v ↦ residualKernel.profStage1 v (550 + i)) (550 + i) (resNodeLitG11 i) = true := by
  interval_cases i
  · exact resNode550_check
  · exact resNode551_check
  · exact resNode552_check
  · exact resNode553_check
  · exact resNode554_check
  · exact resNode555_check
  · exact resNode556_check
  · exact resNode557_check
  · exact resNode558_check
  · exact resNode559_check
  · exact resNode560_check
  · exact resNode561_check
  · exact resNode562_check
  · exact resNode563_check
  · exact resNode564_check
  · exact resNode565_check
  · exact resNode566_check
  · exact resNode567_check
  · exact resNode568_check
  · exact resNode569_check
  · exact resNode570_check
  · exact resNode571_check
  · exact resNode572_check
  · exact resNode573_check
  · exact resNode574_check
  · exact resNode575_check
  · exact resNode576_check
  · exact resNode577_check
  · exact resNode578_check
  · exact resNode579_check
  · exact resNode580_check
  · exact resNode581_check
  · exact resNode582_check
  · exact resNode583_check
  · exact resNode584_check
  · exact resNode585_check
  · exact resNode586_check
  · exact resNode587_check
  · exact resNode588_check
  · exact resNode589_check
  · exact resNode590_check
  · exact resNode591_check
  · exact resNode592_check
  · exact resNode593_check
  · exact resNode594_check
  · exact resNode595_check
  · exact resNode596_check
  · exact resNode597_check
  · exact resNode598_check
  · exact resNode599_check

end NavierStokes.Nonuniqueness.Determinant
