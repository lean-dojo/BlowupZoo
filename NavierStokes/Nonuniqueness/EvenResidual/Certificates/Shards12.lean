/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes24
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes25
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 600 to 649

The stored packed pairings of the node `600 + i` (`evNodeLitG12 i`) and the checks of the nodes 600
to 649 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `600 + i`. -/
def evNodeLitG12 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode600
          else
            if i < 2 then
              evNode601
            else
              evNode602
        else
          if i < 4 then
            evNode603
          else
            if i < 5 then
              evNode604
            else
              evNode605
      else
        if i < 9 then
          if i < 7 then
            evNode606
          else
            if i < 8 then
              evNode607
            else
              evNode608
        else
          if i < 10 then
            evNode609
          else
            if i < 11 then
              evNode610
            else
              evNode611
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode612
          else
            if i < 14 then
              evNode613
            else
              evNode614
        else
          if i < 16 then
            evNode615
          else
            if i < 17 then
              evNode616
            else
              evNode617
      else
        if i < 21 then
          if i < 19 then
            evNode618
          else
            if i < 20 then
              evNode619
            else
              evNode620
        else
          if i < 23 then
            if i < 22 then
              evNode621
            else
              evNode622
          else
            if i < 24 then
              evNode623
            else
              evNode624
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode625
          else
            if i < 27 then
              evNode626
            else
              evNode627
        else
          if i < 29 then
            evNode628
          else
            if i < 30 then
              evNode629
            else
              evNode630
      else
        if i < 34 then
          if i < 32 then
            evNode631
          else
            if i < 33 then
              evNode632
            else
              evNode633
        else
          if i < 35 then
            evNode634
          else
            if i < 36 then
              evNode635
            else
              evNode636
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode637
          else
            if i < 39 then
              evNode638
            else
              evNode639
        else
          if i < 41 then
            evNode640
          else
            if i < 42 then
              evNode641
            else
              evNode642
      else
        if i < 46 then
          if i < 44 then
            evNode643
          else
            if i < 45 then
              evNode644
            else
              evNode645
        else
          if i < 48 then
            if i < 47 then
              evNode646
            else
              evNode647
          else
            if i < 49 then
              evNode648
            else
              evNode649

/-- For `i < 50`, the stored values of node `600 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG12 i`. -/
theorem evShard12_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (600 + i))
      (fun v ↦ evenKernel.profStage1 v (600 + i)) (600 + i) (evNodeLitG12 i) = true := by
  interval_cases i
  · exact evNode600_check
  · exact evNode601_check
  · exact evNode602_check
  · exact evNode603_check
  · exact evNode604_check
  · exact evNode605_check
  · exact evNode606_check
  · exact evNode607_check
  · exact evNode608_check
  · exact evNode609_check
  · exact evNode610_check
  · exact evNode611_check
  · exact evNode612_check
  · exact evNode613_check
  · exact evNode614_check
  · exact evNode615_check
  · exact evNode616_check
  · exact evNode617_check
  · exact evNode618_check
  · exact evNode619_check
  · exact evNode620_check
  · exact evNode621_check
  · exact evNode622_check
  · exact evNode623_check
  · exact evNode624_check
  · exact evNode625_check
  · exact evNode626_check
  · exact evNode627_check
  · exact evNode628_check
  · exact evNode629_check
  · exact evNode630_check
  · exact evNode631_check
  · exact evNode632_check
  · exact evNode633_check
  · exact evNode634_check
  · exact evNode635_check
  · exact evNode636_check
  · exact evNode637_check
  · exact evNode638_check
  · exact evNode639_check
  · exact evNode640_check
  · exact evNode641_check
  · exact evNode642_check
  · exact evNode643_check
  · exact evNode644_check
  · exact evNode645_check
  · exact evNode646_check
  · exact evNode647_check
  · exact evNode648_check
  · exact evNode649_check

end NavierStokes.Nonuniqueness.EvenResidual
