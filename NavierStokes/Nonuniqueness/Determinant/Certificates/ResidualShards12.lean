/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes24
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes25
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 600 to 649

The stored packed pairings of the node `600 + i` (`resNodeLitG12 i`) and the checks of the nodes 600
to 649 (`Certificates/ResidualNodes/Nodes24` to `Nodes25`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `600 + i`. -/
def resNodeLitG12 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode600
          else
            if i < 2 then
              resNode601
            else
              resNode602
        else
          if i < 4 then
            resNode603
          else
            if i < 5 then
              resNode604
            else
              resNode605
      else
        if i < 9 then
          if i < 7 then
            resNode606
          else
            if i < 8 then
              resNode607
            else
              resNode608
        else
          if i < 10 then
            resNode609
          else
            if i < 11 then
              resNode610
            else
              resNode611
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode612
          else
            if i < 14 then
              resNode613
            else
              resNode614
        else
          if i < 16 then
            resNode615
          else
            if i < 17 then
              resNode616
            else
              resNode617
      else
        if i < 21 then
          if i < 19 then
            resNode618
          else
            if i < 20 then
              resNode619
            else
              resNode620
        else
          if i < 23 then
            if i < 22 then
              resNode621
            else
              resNode622
          else
            if i < 24 then
              resNode623
            else
              resNode624
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode625
          else
            if i < 27 then
              resNode626
            else
              resNode627
        else
          if i < 29 then
            resNode628
          else
            if i < 30 then
              resNode629
            else
              resNode630
      else
        if i < 34 then
          if i < 32 then
            resNode631
          else
            if i < 33 then
              resNode632
            else
              resNode633
        else
          if i < 35 then
            resNode634
          else
            if i < 36 then
              resNode635
            else
              resNode636
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode637
          else
            if i < 39 then
              resNode638
            else
              resNode639
        else
          if i < 41 then
            resNode640
          else
            if i < 42 then
              resNode641
            else
              resNode642
      else
        if i < 46 then
          if i < 44 then
            resNode643
          else
            if i < 45 then
              resNode644
            else
              resNode645
        else
          if i < 48 then
            if i < 47 then
              resNode646
            else
              resNode647
          else
            if i < 49 then
              resNode648
            else
              resNode649

/-- For `i < 50`, node `600 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG12 i`. -/
theorem resShard12_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (600 + i))
      (fun v ↦ residualKernel.profStage1 v (600 + i)) (600 + i) (resNodeLitG12 i) = true := by
  interval_cases i
  · exact resNode600_check
  · exact resNode601_check
  · exact resNode602_check
  · exact resNode603_check
  · exact resNode604_check
  · exact resNode605_check
  · exact resNode606_check
  · exact resNode607_check
  · exact resNode608_check
  · exact resNode609_check
  · exact resNode610_check
  · exact resNode611_check
  · exact resNode612_check
  · exact resNode613_check
  · exact resNode614_check
  · exact resNode615_check
  · exact resNode616_check
  · exact resNode617_check
  · exact resNode618_check
  · exact resNode619_check
  · exact resNode620_check
  · exact resNode621_check
  · exact resNode622_check
  · exact resNode623_check
  · exact resNode624_check
  · exact resNode625_check
  · exact resNode626_check
  · exact resNode627_check
  · exact resNode628_check
  · exact resNode629_check
  · exact resNode630_check
  · exact resNode631_check
  · exact resNode632_check
  · exact resNode633_check
  · exact resNode634_check
  · exact resNode635_check
  · exact resNode636_check
  · exact resNode637_check
  · exact resNode638_check
  · exact resNode639_check
  · exact resNode640_check
  · exact resNode641_check
  · exact resNode642_check
  · exact resNode643_check
  · exact resNode644_check
  · exact resNode645_check
  · exact resNode646_check
  · exact resNode647_check
  · exact resNode648_check
  · exact resNode649_check

end NavierStokes.Nonuniqueness.Determinant
