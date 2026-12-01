/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes28
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes29
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 700 to 749

The stored packed pairings of the node `700 + i` (`resNodeLitG14 i`) and the checks of the nodes 700
to 749 (`Certificates/ResidualNodes/Nodes28` to `Nodes29`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `700 + i`. -/
def resNodeLitG14 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode700
          else
            if i < 2 then
              resNode701
            else
              resNode702
        else
          if i < 4 then
            resNode703
          else
            if i < 5 then
              resNode704
            else
              resNode705
      else
        if i < 9 then
          if i < 7 then
            resNode706
          else
            if i < 8 then
              resNode707
            else
              resNode708
        else
          if i < 10 then
            resNode709
          else
            if i < 11 then
              resNode710
            else
              resNode711
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode712
          else
            if i < 14 then
              resNode713
            else
              resNode714
        else
          if i < 16 then
            resNode715
          else
            if i < 17 then
              resNode716
            else
              resNode717
      else
        if i < 21 then
          if i < 19 then
            resNode718
          else
            if i < 20 then
              resNode719
            else
              resNode720
        else
          if i < 23 then
            if i < 22 then
              resNode721
            else
              resNode722
          else
            if i < 24 then
              resNode723
            else
              resNode724
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode725
          else
            if i < 27 then
              resNode726
            else
              resNode727
        else
          if i < 29 then
            resNode728
          else
            if i < 30 then
              resNode729
            else
              resNode730
      else
        if i < 34 then
          if i < 32 then
            resNode731
          else
            if i < 33 then
              resNode732
            else
              resNode733
        else
          if i < 35 then
            resNode734
          else
            if i < 36 then
              resNode735
            else
              resNode736
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode737
          else
            if i < 39 then
              resNode738
            else
              resNode739
        else
          if i < 41 then
            resNode740
          else
            if i < 42 then
              resNode741
            else
              resNode742
      else
        if i < 46 then
          if i < 44 then
            resNode743
          else
            if i < 45 then
              resNode744
            else
              resNode745
        else
          if i < 48 then
            if i < 47 then
              resNode746
            else
              resNode747
          else
            if i < 49 then
              resNode748
            else
              resNode749

/-- For `i < 50`, node `700 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG14 i`. -/
theorem resShard14_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (700 + i))
      (fun v ↦ residualKernel.profStage1 v (700 + i)) (700 + i) (resNodeLitG14 i) = true := by
  interval_cases i
  · exact resNode700_check
  · exact resNode701_check
  · exact resNode702_check
  · exact resNode703_check
  · exact resNode704_check
  · exact resNode705_check
  · exact resNode706_check
  · exact resNode707_check
  · exact resNode708_check
  · exact resNode709_check
  · exact resNode710_check
  · exact resNode711_check
  · exact resNode712_check
  · exact resNode713_check
  · exact resNode714_check
  · exact resNode715_check
  · exact resNode716_check
  · exact resNode717_check
  · exact resNode718_check
  · exact resNode719_check
  · exact resNode720_check
  · exact resNode721_check
  · exact resNode722_check
  · exact resNode723_check
  · exact resNode724_check
  · exact resNode725_check
  · exact resNode726_check
  · exact resNode727_check
  · exact resNode728_check
  · exact resNode729_check
  · exact resNode730_check
  · exact resNode731_check
  · exact resNode732_check
  · exact resNode733_check
  · exact resNode734_check
  · exact resNode735_check
  · exact resNode736_check
  · exact resNode737_check
  · exact resNode738_check
  · exact resNode739_check
  · exact resNode740_check
  · exact resNode741_check
  · exact resNode742_check
  · exact resNode743_check
  · exact resNode744_check
  · exact resNode745_check
  · exact resNode746_check
  · exact resNode747_check
  · exact resNode748_check
  · exact resNode749_check

end NavierStokes.Nonuniqueness.Determinant
