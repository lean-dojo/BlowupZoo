/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes28
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes29
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 700 to 749

The stored packed pairings of the node `700 + i` (`evNodeLitG14 i`) and the checks of the nodes 700
to 749 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `700 + i`. -/
def evNodeLitG14 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode700
          else
            if i < 2 then
              evNode701
            else
              evNode702
        else
          if i < 4 then
            evNode703
          else
            if i < 5 then
              evNode704
            else
              evNode705
      else
        if i < 9 then
          if i < 7 then
            evNode706
          else
            if i < 8 then
              evNode707
            else
              evNode708
        else
          if i < 10 then
            evNode709
          else
            if i < 11 then
              evNode710
            else
              evNode711
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode712
          else
            if i < 14 then
              evNode713
            else
              evNode714
        else
          if i < 16 then
            evNode715
          else
            if i < 17 then
              evNode716
            else
              evNode717
      else
        if i < 21 then
          if i < 19 then
            evNode718
          else
            if i < 20 then
              evNode719
            else
              evNode720
        else
          if i < 23 then
            if i < 22 then
              evNode721
            else
              evNode722
          else
            if i < 24 then
              evNode723
            else
              evNode724
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode725
          else
            if i < 27 then
              evNode726
            else
              evNode727
        else
          if i < 29 then
            evNode728
          else
            if i < 30 then
              evNode729
            else
              evNode730
      else
        if i < 34 then
          if i < 32 then
            evNode731
          else
            if i < 33 then
              evNode732
            else
              evNode733
        else
          if i < 35 then
            evNode734
          else
            if i < 36 then
              evNode735
            else
              evNode736
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode737
          else
            if i < 39 then
              evNode738
            else
              evNode739
        else
          if i < 41 then
            evNode740
          else
            if i < 42 then
              evNode741
            else
              evNode742
      else
        if i < 46 then
          if i < 44 then
            evNode743
          else
            if i < 45 then
              evNode744
            else
              evNode745
        else
          if i < 48 then
            if i < 47 then
              evNode746
            else
              evNode747
          else
            if i < 49 then
              evNode748
            else
              evNode749

/-- For `i < 50`, the stored values of node `700 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG14 i`. -/
theorem evShard14_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (700 + i))
      (fun v ↦ evenKernel.profStage1 v (700 + i)) (700 + i) (evNodeLitG14 i) = true := by
  interval_cases i
  · exact evNode700_check
  · exact evNode701_check
  · exact evNode702_check
  · exact evNode703_check
  · exact evNode704_check
  · exact evNode705_check
  · exact evNode706_check
  · exact evNode707_check
  · exact evNode708_check
  · exact evNode709_check
  · exact evNode710_check
  · exact evNode711_check
  · exact evNode712_check
  · exact evNode713_check
  · exact evNode714_check
  · exact evNode715_check
  · exact evNode716_check
  · exact evNode717_check
  · exact evNode718_check
  · exact evNode719_check
  · exact evNode720_check
  · exact evNode721_check
  · exact evNode722_check
  · exact evNode723_check
  · exact evNode724_check
  · exact evNode725_check
  · exact evNode726_check
  · exact evNode727_check
  · exact evNode728_check
  · exact evNode729_check
  · exact evNode730_check
  · exact evNode731_check
  · exact evNode732_check
  · exact evNode733_check
  · exact evNode734_check
  · exact evNode735_check
  · exact evNode736_check
  · exact evNode737_check
  · exact evNode738_check
  · exact evNode739_check
  · exact evNode740_check
  · exact evNode741_check
  · exact evNode742_check
  · exact evNode743_check
  · exact evNode744_check
  · exact evNode745_check
  · exact evNode746_check
  · exact evNode747_check
  · exact evNode748_check
  · exact evNode749_check

end NavierStokes.Nonuniqueness.EvenResidual
