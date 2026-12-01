/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes30
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes31
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 750 to 799

The stored packed pairings of the node `750 + i` (`evNodeLitG15 i`) and the checks of the nodes 750
to 799 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `750 + i`. -/
def evNodeLitG15 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode750
          else
            if i < 2 then
              evNode751
            else
              evNode752
        else
          if i < 4 then
            evNode753
          else
            if i < 5 then
              evNode754
            else
              evNode755
      else
        if i < 9 then
          if i < 7 then
            evNode756
          else
            if i < 8 then
              evNode757
            else
              evNode758
        else
          if i < 10 then
            evNode759
          else
            if i < 11 then
              evNode760
            else
              evNode761
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode762
          else
            if i < 14 then
              evNode763
            else
              evNode764
        else
          if i < 16 then
            evNode765
          else
            if i < 17 then
              evNode766
            else
              evNode767
      else
        if i < 21 then
          if i < 19 then
            evNode768
          else
            if i < 20 then
              evNode769
            else
              evNode770
        else
          if i < 23 then
            if i < 22 then
              evNode771
            else
              evNode772
          else
            if i < 24 then
              evNode773
            else
              evNode774
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode775
          else
            if i < 27 then
              evNode776
            else
              evNode777
        else
          if i < 29 then
            evNode778
          else
            if i < 30 then
              evNode779
            else
              evNode780
      else
        if i < 34 then
          if i < 32 then
            evNode781
          else
            if i < 33 then
              evNode782
            else
              evNode783
        else
          if i < 35 then
            evNode784
          else
            if i < 36 then
              evNode785
            else
              evNode786
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode787
          else
            if i < 39 then
              evNode788
            else
              evNode789
        else
          if i < 41 then
            evNode790
          else
            if i < 42 then
              evNode791
            else
              evNode792
      else
        if i < 46 then
          if i < 44 then
            evNode793
          else
            if i < 45 then
              evNode794
            else
              evNode795
        else
          if i < 48 then
            if i < 47 then
              evNode796
            else
              evNode797
          else
            if i < 49 then
              evNode798
            else
              evNode799

/-- For `i < 50`, the stored values of node `750 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG15 i`. -/
theorem evShard15_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (750 + i))
      (fun v ↦ evenKernel.profStage1 v (750 + i)) (750 + i) (evNodeLitG15 i) = true := by
  interval_cases i
  · exact evNode750_check
  · exact evNode751_check
  · exact evNode752_check
  · exact evNode753_check
  · exact evNode754_check
  · exact evNode755_check
  · exact evNode756_check
  · exact evNode757_check
  · exact evNode758_check
  · exact evNode759_check
  · exact evNode760_check
  · exact evNode761_check
  · exact evNode762_check
  · exact evNode763_check
  · exact evNode764_check
  · exact evNode765_check
  · exact evNode766_check
  · exact evNode767_check
  · exact evNode768_check
  · exact evNode769_check
  · exact evNode770_check
  · exact evNode771_check
  · exact evNode772_check
  · exact evNode773_check
  · exact evNode774_check
  · exact evNode775_check
  · exact evNode776_check
  · exact evNode777_check
  · exact evNode778_check
  · exact evNode779_check
  · exact evNode780_check
  · exact evNode781_check
  · exact evNode782_check
  · exact evNode783_check
  · exact evNode784_check
  · exact evNode785_check
  · exact evNode786_check
  · exact evNode787_check
  · exact evNode788_check
  · exact evNode789_check
  · exact evNode790_check
  · exact evNode791_check
  · exact evNode792_check
  · exact evNode793_check
  · exact evNode794_check
  · exact evNode795_check
  · exact evNode796_check
  · exact evNode797_check
  · exact evNode798_check
  · exact evNode799_check

end NavierStokes.Nonuniqueness.EvenResidual
