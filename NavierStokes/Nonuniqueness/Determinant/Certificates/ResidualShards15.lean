/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes30
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes31
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 750 to 799

The stored packed pairings of the node `750 + i` (`resNodeLitG15 i`) and the checks of the nodes 750
to 799 (`Certificates/ResidualNodes/Nodes30` to `Nodes31`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `750 + i`. -/
def resNodeLitG15 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode750
          else
            if i < 2 then
              resNode751
            else
              resNode752
        else
          if i < 4 then
            resNode753
          else
            if i < 5 then
              resNode754
            else
              resNode755
      else
        if i < 9 then
          if i < 7 then
            resNode756
          else
            if i < 8 then
              resNode757
            else
              resNode758
        else
          if i < 10 then
            resNode759
          else
            if i < 11 then
              resNode760
            else
              resNode761
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode762
          else
            if i < 14 then
              resNode763
            else
              resNode764
        else
          if i < 16 then
            resNode765
          else
            if i < 17 then
              resNode766
            else
              resNode767
      else
        if i < 21 then
          if i < 19 then
            resNode768
          else
            if i < 20 then
              resNode769
            else
              resNode770
        else
          if i < 23 then
            if i < 22 then
              resNode771
            else
              resNode772
          else
            if i < 24 then
              resNode773
            else
              resNode774
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode775
          else
            if i < 27 then
              resNode776
            else
              resNode777
        else
          if i < 29 then
            resNode778
          else
            if i < 30 then
              resNode779
            else
              resNode780
      else
        if i < 34 then
          if i < 32 then
            resNode781
          else
            if i < 33 then
              resNode782
            else
              resNode783
        else
          if i < 35 then
            resNode784
          else
            if i < 36 then
              resNode785
            else
              resNode786
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode787
          else
            if i < 39 then
              resNode788
            else
              resNode789
        else
          if i < 41 then
            resNode790
          else
            if i < 42 then
              resNode791
            else
              resNode792
      else
        if i < 46 then
          if i < 44 then
            resNode793
          else
            if i < 45 then
              resNode794
            else
              resNode795
        else
          if i < 48 then
            if i < 47 then
              resNode796
            else
              resNode797
          else
            if i < 49 then
              resNode798
            else
              resNode799

/-- For `i < 50`, node `750 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG15 i`. -/
theorem resShard15_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (750 + i))
      (fun v ↦ residualKernel.profStage1 v (750 + i)) (750 + i) (resNodeLitG15 i) = true := by
  interval_cases i
  · exact resNode750_check
  · exact resNode751_check
  · exact resNode752_check
  · exact resNode753_check
  · exact resNode754_check
  · exact resNode755_check
  · exact resNode756_check
  · exact resNode757_check
  · exact resNode758_check
  · exact resNode759_check
  · exact resNode760_check
  · exact resNode761_check
  · exact resNode762_check
  · exact resNode763_check
  · exact resNode764_check
  · exact resNode765_check
  · exact resNode766_check
  · exact resNode767_check
  · exact resNode768_check
  · exact resNode769_check
  · exact resNode770_check
  · exact resNode771_check
  · exact resNode772_check
  · exact resNode773_check
  · exact resNode774_check
  · exact resNode775_check
  · exact resNode776_check
  · exact resNode777_check
  · exact resNode778_check
  · exact resNode779_check
  · exact resNode780_check
  · exact resNode781_check
  · exact resNode782_check
  · exact resNode783_check
  · exact resNode784_check
  · exact resNode785_check
  · exact resNode786_check
  · exact resNode787_check
  · exact resNode788_check
  · exact resNode789_check
  · exact resNode790_check
  · exact resNode791_check
  · exact resNode792_check
  · exact resNode793_check
  · exact resNode794_check
  · exact resNode795_check
  · exact resNode796_check
  · exact resNode797_check
  · exact resNode798_check
  · exact resNode799_check

end NavierStokes.Nonuniqueness.Determinant
