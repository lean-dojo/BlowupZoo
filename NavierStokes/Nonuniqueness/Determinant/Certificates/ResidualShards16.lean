/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes32
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes33
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 800 to 849

The stored packed pairings of the node `800 + i` (`resNodeLitG16 i`) and the checks of the nodes 800
to 849 (`Certificates/ResidualNodes/Nodes32` to `Nodes33`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `800 + i`. -/
def resNodeLitG16 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode800
          else
            if i < 2 then
              resNode801
            else
              resNode802
        else
          if i < 4 then
            resNode803
          else
            if i < 5 then
              resNode804
            else
              resNode805
      else
        if i < 9 then
          if i < 7 then
            resNode806
          else
            if i < 8 then
              resNode807
            else
              resNode808
        else
          if i < 10 then
            resNode809
          else
            if i < 11 then
              resNode810
            else
              resNode811
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode812
          else
            if i < 14 then
              resNode813
            else
              resNode814
        else
          if i < 16 then
            resNode815
          else
            if i < 17 then
              resNode816
            else
              resNode817
      else
        if i < 21 then
          if i < 19 then
            resNode818
          else
            if i < 20 then
              resNode819
            else
              resNode820
        else
          if i < 23 then
            if i < 22 then
              resNode821
            else
              resNode822
          else
            if i < 24 then
              resNode823
            else
              resNode824
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode825
          else
            if i < 27 then
              resNode826
            else
              resNode827
        else
          if i < 29 then
            resNode828
          else
            if i < 30 then
              resNode829
            else
              resNode830
      else
        if i < 34 then
          if i < 32 then
            resNode831
          else
            if i < 33 then
              resNode832
            else
              resNode833
        else
          if i < 35 then
            resNode834
          else
            if i < 36 then
              resNode835
            else
              resNode836
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode837
          else
            if i < 39 then
              resNode838
            else
              resNode839
        else
          if i < 41 then
            resNode840
          else
            if i < 42 then
              resNode841
            else
              resNode842
      else
        if i < 46 then
          if i < 44 then
            resNode843
          else
            if i < 45 then
              resNode844
            else
              resNode845
        else
          if i < 48 then
            if i < 47 then
              resNode846
            else
              resNode847
          else
            if i < 49 then
              resNode848
            else
              resNode849

/-- For `i < 50`, node `800 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG16 i`. -/
theorem resShard16_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (800 + i))
      (fun v ↦ residualKernel.profStage1 v (800 + i)) (800 + i) (resNodeLitG16 i) = true := by
  interval_cases i
  · exact resNode800_check
  · exact resNode801_check
  · exact resNode802_check
  · exact resNode803_check
  · exact resNode804_check
  · exact resNode805_check
  · exact resNode806_check
  · exact resNode807_check
  · exact resNode808_check
  · exact resNode809_check
  · exact resNode810_check
  · exact resNode811_check
  · exact resNode812_check
  · exact resNode813_check
  · exact resNode814_check
  · exact resNode815_check
  · exact resNode816_check
  · exact resNode817_check
  · exact resNode818_check
  · exact resNode819_check
  · exact resNode820_check
  · exact resNode821_check
  · exact resNode822_check
  · exact resNode823_check
  · exact resNode824_check
  · exact resNode825_check
  · exact resNode826_check
  · exact resNode827_check
  · exact resNode828_check
  · exact resNode829_check
  · exact resNode830_check
  · exact resNode831_check
  · exact resNode832_check
  · exact resNode833_check
  · exact resNode834_check
  · exact resNode835_check
  · exact resNode836_check
  · exact resNode837_check
  · exact resNode838_check
  · exact resNode839_check
  · exact resNode840_check
  · exact resNode841_check
  · exact resNode842_check
  · exact resNode843_check
  · exact resNode844_check
  · exact resNode845_check
  · exact resNode846_check
  · exact resNode847_check
  · exact resNode848_check
  · exact resNode849_check

end NavierStokes.Nonuniqueness.Determinant
