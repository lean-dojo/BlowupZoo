/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes32
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes33
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 800 to 849

The stored packed pairings of the node `800 + i` (`evNodeLitG16 i`) and the checks of the nodes 800
to 849 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `800 + i`. -/
def evNodeLitG16 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode800
          else
            if i < 2 then
              evNode801
            else
              evNode802
        else
          if i < 4 then
            evNode803
          else
            if i < 5 then
              evNode804
            else
              evNode805
      else
        if i < 9 then
          if i < 7 then
            evNode806
          else
            if i < 8 then
              evNode807
            else
              evNode808
        else
          if i < 10 then
            evNode809
          else
            if i < 11 then
              evNode810
            else
              evNode811
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode812
          else
            if i < 14 then
              evNode813
            else
              evNode814
        else
          if i < 16 then
            evNode815
          else
            if i < 17 then
              evNode816
            else
              evNode817
      else
        if i < 21 then
          if i < 19 then
            evNode818
          else
            if i < 20 then
              evNode819
            else
              evNode820
        else
          if i < 23 then
            if i < 22 then
              evNode821
            else
              evNode822
          else
            if i < 24 then
              evNode823
            else
              evNode824
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode825
          else
            if i < 27 then
              evNode826
            else
              evNode827
        else
          if i < 29 then
            evNode828
          else
            if i < 30 then
              evNode829
            else
              evNode830
      else
        if i < 34 then
          if i < 32 then
            evNode831
          else
            if i < 33 then
              evNode832
            else
              evNode833
        else
          if i < 35 then
            evNode834
          else
            if i < 36 then
              evNode835
            else
              evNode836
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode837
          else
            if i < 39 then
              evNode838
            else
              evNode839
        else
          if i < 41 then
            evNode840
          else
            if i < 42 then
              evNode841
            else
              evNode842
      else
        if i < 46 then
          if i < 44 then
            evNode843
          else
            if i < 45 then
              evNode844
            else
              evNode845
        else
          if i < 48 then
            if i < 47 then
              evNode846
            else
              evNode847
          else
            if i < 49 then
              evNode848
            else
              evNode849

/-- For `i < 50`, the stored values of node `800 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG16 i`. -/
theorem evShard16_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (800 + i))
      (fun v ↦ evenKernel.profStage1 v (800 + i)) (800 + i) (evNodeLitG16 i) = true := by
  interval_cases i
  · exact evNode800_check
  · exact evNode801_check
  · exact evNode802_check
  · exact evNode803_check
  · exact evNode804_check
  · exact evNode805_check
  · exact evNode806_check
  · exact evNode807_check
  · exact evNode808_check
  · exact evNode809_check
  · exact evNode810_check
  · exact evNode811_check
  · exact evNode812_check
  · exact evNode813_check
  · exact evNode814_check
  · exact evNode815_check
  · exact evNode816_check
  · exact evNode817_check
  · exact evNode818_check
  · exact evNode819_check
  · exact evNode820_check
  · exact evNode821_check
  · exact evNode822_check
  · exact evNode823_check
  · exact evNode824_check
  · exact evNode825_check
  · exact evNode826_check
  · exact evNode827_check
  · exact evNode828_check
  · exact evNode829_check
  · exact evNode830_check
  · exact evNode831_check
  · exact evNode832_check
  · exact evNode833_check
  · exact evNode834_check
  · exact evNode835_check
  · exact evNode836_check
  · exact evNode837_check
  · exact evNode838_check
  · exact evNode839_check
  · exact evNode840_check
  · exact evNode841_check
  · exact evNode842_check
  · exact evNode843_check
  · exact evNode844_check
  · exact evNode845_check
  · exact evNode846_check
  · exact evNode847_check
  · exact evNode848_check
  · exact evNode849_check

end NavierStokes.Nonuniqueness.EvenResidual
