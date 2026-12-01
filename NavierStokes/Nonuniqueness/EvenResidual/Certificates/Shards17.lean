/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes34
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes35
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 850 to 899

The stored packed pairings of the node `850 + i` (`evNodeLitG17 i`) and the checks of the nodes 850
to 899 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `850 + i`. -/
def evNodeLitG17 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode850
          else
            if i < 2 then
              evNode851
            else
              evNode852
        else
          if i < 4 then
            evNode853
          else
            if i < 5 then
              evNode854
            else
              evNode855
      else
        if i < 9 then
          if i < 7 then
            evNode856
          else
            if i < 8 then
              evNode857
            else
              evNode858
        else
          if i < 10 then
            evNode859
          else
            if i < 11 then
              evNode860
            else
              evNode861
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode862
          else
            if i < 14 then
              evNode863
            else
              evNode864
        else
          if i < 16 then
            evNode865
          else
            if i < 17 then
              evNode866
            else
              evNode867
      else
        if i < 21 then
          if i < 19 then
            evNode868
          else
            if i < 20 then
              evNode869
            else
              evNode870
        else
          if i < 23 then
            if i < 22 then
              evNode871
            else
              evNode872
          else
            if i < 24 then
              evNode873
            else
              evNode874
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode875
          else
            if i < 27 then
              evNode876
            else
              evNode877
        else
          if i < 29 then
            evNode878
          else
            if i < 30 then
              evNode879
            else
              evNode880
      else
        if i < 34 then
          if i < 32 then
            evNode881
          else
            if i < 33 then
              evNode882
            else
              evNode883
        else
          if i < 35 then
            evNode884
          else
            if i < 36 then
              evNode885
            else
              evNode886
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode887
          else
            if i < 39 then
              evNode888
            else
              evNode889
        else
          if i < 41 then
            evNode890
          else
            if i < 42 then
              evNode891
            else
              evNode892
      else
        if i < 46 then
          if i < 44 then
            evNode893
          else
            if i < 45 then
              evNode894
            else
              evNode895
        else
          if i < 48 then
            if i < 47 then
              evNode896
            else
              evNode897
          else
            if i < 49 then
              evNode898
            else
              evNode899

/-- For `i < 50`, the stored values of node `850 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG17 i`. -/
theorem evShard17_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (850 + i))
      (fun v ↦ evenKernel.profStage1 v (850 + i)) (850 + i) (evNodeLitG17 i) = true := by
  interval_cases i
  · exact evNode850_check
  · exact evNode851_check
  · exact evNode852_check
  · exact evNode853_check
  · exact evNode854_check
  · exact evNode855_check
  · exact evNode856_check
  · exact evNode857_check
  · exact evNode858_check
  · exact evNode859_check
  · exact evNode860_check
  · exact evNode861_check
  · exact evNode862_check
  · exact evNode863_check
  · exact evNode864_check
  · exact evNode865_check
  · exact evNode866_check
  · exact evNode867_check
  · exact evNode868_check
  · exact evNode869_check
  · exact evNode870_check
  · exact evNode871_check
  · exact evNode872_check
  · exact evNode873_check
  · exact evNode874_check
  · exact evNode875_check
  · exact evNode876_check
  · exact evNode877_check
  · exact evNode878_check
  · exact evNode879_check
  · exact evNode880_check
  · exact evNode881_check
  · exact evNode882_check
  · exact evNode883_check
  · exact evNode884_check
  · exact evNode885_check
  · exact evNode886_check
  · exact evNode887_check
  · exact evNode888_check
  · exact evNode889_check
  · exact evNode890_check
  · exact evNode891_check
  · exact evNode892_check
  · exact evNode893_check
  · exact evNode894_check
  · exact evNode895_check
  · exact evNode896_check
  · exact evNode897_check
  · exact evNode898_check
  · exact evNode899_check

end NavierStokes.Nonuniqueness.EvenResidual
