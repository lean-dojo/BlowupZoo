/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes34
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes35
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 850 to 899

The stored packed pairings of the node `850 + i` (`resNodeLitG17 i`) and the checks of the nodes 850
to 899 (`Certificates/ResidualNodes/Nodes34` to `Nodes35`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `850 + i`. -/
def resNodeLitG17 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode850
          else
            if i < 2 then
              resNode851
            else
              resNode852
        else
          if i < 4 then
            resNode853
          else
            if i < 5 then
              resNode854
            else
              resNode855
      else
        if i < 9 then
          if i < 7 then
            resNode856
          else
            if i < 8 then
              resNode857
            else
              resNode858
        else
          if i < 10 then
            resNode859
          else
            if i < 11 then
              resNode860
            else
              resNode861
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode862
          else
            if i < 14 then
              resNode863
            else
              resNode864
        else
          if i < 16 then
            resNode865
          else
            if i < 17 then
              resNode866
            else
              resNode867
      else
        if i < 21 then
          if i < 19 then
            resNode868
          else
            if i < 20 then
              resNode869
            else
              resNode870
        else
          if i < 23 then
            if i < 22 then
              resNode871
            else
              resNode872
          else
            if i < 24 then
              resNode873
            else
              resNode874
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode875
          else
            if i < 27 then
              resNode876
            else
              resNode877
        else
          if i < 29 then
            resNode878
          else
            if i < 30 then
              resNode879
            else
              resNode880
      else
        if i < 34 then
          if i < 32 then
            resNode881
          else
            if i < 33 then
              resNode882
            else
              resNode883
        else
          if i < 35 then
            resNode884
          else
            if i < 36 then
              resNode885
            else
              resNode886
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode887
          else
            if i < 39 then
              resNode888
            else
              resNode889
        else
          if i < 41 then
            resNode890
          else
            if i < 42 then
              resNode891
            else
              resNode892
      else
        if i < 46 then
          if i < 44 then
            resNode893
          else
            if i < 45 then
              resNode894
            else
              resNode895
        else
          if i < 48 then
            if i < 47 then
              resNode896
            else
              resNode897
          else
            if i < 49 then
              resNode898
            else
              resNode899

/-- For `i < 50`, node `850 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG17 i`. -/
theorem resShard17_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (850 + i))
      (fun v ↦ residualKernel.profStage1 v (850 + i)) (850 + i) (resNodeLitG17 i) = true := by
  interval_cases i
  · exact resNode850_check
  · exact resNode851_check
  · exact resNode852_check
  · exact resNode853_check
  · exact resNode854_check
  · exact resNode855_check
  · exact resNode856_check
  · exact resNode857_check
  · exact resNode858_check
  · exact resNode859_check
  · exact resNode860_check
  · exact resNode861_check
  · exact resNode862_check
  · exact resNode863_check
  · exact resNode864_check
  · exact resNode865_check
  · exact resNode866_check
  · exact resNode867_check
  · exact resNode868_check
  · exact resNode869_check
  · exact resNode870_check
  · exact resNode871_check
  · exact resNode872_check
  · exact resNode873_check
  · exact resNode874_check
  · exact resNode875_check
  · exact resNode876_check
  · exact resNode877_check
  · exact resNode878_check
  · exact resNode879_check
  · exact resNode880_check
  · exact resNode881_check
  · exact resNode882_check
  · exact resNode883_check
  · exact resNode884_check
  · exact resNode885_check
  · exact resNode886_check
  · exact resNode887_check
  · exact resNode888_check
  · exact resNode889_check
  · exact resNode890_check
  · exact resNode891_check
  · exact resNode892_check
  · exact resNode893_check
  · exact resNode894_check
  · exact resNode895_check
  · exact resNode896_check
  · exact resNode897_check
  · exact resNode898_check
  · exact resNode899_check

end NavierStokes.Nonuniqueness.Determinant
