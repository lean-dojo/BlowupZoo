/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes36
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes37
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 900 to 949

The stored packed pairings of the node `900 + i` (`resNodeLitG18 i`) and the checks of the nodes 900
to 949 (`Certificates/ResidualNodes/Nodes36` to `Nodes37`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `900 + i`. -/
def resNodeLitG18 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode900
          else
            if i < 2 then
              resNode901
            else
              resNode902
        else
          if i < 4 then
            resNode903
          else
            if i < 5 then
              resNode904
            else
              resNode905
      else
        if i < 9 then
          if i < 7 then
            resNode906
          else
            if i < 8 then
              resNode907
            else
              resNode908
        else
          if i < 10 then
            resNode909
          else
            if i < 11 then
              resNode910
            else
              resNode911
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode912
          else
            if i < 14 then
              resNode913
            else
              resNode914
        else
          if i < 16 then
            resNode915
          else
            if i < 17 then
              resNode916
            else
              resNode917
      else
        if i < 21 then
          if i < 19 then
            resNode918
          else
            if i < 20 then
              resNode919
            else
              resNode920
        else
          if i < 23 then
            if i < 22 then
              resNode921
            else
              resNode922
          else
            if i < 24 then
              resNode923
            else
              resNode924
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode925
          else
            if i < 27 then
              resNode926
            else
              resNode927
        else
          if i < 29 then
            resNode928
          else
            if i < 30 then
              resNode929
            else
              resNode930
      else
        if i < 34 then
          if i < 32 then
            resNode931
          else
            if i < 33 then
              resNode932
            else
              resNode933
        else
          if i < 35 then
            resNode934
          else
            if i < 36 then
              resNode935
            else
              resNode936
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode937
          else
            if i < 39 then
              resNode938
            else
              resNode939
        else
          if i < 41 then
            resNode940
          else
            if i < 42 then
              resNode941
            else
              resNode942
      else
        if i < 46 then
          if i < 44 then
            resNode943
          else
            if i < 45 then
              resNode944
            else
              resNode945
        else
          if i < 48 then
            if i < 47 then
              resNode946
            else
              resNode947
          else
            if i < 49 then
              resNode948
            else
              resNode949

/-- For `i < 50`, node `900 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG18 i`. -/
theorem resShard18_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (900 + i))
      (fun v ↦ residualKernel.profStage1 v (900 + i)) (900 + i) (resNodeLitG18 i) = true := by
  interval_cases i
  · exact resNode900_check
  · exact resNode901_check
  · exact resNode902_check
  · exact resNode903_check
  · exact resNode904_check
  · exact resNode905_check
  · exact resNode906_check
  · exact resNode907_check
  · exact resNode908_check
  · exact resNode909_check
  · exact resNode910_check
  · exact resNode911_check
  · exact resNode912_check
  · exact resNode913_check
  · exact resNode914_check
  · exact resNode915_check
  · exact resNode916_check
  · exact resNode917_check
  · exact resNode918_check
  · exact resNode919_check
  · exact resNode920_check
  · exact resNode921_check
  · exact resNode922_check
  · exact resNode923_check
  · exact resNode924_check
  · exact resNode925_check
  · exact resNode926_check
  · exact resNode927_check
  · exact resNode928_check
  · exact resNode929_check
  · exact resNode930_check
  · exact resNode931_check
  · exact resNode932_check
  · exact resNode933_check
  · exact resNode934_check
  · exact resNode935_check
  · exact resNode936_check
  · exact resNode937_check
  · exact resNode938_check
  · exact resNode939_check
  · exact resNode940_check
  · exact resNode941_check
  · exact resNode942_check
  · exact resNode943_check
  · exact resNode944_check
  · exact resNode945_check
  · exact resNode946_check
  · exact resNode947_check
  · exact resNode948_check
  · exact resNode949_check

end NavierStokes.Nonuniqueness.Determinant
