/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes36
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes37
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 900 to 949

The stored packed pairings of the node `900 + i` (`evNodeLitG18 i`) and the checks of the nodes 900
to 949 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `900 + i`. -/
def evNodeLitG18 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode900
          else
            if i < 2 then
              evNode901
            else
              evNode902
        else
          if i < 4 then
            evNode903
          else
            if i < 5 then
              evNode904
            else
              evNode905
      else
        if i < 9 then
          if i < 7 then
            evNode906
          else
            if i < 8 then
              evNode907
            else
              evNode908
        else
          if i < 10 then
            evNode909
          else
            if i < 11 then
              evNode910
            else
              evNode911
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode912
          else
            if i < 14 then
              evNode913
            else
              evNode914
        else
          if i < 16 then
            evNode915
          else
            if i < 17 then
              evNode916
            else
              evNode917
      else
        if i < 21 then
          if i < 19 then
            evNode918
          else
            if i < 20 then
              evNode919
            else
              evNode920
        else
          if i < 23 then
            if i < 22 then
              evNode921
            else
              evNode922
          else
            if i < 24 then
              evNode923
            else
              evNode924
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode925
          else
            if i < 27 then
              evNode926
            else
              evNode927
        else
          if i < 29 then
            evNode928
          else
            if i < 30 then
              evNode929
            else
              evNode930
      else
        if i < 34 then
          if i < 32 then
            evNode931
          else
            if i < 33 then
              evNode932
            else
              evNode933
        else
          if i < 35 then
            evNode934
          else
            if i < 36 then
              evNode935
            else
              evNode936
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode937
          else
            if i < 39 then
              evNode938
            else
              evNode939
        else
          if i < 41 then
            evNode940
          else
            if i < 42 then
              evNode941
            else
              evNode942
      else
        if i < 46 then
          if i < 44 then
            evNode943
          else
            if i < 45 then
              evNode944
            else
              evNode945
        else
          if i < 48 then
            if i < 47 then
              evNode946
            else
              evNode947
          else
            if i < 49 then
              evNode948
            else
              evNode949

/-- For `i < 50`, the stored values of node `900 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG18 i`. -/
theorem evShard18_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (900 + i))
      (fun v ↦ evenKernel.profStage1 v (900 + i)) (900 + i) (evNodeLitG18 i) = true := by
  interval_cases i
  · exact evNode900_check
  · exact evNode901_check
  · exact evNode902_check
  · exact evNode903_check
  · exact evNode904_check
  · exact evNode905_check
  · exact evNode906_check
  · exact evNode907_check
  · exact evNode908_check
  · exact evNode909_check
  · exact evNode910_check
  · exact evNode911_check
  · exact evNode912_check
  · exact evNode913_check
  · exact evNode914_check
  · exact evNode915_check
  · exact evNode916_check
  · exact evNode917_check
  · exact evNode918_check
  · exact evNode919_check
  · exact evNode920_check
  · exact evNode921_check
  · exact evNode922_check
  · exact evNode923_check
  · exact evNode924_check
  · exact evNode925_check
  · exact evNode926_check
  · exact evNode927_check
  · exact evNode928_check
  · exact evNode929_check
  · exact evNode930_check
  · exact evNode931_check
  · exact evNode932_check
  · exact evNode933_check
  · exact evNode934_check
  · exact evNode935_check
  · exact evNode936_check
  · exact evNode937_check
  · exact evNode938_check
  · exact evNode939_check
  · exact evNode940_check
  · exact evNode941_check
  · exact evNode942_check
  · exact evNode943_check
  · exact evNode944_check
  · exact evNode945_check
  · exact evNode946_check
  · exact evNode947_check
  · exact evNode948_check
  · exact evNode949_check

end NavierStokes.Nonuniqueness.EvenResidual
