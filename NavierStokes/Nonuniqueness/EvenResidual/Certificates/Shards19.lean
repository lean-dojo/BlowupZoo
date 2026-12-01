/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes38
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes39
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 950 to 999

The stored packed pairings of the node `950 + i` (`evNodeLitG19 i`) and the checks of the nodes 950
to 999 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `950 + i`. -/
def evNodeLitG19 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode950
          else
            if i < 2 then
              evNode951
            else
              evNode952
        else
          if i < 4 then
            evNode953
          else
            if i < 5 then
              evNode954
            else
              evNode955
      else
        if i < 9 then
          if i < 7 then
            evNode956
          else
            if i < 8 then
              evNode957
            else
              evNode958
        else
          if i < 10 then
            evNode959
          else
            if i < 11 then
              evNode960
            else
              evNode961
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode962
          else
            if i < 14 then
              evNode963
            else
              evNode964
        else
          if i < 16 then
            evNode965
          else
            if i < 17 then
              evNode966
            else
              evNode967
      else
        if i < 21 then
          if i < 19 then
            evNode968
          else
            if i < 20 then
              evNode969
            else
              evNode970
        else
          if i < 23 then
            if i < 22 then
              evNode971
            else
              evNode972
          else
            if i < 24 then
              evNode973
            else
              evNode974
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode975
          else
            if i < 27 then
              evNode976
            else
              evNode977
        else
          if i < 29 then
            evNode978
          else
            if i < 30 then
              evNode979
            else
              evNode980
      else
        if i < 34 then
          if i < 32 then
            evNode981
          else
            if i < 33 then
              evNode982
            else
              evNode983
        else
          if i < 35 then
            evNode984
          else
            if i < 36 then
              evNode985
            else
              evNode986
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode987
          else
            if i < 39 then
              evNode988
            else
              evNode989
        else
          if i < 41 then
            evNode990
          else
            if i < 42 then
              evNode991
            else
              evNode992
      else
        if i < 46 then
          if i < 44 then
            evNode993
          else
            if i < 45 then
              evNode994
            else
              evNode995
        else
          if i < 48 then
            if i < 47 then
              evNode996
            else
              evNode997
          else
            if i < 49 then
              evNode998
            else
              evNode999

/-- For `i < 50`, the stored values of node `950 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG19 i`. -/
theorem evShard19_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (950 + i))
      (fun v ↦ evenKernel.profStage1 v (950 + i)) (950 + i) (evNodeLitG19 i) = true := by
  interval_cases i
  · exact evNode950_check
  · exact evNode951_check
  · exact evNode952_check
  · exact evNode953_check
  · exact evNode954_check
  · exact evNode955_check
  · exact evNode956_check
  · exact evNode957_check
  · exact evNode958_check
  · exact evNode959_check
  · exact evNode960_check
  · exact evNode961_check
  · exact evNode962_check
  · exact evNode963_check
  · exact evNode964_check
  · exact evNode965_check
  · exact evNode966_check
  · exact evNode967_check
  · exact evNode968_check
  · exact evNode969_check
  · exact evNode970_check
  · exact evNode971_check
  · exact evNode972_check
  · exact evNode973_check
  · exact evNode974_check
  · exact evNode975_check
  · exact evNode976_check
  · exact evNode977_check
  · exact evNode978_check
  · exact evNode979_check
  · exact evNode980_check
  · exact evNode981_check
  · exact evNode982_check
  · exact evNode983_check
  · exact evNode984_check
  · exact evNode985_check
  · exact evNode986_check
  · exact evNode987_check
  · exact evNode988_check
  · exact evNode989_check
  · exact evNode990_check
  · exact evNode991_check
  · exact evNode992_check
  · exact evNode993_check
  · exact evNode994_check
  · exact evNode995_check
  · exact evNode996_check
  · exact evNode997_check
  · exact evNode998_check
  · exact evNode999_check

end NavierStokes.Nonuniqueness.EvenResidual
