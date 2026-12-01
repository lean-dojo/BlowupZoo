/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes38
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes39
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 950 to 999

The stored packed pairings of the node `950 + i` (`resNodeLitG19 i`) and the checks of the nodes 950
to 999 (`Certificates/ResidualNodes/Nodes38` to `Nodes39`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `950 + i`. -/
def resNodeLitG19 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode950
          else
            if i < 2 then
              resNode951
            else
              resNode952
        else
          if i < 4 then
            resNode953
          else
            if i < 5 then
              resNode954
            else
              resNode955
      else
        if i < 9 then
          if i < 7 then
            resNode956
          else
            if i < 8 then
              resNode957
            else
              resNode958
        else
          if i < 10 then
            resNode959
          else
            if i < 11 then
              resNode960
            else
              resNode961
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode962
          else
            if i < 14 then
              resNode963
            else
              resNode964
        else
          if i < 16 then
            resNode965
          else
            if i < 17 then
              resNode966
            else
              resNode967
      else
        if i < 21 then
          if i < 19 then
            resNode968
          else
            if i < 20 then
              resNode969
            else
              resNode970
        else
          if i < 23 then
            if i < 22 then
              resNode971
            else
              resNode972
          else
            if i < 24 then
              resNode973
            else
              resNode974
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode975
          else
            if i < 27 then
              resNode976
            else
              resNode977
        else
          if i < 29 then
            resNode978
          else
            if i < 30 then
              resNode979
            else
              resNode980
      else
        if i < 34 then
          if i < 32 then
            resNode981
          else
            if i < 33 then
              resNode982
            else
              resNode983
        else
          if i < 35 then
            resNode984
          else
            if i < 36 then
              resNode985
            else
              resNode986
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode987
          else
            if i < 39 then
              resNode988
            else
              resNode989
        else
          if i < 41 then
            resNode990
          else
            if i < 42 then
              resNode991
            else
              resNode992
      else
        if i < 46 then
          if i < 44 then
            resNode993
          else
            if i < 45 then
              resNode994
            else
              resNode995
        else
          if i < 48 then
            if i < 47 then
              resNode996
            else
              resNode997
          else
            if i < 49 then
              resNode998
            else
              resNode999

/-- For `i < 50`, node `950 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG19 i`. -/
theorem resShard19_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (950 + i))
      (fun v ↦ residualKernel.profStage1 v (950 + i)) (950 + i) (resNodeLitG19 i) = true := by
  interval_cases i
  · exact resNode950_check
  · exact resNode951_check
  · exact resNode952_check
  · exact resNode953_check
  · exact resNode954_check
  · exact resNode955_check
  · exact resNode956_check
  · exact resNode957_check
  · exact resNode958_check
  · exact resNode959_check
  · exact resNode960_check
  · exact resNode961_check
  · exact resNode962_check
  · exact resNode963_check
  · exact resNode964_check
  · exact resNode965_check
  · exact resNode966_check
  · exact resNode967_check
  · exact resNode968_check
  · exact resNode969_check
  · exact resNode970_check
  · exact resNode971_check
  · exact resNode972_check
  · exact resNode973_check
  · exact resNode974_check
  · exact resNode975_check
  · exact resNode976_check
  · exact resNode977_check
  · exact resNode978_check
  · exact resNode979_check
  · exact resNode980_check
  · exact resNode981_check
  · exact resNode982_check
  · exact resNode983_check
  · exact resNode984_check
  · exact resNode985_check
  · exact resNode986_check
  · exact resNode987_check
  · exact resNode988_check
  · exact resNode989_check
  · exact resNode990_check
  · exact resNode991_check
  · exact resNode992_check
  · exact resNode993_check
  · exact resNode994_check
  · exact resNode995_check
  · exact resNode996_check
  · exact resNode997_check
  · exact resNode998_check
  · exact resNode999_check

end NavierStokes.Nonuniqueness.Determinant
