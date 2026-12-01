/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes40
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes41
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1000 to 1049

The stored packed pairings of the node `1000 + i` (`resNodeLitG20 i`) and the checks of the nodes
1000 to 1049 (`Certificates/ResidualNodes/Nodes40` to `Nodes41`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1000 + i`. -/
def resNodeLitG20 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1000
          else
            if i < 2 then
              resNode1001
            else
              resNode1002
        else
          if i < 4 then
            resNode1003
          else
            if i < 5 then
              resNode1004
            else
              resNode1005
      else
        if i < 9 then
          if i < 7 then
            resNode1006
          else
            if i < 8 then
              resNode1007
            else
              resNode1008
        else
          if i < 10 then
            resNode1009
          else
            if i < 11 then
              resNode1010
            else
              resNode1011
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1012
          else
            if i < 14 then
              resNode1013
            else
              resNode1014
        else
          if i < 16 then
            resNode1015
          else
            if i < 17 then
              resNode1016
            else
              resNode1017
      else
        if i < 21 then
          if i < 19 then
            resNode1018
          else
            if i < 20 then
              resNode1019
            else
              resNode1020
        else
          if i < 23 then
            if i < 22 then
              resNode1021
            else
              resNode1022
          else
            if i < 24 then
              resNode1023
            else
              resNode1024
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1025
          else
            if i < 27 then
              resNode1026
            else
              resNode1027
        else
          if i < 29 then
            resNode1028
          else
            if i < 30 then
              resNode1029
            else
              resNode1030
      else
        if i < 34 then
          if i < 32 then
            resNode1031
          else
            if i < 33 then
              resNode1032
            else
              resNode1033
        else
          if i < 35 then
            resNode1034
          else
            if i < 36 then
              resNode1035
            else
              resNode1036
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1037
          else
            if i < 39 then
              resNode1038
            else
              resNode1039
        else
          if i < 41 then
            resNode1040
          else
            if i < 42 then
              resNode1041
            else
              resNode1042
      else
        if i < 46 then
          if i < 44 then
            resNode1043
          else
            if i < 45 then
              resNode1044
            else
              resNode1045
        else
          if i < 48 then
            if i < 47 then
              resNode1046
            else
              resNode1047
          else
            if i < 49 then
              resNode1048
            else
              resNode1049

/-- For `i < 50`, node `1000 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG20 i`. -/
theorem resShard20_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1000 + i))
      (fun v ↦ residualKernel.profStage1 v (1000 + i)) (1000 + i) (resNodeLitG20 i) = true := by
  interval_cases i
  · exact resNode1000_check
  · exact resNode1001_check
  · exact resNode1002_check
  · exact resNode1003_check
  · exact resNode1004_check
  · exact resNode1005_check
  · exact resNode1006_check
  · exact resNode1007_check
  · exact resNode1008_check
  · exact resNode1009_check
  · exact resNode1010_check
  · exact resNode1011_check
  · exact resNode1012_check
  · exact resNode1013_check
  · exact resNode1014_check
  · exact resNode1015_check
  · exact resNode1016_check
  · exact resNode1017_check
  · exact resNode1018_check
  · exact resNode1019_check
  · exact resNode1020_check
  · exact resNode1021_check
  · exact resNode1022_check
  · exact resNode1023_check
  · exact resNode1024_check
  · exact resNode1025_check
  · exact resNode1026_check
  · exact resNode1027_check
  · exact resNode1028_check
  · exact resNode1029_check
  · exact resNode1030_check
  · exact resNode1031_check
  · exact resNode1032_check
  · exact resNode1033_check
  · exact resNode1034_check
  · exact resNode1035_check
  · exact resNode1036_check
  · exact resNode1037_check
  · exact resNode1038_check
  · exact resNode1039_check
  · exact resNode1040_check
  · exact resNode1041_check
  · exact resNode1042_check
  · exact resNode1043_check
  · exact resNode1044_check
  · exact resNode1045_check
  · exact resNode1046_check
  · exact resNode1047_check
  · exact resNode1048_check
  · exact resNode1049_check

end NavierStokes.Nonuniqueness.Determinant
