/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes42
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes43
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1050 to 1099

The stored packed pairings of the node `1050 + i` (`resNodeLitG21 i`) and the checks of the nodes
1050 to 1099 (`Certificates/ResidualNodes/Nodes42` to `Nodes43`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1050 + i`. -/
def resNodeLitG21 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1050
          else
            if i < 2 then
              resNode1051
            else
              resNode1052
        else
          if i < 4 then
            resNode1053
          else
            if i < 5 then
              resNode1054
            else
              resNode1055
      else
        if i < 9 then
          if i < 7 then
            resNode1056
          else
            if i < 8 then
              resNode1057
            else
              resNode1058
        else
          if i < 10 then
            resNode1059
          else
            if i < 11 then
              resNode1060
            else
              resNode1061
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1062
          else
            if i < 14 then
              resNode1063
            else
              resNode1064
        else
          if i < 16 then
            resNode1065
          else
            if i < 17 then
              resNode1066
            else
              resNode1067
      else
        if i < 21 then
          if i < 19 then
            resNode1068
          else
            if i < 20 then
              resNode1069
            else
              resNode1070
        else
          if i < 23 then
            if i < 22 then
              resNode1071
            else
              resNode1072
          else
            if i < 24 then
              resNode1073
            else
              resNode1074
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1075
          else
            if i < 27 then
              resNode1076
            else
              resNode1077
        else
          if i < 29 then
            resNode1078
          else
            if i < 30 then
              resNode1079
            else
              resNode1080
      else
        if i < 34 then
          if i < 32 then
            resNode1081
          else
            if i < 33 then
              resNode1082
            else
              resNode1083
        else
          if i < 35 then
            resNode1084
          else
            if i < 36 then
              resNode1085
            else
              resNode1086
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1087
          else
            if i < 39 then
              resNode1088
            else
              resNode1089
        else
          if i < 41 then
            resNode1090
          else
            if i < 42 then
              resNode1091
            else
              resNode1092
      else
        if i < 46 then
          if i < 44 then
            resNode1093
          else
            if i < 45 then
              resNode1094
            else
              resNode1095
        else
          if i < 48 then
            if i < 47 then
              resNode1096
            else
              resNode1097
          else
            if i < 49 then
              resNode1098
            else
              resNode1099

/-- For `i < 50`, node `1050 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG21 i`. -/
theorem resShard21_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1050 + i))
      (fun v ↦ residualKernel.profStage1 v (1050 + i)) (1050 + i) (resNodeLitG21 i) = true := by
  interval_cases i
  · exact resNode1050_check
  · exact resNode1051_check
  · exact resNode1052_check
  · exact resNode1053_check
  · exact resNode1054_check
  · exact resNode1055_check
  · exact resNode1056_check
  · exact resNode1057_check
  · exact resNode1058_check
  · exact resNode1059_check
  · exact resNode1060_check
  · exact resNode1061_check
  · exact resNode1062_check
  · exact resNode1063_check
  · exact resNode1064_check
  · exact resNode1065_check
  · exact resNode1066_check
  · exact resNode1067_check
  · exact resNode1068_check
  · exact resNode1069_check
  · exact resNode1070_check
  · exact resNode1071_check
  · exact resNode1072_check
  · exact resNode1073_check
  · exact resNode1074_check
  · exact resNode1075_check
  · exact resNode1076_check
  · exact resNode1077_check
  · exact resNode1078_check
  · exact resNode1079_check
  · exact resNode1080_check
  · exact resNode1081_check
  · exact resNode1082_check
  · exact resNode1083_check
  · exact resNode1084_check
  · exact resNode1085_check
  · exact resNode1086_check
  · exact resNode1087_check
  · exact resNode1088_check
  · exact resNode1089_check
  · exact resNode1090_check
  · exact resNode1091_check
  · exact resNode1092_check
  · exact resNode1093_check
  · exact resNode1094_check
  · exact resNode1095_check
  · exact resNode1096_check
  · exact resNode1097_check
  · exact resNode1098_check
  · exact resNode1099_check

end NavierStokes.Nonuniqueness.Determinant
