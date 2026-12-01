/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes42
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes43
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1050 to 1099

The stored packed pairings of the node `1050 + i` (`evNodeLitG21 i`) and the checks of the nodes
1050 to 1099 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1050 + i`. -/
def evNodeLitG21 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1050
          else
            if i < 2 then
              evNode1051
            else
              evNode1052
        else
          if i < 4 then
            evNode1053
          else
            if i < 5 then
              evNode1054
            else
              evNode1055
      else
        if i < 9 then
          if i < 7 then
            evNode1056
          else
            if i < 8 then
              evNode1057
            else
              evNode1058
        else
          if i < 10 then
            evNode1059
          else
            if i < 11 then
              evNode1060
            else
              evNode1061
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1062
          else
            if i < 14 then
              evNode1063
            else
              evNode1064
        else
          if i < 16 then
            evNode1065
          else
            if i < 17 then
              evNode1066
            else
              evNode1067
      else
        if i < 21 then
          if i < 19 then
            evNode1068
          else
            if i < 20 then
              evNode1069
            else
              evNode1070
        else
          if i < 23 then
            if i < 22 then
              evNode1071
            else
              evNode1072
          else
            if i < 24 then
              evNode1073
            else
              evNode1074
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1075
          else
            if i < 27 then
              evNode1076
            else
              evNode1077
        else
          if i < 29 then
            evNode1078
          else
            if i < 30 then
              evNode1079
            else
              evNode1080
      else
        if i < 34 then
          if i < 32 then
            evNode1081
          else
            if i < 33 then
              evNode1082
            else
              evNode1083
        else
          if i < 35 then
            evNode1084
          else
            if i < 36 then
              evNode1085
            else
              evNode1086
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1087
          else
            if i < 39 then
              evNode1088
            else
              evNode1089
        else
          if i < 41 then
            evNode1090
          else
            if i < 42 then
              evNode1091
            else
              evNode1092
      else
        if i < 46 then
          if i < 44 then
            evNode1093
          else
            if i < 45 then
              evNode1094
            else
              evNode1095
        else
          if i < 48 then
            if i < 47 then
              evNode1096
            else
              evNode1097
          else
            if i < 49 then
              evNode1098
            else
              evNode1099

/-- For `i < 50`, the stored values of node `1050 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG21 i`. -/
theorem evShard21_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1050 + i))
      (fun v ↦ evenKernel.profStage1 v (1050 + i)) (1050 + i) (evNodeLitG21 i) = true := by
  interval_cases i
  · exact evNode1050_check
  · exact evNode1051_check
  · exact evNode1052_check
  · exact evNode1053_check
  · exact evNode1054_check
  · exact evNode1055_check
  · exact evNode1056_check
  · exact evNode1057_check
  · exact evNode1058_check
  · exact evNode1059_check
  · exact evNode1060_check
  · exact evNode1061_check
  · exact evNode1062_check
  · exact evNode1063_check
  · exact evNode1064_check
  · exact evNode1065_check
  · exact evNode1066_check
  · exact evNode1067_check
  · exact evNode1068_check
  · exact evNode1069_check
  · exact evNode1070_check
  · exact evNode1071_check
  · exact evNode1072_check
  · exact evNode1073_check
  · exact evNode1074_check
  · exact evNode1075_check
  · exact evNode1076_check
  · exact evNode1077_check
  · exact evNode1078_check
  · exact evNode1079_check
  · exact evNode1080_check
  · exact evNode1081_check
  · exact evNode1082_check
  · exact evNode1083_check
  · exact evNode1084_check
  · exact evNode1085_check
  · exact evNode1086_check
  · exact evNode1087_check
  · exact evNode1088_check
  · exact evNode1089_check
  · exact evNode1090_check
  · exact evNode1091_check
  · exact evNode1092_check
  · exact evNode1093_check
  · exact evNode1094_check
  · exact evNode1095_check
  · exact evNode1096_check
  · exact evNode1097_check
  · exact evNode1098_check
  · exact evNode1099_check

end NavierStokes.Nonuniqueness.EvenResidual
