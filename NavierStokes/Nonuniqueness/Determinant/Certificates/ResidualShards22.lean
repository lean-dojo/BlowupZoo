/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes44
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes45
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1100 to 1149

The stored packed pairings of the node `1100 + i` (`resNodeLitG22 i`) and the checks of the nodes
1100 to 1149 (`Certificates/ResidualNodes/Nodes44` to `Nodes45`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1100 + i`. -/
def resNodeLitG22 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1100
          else
            if i < 2 then
              resNode1101
            else
              resNode1102
        else
          if i < 4 then
            resNode1103
          else
            if i < 5 then
              resNode1104
            else
              resNode1105
      else
        if i < 9 then
          if i < 7 then
            resNode1106
          else
            if i < 8 then
              resNode1107
            else
              resNode1108
        else
          if i < 10 then
            resNode1109
          else
            if i < 11 then
              resNode1110
            else
              resNode1111
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1112
          else
            if i < 14 then
              resNode1113
            else
              resNode1114
        else
          if i < 16 then
            resNode1115
          else
            if i < 17 then
              resNode1116
            else
              resNode1117
      else
        if i < 21 then
          if i < 19 then
            resNode1118
          else
            if i < 20 then
              resNode1119
            else
              resNode1120
        else
          if i < 23 then
            if i < 22 then
              resNode1121
            else
              resNode1122
          else
            if i < 24 then
              resNode1123
            else
              resNode1124
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1125
          else
            if i < 27 then
              resNode1126
            else
              resNode1127
        else
          if i < 29 then
            resNode1128
          else
            if i < 30 then
              resNode1129
            else
              resNode1130
      else
        if i < 34 then
          if i < 32 then
            resNode1131
          else
            if i < 33 then
              resNode1132
            else
              resNode1133
        else
          if i < 35 then
            resNode1134
          else
            if i < 36 then
              resNode1135
            else
              resNode1136
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1137
          else
            if i < 39 then
              resNode1138
            else
              resNode1139
        else
          if i < 41 then
            resNode1140
          else
            if i < 42 then
              resNode1141
            else
              resNode1142
      else
        if i < 46 then
          if i < 44 then
            resNode1143
          else
            if i < 45 then
              resNode1144
            else
              resNode1145
        else
          if i < 48 then
            if i < 47 then
              resNode1146
            else
              resNode1147
          else
            if i < 49 then
              resNode1148
            else
              resNode1149

/-- For `i < 50`, node `1100 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG22 i`. -/
theorem resShard22_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1100 + i))
      (fun v ↦ residualKernel.profStage1 v (1100 + i)) (1100 + i) (resNodeLitG22 i) = true := by
  interval_cases i
  · exact resNode1100_check
  · exact resNode1101_check
  · exact resNode1102_check
  · exact resNode1103_check
  · exact resNode1104_check
  · exact resNode1105_check
  · exact resNode1106_check
  · exact resNode1107_check
  · exact resNode1108_check
  · exact resNode1109_check
  · exact resNode1110_check
  · exact resNode1111_check
  · exact resNode1112_check
  · exact resNode1113_check
  · exact resNode1114_check
  · exact resNode1115_check
  · exact resNode1116_check
  · exact resNode1117_check
  · exact resNode1118_check
  · exact resNode1119_check
  · exact resNode1120_check
  · exact resNode1121_check
  · exact resNode1122_check
  · exact resNode1123_check
  · exact resNode1124_check
  · exact resNode1125_check
  · exact resNode1126_check
  · exact resNode1127_check
  · exact resNode1128_check
  · exact resNode1129_check
  · exact resNode1130_check
  · exact resNode1131_check
  · exact resNode1132_check
  · exact resNode1133_check
  · exact resNode1134_check
  · exact resNode1135_check
  · exact resNode1136_check
  · exact resNode1137_check
  · exact resNode1138_check
  · exact resNode1139_check
  · exact resNode1140_check
  · exact resNode1141_check
  · exact resNode1142_check
  · exact resNode1143_check
  · exact resNode1144_check
  · exact resNode1145_check
  · exact resNode1146_check
  · exact resNode1147_check
  · exact resNode1148_check
  · exact resNode1149_check

end NavierStokes.Nonuniqueness.Determinant
