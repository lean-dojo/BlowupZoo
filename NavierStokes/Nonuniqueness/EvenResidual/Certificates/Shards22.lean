/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes44
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes45
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1100 to 1149

The stored packed pairings of the node `1100 + i` (`evNodeLitG22 i`) and the checks of the nodes
1100 to 1149 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1100 + i`. -/
def evNodeLitG22 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1100
          else
            if i < 2 then
              evNode1101
            else
              evNode1102
        else
          if i < 4 then
            evNode1103
          else
            if i < 5 then
              evNode1104
            else
              evNode1105
      else
        if i < 9 then
          if i < 7 then
            evNode1106
          else
            if i < 8 then
              evNode1107
            else
              evNode1108
        else
          if i < 10 then
            evNode1109
          else
            if i < 11 then
              evNode1110
            else
              evNode1111
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1112
          else
            if i < 14 then
              evNode1113
            else
              evNode1114
        else
          if i < 16 then
            evNode1115
          else
            if i < 17 then
              evNode1116
            else
              evNode1117
      else
        if i < 21 then
          if i < 19 then
            evNode1118
          else
            if i < 20 then
              evNode1119
            else
              evNode1120
        else
          if i < 23 then
            if i < 22 then
              evNode1121
            else
              evNode1122
          else
            if i < 24 then
              evNode1123
            else
              evNode1124
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1125
          else
            if i < 27 then
              evNode1126
            else
              evNode1127
        else
          if i < 29 then
            evNode1128
          else
            if i < 30 then
              evNode1129
            else
              evNode1130
      else
        if i < 34 then
          if i < 32 then
            evNode1131
          else
            if i < 33 then
              evNode1132
            else
              evNode1133
        else
          if i < 35 then
            evNode1134
          else
            if i < 36 then
              evNode1135
            else
              evNode1136
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1137
          else
            if i < 39 then
              evNode1138
            else
              evNode1139
        else
          if i < 41 then
            evNode1140
          else
            if i < 42 then
              evNode1141
            else
              evNode1142
      else
        if i < 46 then
          if i < 44 then
            evNode1143
          else
            if i < 45 then
              evNode1144
            else
              evNode1145
        else
          if i < 48 then
            if i < 47 then
              evNode1146
            else
              evNode1147
          else
            if i < 49 then
              evNode1148
            else
              evNode1149

/-- For `i < 50`, the stored values of node `1100 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG22 i`. -/
theorem evShard22_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1100 + i))
      (fun v ↦ evenKernel.profStage1 v (1100 + i)) (1100 + i) (evNodeLitG22 i) = true := by
  interval_cases i
  · exact evNode1100_check
  · exact evNode1101_check
  · exact evNode1102_check
  · exact evNode1103_check
  · exact evNode1104_check
  · exact evNode1105_check
  · exact evNode1106_check
  · exact evNode1107_check
  · exact evNode1108_check
  · exact evNode1109_check
  · exact evNode1110_check
  · exact evNode1111_check
  · exact evNode1112_check
  · exact evNode1113_check
  · exact evNode1114_check
  · exact evNode1115_check
  · exact evNode1116_check
  · exact evNode1117_check
  · exact evNode1118_check
  · exact evNode1119_check
  · exact evNode1120_check
  · exact evNode1121_check
  · exact evNode1122_check
  · exact evNode1123_check
  · exact evNode1124_check
  · exact evNode1125_check
  · exact evNode1126_check
  · exact evNode1127_check
  · exact evNode1128_check
  · exact evNode1129_check
  · exact evNode1130_check
  · exact evNode1131_check
  · exact evNode1132_check
  · exact evNode1133_check
  · exact evNode1134_check
  · exact evNode1135_check
  · exact evNode1136_check
  · exact evNode1137_check
  · exact evNode1138_check
  · exact evNode1139_check
  · exact evNode1140_check
  · exact evNode1141_check
  · exact evNode1142_check
  · exact evNode1143_check
  · exact evNode1144_check
  · exact evNode1145_check
  · exact evNode1146_check
  · exact evNode1147_check
  · exact evNode1148_check
  · exact evNode1149_check

end NavierStokes.Nonuniqueness.EvenResidual
