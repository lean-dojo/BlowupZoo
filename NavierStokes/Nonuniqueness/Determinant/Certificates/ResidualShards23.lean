/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes46
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes47
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1150 to 1199

The stored packed pairings of the node `1150 + i` (`resNodeLitG23 i`) and the checks of the nodes
1150 to 1199 (`Certificates/ResidualNodes/Nodes46` to `Nodes47`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1150 + i`. -/
def resNodeLitG23 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode1150
          else
            if i < 2 then
              resNode1151
            else
              resNode1152
        else
          if i < 4 then
            resNode1153
          else
            if i < 5 then
              resNode1154
            else
              resNode1155
      else
        if i < 9 then
          if i < 7 then
            resNode1156
          else
            if i < 8 then
              resNode1157
            else
              resNode1158
        else
          if i < 10 then
            resNode1159
          else
            if i < 11 then
              resNode1160
            else
              resNode1161
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode1162
          else
            if i < 14 then
              resNode1163
            else
              resNode1164
        else
          if i < 16 then
            resNode1165
          else
            if i < 17 then
              resNode1166
            else
              resNode1167
      else
        if i < 21 then
          if i < 19 then
            resNode1168
          else
            if i < 20 then
              resNode1169
            else
              resNode1170
        else
          if i < 23 then
            if i < 22 then
              resNode1171
            else
              resNode1172
          else
            if i < 24 then
              resNode1173
            else
              resNode1174
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode1175
          else
            if i < 27 then
              resNode1176
            else
              resNode1177
        else
          if i < 29 then
            resNode1178
          else
            if i < 30 then
              resNode1179
            else
              resNode1180
      else
        if i < 34 then
          if i < 32 then
            resNode1181
          else
            if i < 33 then
              resNode1182
            else
              resNode1183
        else
          if i < 35 then
            resNode1184
          else
            if i < 36 then
              resNode1185
            else
              resNode1186
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode1187
          else
            if i < 39 then
              resNode1188
            else
              resNode1189
        else
          if i < 41 then
            resNode1190
          else
            if i < 42 then
              resNode1191
            else
              resNode1192
      else
        if i < 46 then
          if i < 44 then
            resNode1193
          else
            if i < 45 then
              resNode1194
            else
              resNode1195
        else
          if i < 48 then
            if i < 47 then
              resNode1196
            else
              resNode1197
          else
            if i < 49 then
              resNode1198
            else
              resNode1199

/-- For `i < 50`, node `1150 + i` satisfies the residual coefficient bounds, profile-series
guards and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG23 i`. -/
theorem resShard23_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1150 + i))
      (fun v ↦ residualKernel.profStage1 v (1150 + i)) (1150 + i) (resNodeLitG23 i) = true := by
  interval_cases i
  · exact resNode1150_check
  · exact resNode1151_check
  · exact resNode1152_check
  · exact resNode1153_check
  · exact resNode1154_check
  · exact resNode1155_check
  · exact resNode1156_check
  · exact resNode1157_check
  · exact resNode1158_check
  · exact resNode1159_check
  · exact resNode1160_check
  · exact resNode1161_check
  · exact resNode1162_check
  · exact resNode1163_check
  · exact resNode1164_check
  · exact resNode1165_check
  · exact resNode1166_check
  · exact resNode1167_check
  · exact resNode1168_check
  · exact resNode1169_check
  · exact resNode1170_check
  · exact resNode1171_check
  · exact resNode1172_check
  · exact resNode1173_check
  · exact resNode1174_check
  · exact resNode1175_check
  · exact resNode1176_check
  · exact resNode1177_check
  · exact resNode1178_check
  · exact resNode1179_check
  · exact resNode1180_check
  · exact resNode1181_check
  · exact resNode1182_check
  · exact resNode1183_check
  · exact resNode1184_check
  · exact resNode1185_check
  · exact resNode1186_check
  · exact resNode1187_check
  · exact resNode1188_check
  · exact resNode1189_check
  · exact resNode1190_check
  · exact resNode1191_check
  · exact resNode1192_check
  · exact resNode1193_check
  · exact resNode1194_check
  · exact resNode1195_check
  · exact resNode1196_check
  · exact resNode1197_check
  · exact resNode1198_check
  · exact resNode1199_check

end NavierStokes.Nonuniqueness.Determinant
