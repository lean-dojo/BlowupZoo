/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes46
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes47
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1150 to 1199

The stored packed pairings of the node `1150 + i` (`evNodeLitG23 i`) and the checks of the nodes
1150 to 1199 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1150 + i`. -/
def evNodeLitG23 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode1150
          else
            if i < 2 then
              evNode1151
            else
              evNode1152
        else
          if i < 4 then
            evNode1153
          else
            if i < 5 then
              evNode1154
            else
              evNode1155
      else
        if i < 9 then
          if i < 7 then
            evNode1156
          else
            if i < 8 then
              evNode1157
            else
              evNode1158
        else
          if i < 10 then
            evNode1159
          else
            if i < 11 then
              evNode1160
            else
              evNode1161
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode1162
          else
            if i < 14 then
              evNode1163
            else
              evNode1164
        else
          if i < 16 then
            evNode1165
          else
            if i < 17 then
              evNode1166
            else
              evNode1167
      else
        if i < 21 then
          if i < 19 then
            evNode1168
          else
            if i < 20 then
              evNode1169
            else
              evNode1170
        else
          if i < 23 then
            if i < 22 then
              evNode1171
            else
              evNode1172
          else
            if i < 24 then
              evNode1173
            else
              evNode1174
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode1175
          else
            if i < 27 then
              evNode1176
            else
              evNode1177
        else
          if i < 29 then
            evNode1178
          else
            if i < 30 then
              evNode1179
            else
              evNode1180
      else
        if i < 34 then
          if i < 32 then
            evNode1181
          else
            if i < 33 then
              evNode1182
            else
              evNode1183
        else
          if i < 35 then
            evNode1184
          else
            if i < 36 then
              evNode1185
            else
              evNode1186
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode1187
          else
            if i < 39 then
              evNode1188
            else
              evNode1189
        else
          if i < 41 then
            evNode1190
          else
            if i < 42 then
              evNode1191
            else
              evNode1192
      else
        if i < 46 then
          if i < 44 then
            evNode1193
          else
            if i < 45 then
              evNode1194
            else
              evNode1195
        else
          if i < 48 then
            if i < 47 then
              evNode1196
            else
              evNode1197
          else
            if i < 49 then
              evNode1198
            else
              evNode1199

/-- For `i < 50`, the stored values of node `1150 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG23 i`. -/
theorem evShard23_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1150 + i))
      (fun v ↦ evenKernel.profStage1 v (1150 + i)) (1150 + i) (evNodeLitG23 i) = true := by
  interval_cases i
  · exact evNode1150_check
  · exact evNode1151_check
  · exact evNode1152_check
  · exact evNode1153_check
  · exact evNode1154_check
  · exact evNode1155_check
  · exact evNode1156_check
  · exact evNode1157_check
  · exact evNode1158_check
  · exact evNode1159_check
  · exact evNode1160_check
  · exact evNode1161_check
  · exact evNode1162_check
  · exact evNode1163_check
  · exact evNode1164_check
  · exact evNode1165_check
  · exact evNode1166_check
  · exact evNode1167_check
  · exact evNode1168_check
  · exact evNode1169_check
  · exact evNode1170_check
  · exact evNode1171_check
  · exact evNode1172_check
  · exact evNode1173_check
  · exact evNode1174_check
  · exact evNode1175_check
  · exact evNode1176_check
  · exact evNode1177_check
  · exact evNode1178_check
  · exact evNode1179_check
  · exact evNode1180_check
  · exact evNode1181_check
  · exact evNode1182_check
  · exact evNode1183_check
  · exact evNode1184_check
  · exact evNode1185_check
  · exact evNode1186_check
  · exact evNode1187_check
  · exact evNode1188_check
  · exact evNode1189_check
  · exact evNode1190_check
  · exact evNode1191_check
  · exact evNode1192_check
  · exact evNode1193_check
  · exact evNode1194_check
  · exact evNode1195_check
  · exact evNode1196_check
  · exact evNode1197_check
  · exact evNode1198_check
  · exact evNode1199_check

end NavierStokes.Nonuniqueness.EvenResidual
