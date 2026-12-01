/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes6
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes7
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 150 to 199

The stored packed pairings of the node `150 + i` (`resNodeLitG3 i`) and the checks of the nodes 150
to 199 (`Certificates/ResidualNodes/Nodes6` to `Nodes7`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `150 + i`. -/
def resNodeLitG3 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode150
          else
            if i < 2 then
              resNode151
            else
              resNode152
        else
          if i < 4 then
            resNode153
          else
            if i < 5 then
              resNode154
            else
              resNode155
      else
        if i < 9 then
          if i < 7 then
            resNode156
          else
            if i < 8 then
              resNode157
            else
              resNode158
        else
          if i < 10 then
            resNode159
          else
            if i < 11 then
              resNode160
            else
              resNode161
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode162
          else
            if i < 14 then
              resNode163
            else
              resNode164
        else
          if i < 16 then
            resNode165
          else
            if i < 17 then
              resNode166
            else
              resNode167
      else
        if i < 21 then
          if i < 19 then
            resNode168
          else
            if i < 20 then
              resNode169
            else
              resNode170
        else
          if i < 23 then
            if i < 22 then
              resNode171
            else
              resNode172
          else
            if i < 24 then
              resNode173
            else
              resNode174
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode175
          else
            if i < 27 then
              resNode176
            else
              resNode177
        else
          if i < 29 then
            resNode178
          else
            if i < 30 then
              resNode179
            else
              resNode180
      else
        if i < 34 then
          if i < 32 then
            resNode181
          else
            if i < 33 then
              resNode182
            else
              resNode183
        else
          if i < 35 then
            resNode184
          else
            if i < 36 then
              resNode185
            else
              resNode186
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode187
          else
            if i < 39 then
              resNode188
            else
              resNode189
        else
          if i < 41 then
            resNode190
          else
            if i < 42 then
              resNode191
            else
              resNode192
      else
        if i < 46 then
          if i < 44 then
            resNode193
          else
            if i < 45 then
              resNode194
            else
              resNode195
        else
          if i < 48 then
            if i < 47 then
              resNode196
            else
              resNode197
          else
            if i < 49 then
              resNode198
            else
              resNode199

/-- For `i < 50`, node `150 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG3 i`. -/
theorem resShard3_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (150 + i))
      (fun v ↦ residualKernel.profStage1 v (150 + i)) (150 + i) (resNodeLitG3 i) = true := by
  interval_cases i
  · exact resNode150_check
  · exact resNode151_check
  · exact resNode152_check
  · exact resNode153_check
  · exact resNode154_check
  · exact resNode155_check
  · exact resNode156_check
  · exact resNode157_check
  · exact resNode158_check
  · exact resNode159_check
  · exact resNode160_check
  · exact resNode161_check
  · exact resNode162_check
  · exact resNode163_check
  · exact resNode164_check
  · exact resNode165_check
  · exact resNode166_check
  · exact resNode167_check
  · exact resNode168_check
  · exact resNode169_check
  · exact resNode170_check
  · exact resNode171_check
  · exact resNode172_check
  · exact resNode173_check
  · exact resNode174_check
  · exact resNode175_check
  · exact resNode176_check
  · exact resNode177_check
  · exact resNode178_check
  · exact resNode179_check
  · exact resNode180_check
  · exact resNode181_check
  · exact resNode182_check
  · exact resNode183_check
  · exact resNode184_check
  · exact resNode185_check
  · exact resNode186_check
  · exact resNode187_check
  · exact resNode188_check
  · exact resNode189_check
  · exact resNode190_check
  · exact resNode191_check
  · exact resNode192_check
  · exact resNode193_check
  · exact resNode194_check
  · exact resNode195_check
  · exact resNode196_check
  · exact resNode197_check
  · exact resNode198_check
  · exact resNode199_check

end NavierStokes.Nonuniqueness.Determinant
