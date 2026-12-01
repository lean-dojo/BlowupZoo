/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes6
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes7
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 150 to 199

The stored packed pairings of the node `150 + i` (`evNodeLitG3 i`) and the checks of the nodes 150
to 199 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `150 + i`. -/
def evNodeLitG3 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode150
          else
            if i < 2 then
              evNode151
            else
              evNode152
        else
          if i < 4 then
            evNode153
          else
            if i < 5 then
              evNode154
            else
              evNode155
      else
        if i < 9 then
          if i < 7 then
            evNode156
          else
            if i < 8 then
              evNode157
            else
              evNode158
        else
          if i < 10 then
            evNode159
          else
            if i < 11 then
              evNode160
            else
              evNode161
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode162
          else
            if i < 14 then
              evNode163
            else
              evNode164
        else
          if i < 16 then
            evNode165
          else
            if i < 17 then
              evNode166
            else
              evNode167
      else
        if i < 21 then
          if i < 19 then
            evNode168
          else
            if i < 20 then
              evNode169
            else
              evNode170
        else
          if i < 23 then
            if i < 22 then
              evNode171
            else
              evNode172
          else
            if i < 24 then
              evNode173
            else
              evNode174
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode175
          else
            if i < 27 then
              evNode176
            else
              evNode177
        else
          if i < 29 then
            evNode178
          else
            if i < 30 then
              evNode179
            else
              evNode180
      else
        if i < 34 then
          if i < 32 then
            evNode181
          else
            if i < 33 then
              evNode182
            else
              evNode183
        else
          if i < 35 then
            evNode184
          else
            if i < 36 then
              evNode185
            else
              evNode186
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode187
          else
            if i < 39 then
              evNode188
            else
              evNode189
        else
          if i < 41 then
            evNode190
          else
            if i < 42 then
              evNode191
            else
              evNode192
      else
        if i < 46 then
          if i < 44 then
            evNode193
          else
            if i < 45 then
              evNode194
            else
              evNode195
        else
          if i < 48 then
            if i < 47 then
              evNode196
            else
              evNode197
          else
            if i < 49 then
              evNode198
            else
              evNode199

/-- For `i < 50`, the stored values of node `150 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG3 i`. -/
theorem evShard3_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (150 + i))
      (fun v ↦ evenKernel.profStage1 v (150 + i)) (150 + i) (evNodeLitG3 i) = true := by
  interval_cases i
  · exact evNode150_check
  · exact evNode151_check
  · exact evNode152_check
  · exact evNode153_check
  · exact evNode154_check
  · exact evNode155_check
  · exact evNode156_check
  · exact evNode157_check
  · exact evNode158_check
  · exact evNode159_check
  · exact evNode160_check
  · exact evNode161_check
  · exact evNode162_check
  · exact evNode163_check
  · exact evNode164_check
  · exact evNode165_check
  · exact evNode166_check
  · exact evNode167_check
  · exact evNode168_check
  · exact evNode169_check
  · exact evNode170_check
  · exact evNode171_check
  · exact evNode172_check
  · exact evNode173_check
  · exact evNode174_check
  · exact evNode175_check
  · exact evNode176_check
  · exact evNode177_check
  · exact evNode178_check
  · exact evNode179_check
  · exact evNode180_check
  · exact evNode181_check
  · exact evNode182_check
  · exact evNode183_check
  · exact evNode184_check
  · exact evNode185_check
  · exact evNode186_check
  · exact evNode187_check
  · exact evNode188_check
  · exact evNode189_check
  · exact evNode190_check
  · exact evNode191_check
  · exact evNode192_check
  · exact evNode193_check
  · exact evNode194_check
  · exact evNode195_check
  · exact evNode196_check
  · exact evNode197_check
  · exact evNode198_check
  · exact evNode199_check

end NavierStokes.Nonuniqueness.EvenResidual
