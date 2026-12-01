/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes10
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes11
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 250 to 299

The stored packed pairings of the node `250 + i` (`resNodeLitG5 i`) and the checks of the nodes 250
to 299 (`Certificates/ResidualNodes/Nodes10` to `Nodes11`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `250 + i`. -/
def resNodeLitG5 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode250
          else
            if i < 2 then
              resNode251
            else
              resNode252
        else
          if i < 4 then
            resNode253
          else
            if i < 5 then
              resNode254
            else
              resNode255
      else
        if i < 9 then
          if i < 7 then
            resNode256
          else
            if i < 8 then
              resNode257
            else
              resNode258
        else
          if i < 10 then
            resNode259
          else
            if i < 11 then
              resNode260
            else
              resNode261
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode262
          else
            if i < 14 then
              resNode263
            else
              resNode264
        else
          if i < 16 then
            resNode265
          else
            if i < 17 then
              resNode266
            else
              resNode267
      else
        if i < 21 then
          if i < 19 then
            resNode268
          else
            if i < 20 then
              resNode269
            else
              resNode270
        else
          if i < 23 then
            if i < 22 then
              resNode271
            else
              resNode272
          else
            if i < 24 then
              resNode273
            else
              resNode274
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode275
          else
            if i < 27 then
              resNode276
            else
              resNode277
        else
          if i < 29 then
            resNode278
          else
            if i < 30 then
              resNode279
            else
              resNode280
      else
        if i < 34 then
          if i < 32 then
            resNode281
          else
            if i < 33 then
              resNode282
            else
              resNode283
        else
          if i < 35 then
            resNode284
          else
            if i < 36 then
              resNode285
            else
              resNode286
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode287
          else
            if i < 39 then
              resNode288
            else
              resNode289
        else
          if i < 41 then
            resNode290
          else
            if i < 42 then
              resNode291
            else
              resNode292
      else
        if i < 46 then
          if i < 44 then
            resNode293
          else
            if i < 45 then
              resNode294
            else
              resNode295
        else
          if i < 48 then
            if i < 47 then
              resNode296
            else
              resNode297
          else
            if i < 49 then
              resNode298
            else
              resNode299

/-- For `i < 50`, node `250 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG5 i`. -/
theorem resShard5_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (250 + i))
      (fun v ↦ residualKernel.profStage1 v (250 + i)) (250 + i) (resNodeLitG5 i) = true := by
  interval_cases i
  · exact resNode250_check
  · exact resNode251_check
  · exact resNode252_check
  · exact resNode253_check
  · exact resNode254_check
  · exact resNode255_check
  · exact resNode256_check
  · exact resNode257_check
  · exact resNode258_check
  · exact resNode259_check
  · exact resNode260_check
  · exact resNode261_check
  · exact resNode262_check
  · exact resNode263_check
  · exact resNode264_check
  · exact resNode265_check
  · exact resNode266_check
  · exact resNode267_check
  · exact resNode268_check
  · exact resNode269_check
  · exact resNode270_check
  · exact resNode271_check
  · exact resNode272_check
  · exact resNode273_check
  · exact resNode274_check
  · exact resNode275_check
  · exact resNode276_check
  · exact resNode277_check
  · exact resNode278_check
  · exact resNode279_check
  · exact resNode280_check
  · exact resNode281_check
  · exact resNode282_check
  · exact resNode283_check
  · exact resNode284_check
  · exact resNode285_check
  · exact resNode286_check
  · exact resNode287_check
  · exact resNode288_check
  · exact resNode289_check
  · exact resNode290_check
  · exact resNode291_check
  · exact resNode292_check
  · exact resNode293_check
  · exact resNode294_check
  · exact resNode295_check
  · exact resNode296_check
  · exact resNode297_check
  · exact resNode298_check
  · exact resNode299_check

end NavierStokes.Nonuniqueness.Determinant
