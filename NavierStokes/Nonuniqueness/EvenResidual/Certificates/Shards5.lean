/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes10
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes11
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 250 to 299

The stored packed pairings of the node `250 + i` (`evNodeLitG5 i`) and the checks of the nodes 250
to 299 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `250 + i`. -/
def evNodeLitG5 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode250
          else
            if i < 2 then
              evNode251
            else
              evNode252
        else
          if i < 4 then
            evNode253
          else
            if i < 5 then
              evNode254
            else
              evNode255
      else
        if i < 9 then
          if i < 7 then
            evNode256
          else
            if i < 8 then
              evNode257
            else
              evNode258
        else
          if i < 10 then
            evNode259
          else
            if i < 11 then
              evNode260
            else
              evNode261
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode262
          else
            if i < 14 then
              evNode263
            else
              evNode264
        else
          if i < 16 then
            evNode265
          else
            if i < 17 then
              evNode266
            else
              evNode267
      else
        if i < 21 then
          if i < 19 then
            evNode268
          else
            if i < 20 then
              evNode269
            else
              evNode270
        else
          if i < 23 then
            if i < 22 then
              evNode271
            else
              evNode272
          else
            if i < 24 then
              evNode273
            else
              evNode274
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode275
          else
            if i < 27 then
              evNode276
            else
              evNode277
        else
          if i < 29 then
            evNode278
          else
            if i < 30 then
              evNode279
            else
              evNode280
      else
        if i < 34 then
          if i < 32 then
            evNode281
          else
            if i < 33 then
              evNode282
            else
              evNode283
        else
          if i < 35 then
            evNode284
          else
            if i < 36 then
              evNode285
            else
              evNode286
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode287
          else
            if i < 39 then
              evNode288
            else
              evNode289
        else
          if i < 41 then
            evNode290
          else
            if i < 42 then
              evNode291
            else
              evNode292
      else
        if i < 46 then
          if i < 44 then
            evNode293
          else
            if i < 45 then
              evNode294
            else
              evNode295
        else
          if i < 48 then
            if i < 47 then
              evNode296
            else
              evNode297
          else
            if i < 49 then
              evNode298
            else
              evNode299

/-- For `i < 50`, the stored values of node `250 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG5 i`. -/
theorem evShard5_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (250 + i))
      (fun v ↦ evenKernel.profStage1 v (250 + i)) (250 + i) (evNodeLitG5 i) = true := by
  interval_cases i
  · exact evNode250_check
  · exact evNode251_check
  · exact evNode252_check
  · exact evNode253_check
  · exact evNode254_check
  · exact evNode255_check
  · exact evNode256_check
  · exact evNode257_check
  · exact evNode258_check
  · exact evNode259_check
  · exact evNode260_check
  · exact evNode261_check
  · exact evNode262_check
  · exact evNode263_check
  · exact evNode264_check
  · exact evNode265_check
  · exact evNode266_check
  · exact evNode267_check
  · exact evNode268_check
  · exact evNode269_check
  · exact evNode270_check
  · exact evNode271_check
  · exact evNode272_check
  · exact evNode273_check
  · exact evNode274_check
  · exact evNode275_check
  · exact evNode276_check
  · exact evNode277_check
  · exact evNode278_check
  · exact evNode279_check
  · exact evNode280_check
  · exact evNode281_check
  · exact evNode282_check
  · exact evNode283_check
  · exact evNode284_check
  · exact evNode285_check
  · exact evNode286_check
  · exact evNode287_check
  · exact evNode288_check
  · exact evNode289_check
  · exact evNode290_check
  · exact evNode291_check
  · exact evNode292_check
  · exact evNode293_check
  · exact evNode294_check
  · exact evNode295_check
  · exact evNode296_check
  · exact evNode297_check
  · exact evNode298_check
  · exact evNode299_check

end NavierStokes.Nonuniqueness.EvenResidual
