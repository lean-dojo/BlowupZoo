/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes12
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes13
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 300 to 349

The stored packed pairings of the node `300 + i` (`evNodeLitG6 i`) and the checks of the nodes 300
to 349 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `300 + i`. -/
def evNodeLitG6 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode300
          else
            if i < 2 then
              evNode301
            else
              evNode302
        else
          if i < 4 then
            evNode303
          else
            if i < 5 then
              evNode304
            else
              evNode305
      else
        if i < 9 then
          if i < 7 then
            evNode306
          else
            if i < 8 then
              evNode307
            else
              evNode308
        else
          if i < 10 then
            evNode309
          else
            if i < 11 then
              evNode310
            else
              evNode311
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode312
          else
            if i < 14 then
              evNode313
            else
              evNode314
        else
          if i < 16 then
            evNode315
          else
            if i < 17 then
              evNode316
            else
              evNode317
      else
        if i < 21 then
          if i < 19 then
            evNode318
          else
            if i < 20 then
              evNode319
            else
              evNode320
        else
          if i < 23 then
            if i < 22 then
              evNode321
            else
              evNode322
          else
            if i < 24 then
              evNode323
            else
              evNode324
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode325
          else
            if i < 27 then
              evNode326
            else
              evNode327
        else
          if i < 29 then
            evNode328
          else
            if i < 30 then
              evNode329
            else
              evNode330
      else
        if i < 34 then
          if i < 32 then
            evNode331
          else
            if i < 33 then
              evNode332
            else
              evNode333
        else
          if i < 35 then
            evNode334
          else
            if i < 36 then
              evNode335
            else
              evNode336
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode337
          else
            if i < 39 then
              evNode338
            else
              evNode339
        else
          if i < 41 then
            evNode340
          else
            if i < 42 then
              evNode341
            else
              evNode342
      else
        if i < 46 then
          if i < 44 then
            evNode343
          else
            if i < 45 then
              evNode344
            else
              evNode345
        else
          if i < 48 then
            if i < 47 then
              evNode346
            else
              evNode347
          else
            if i < 49 then
              evNode348
            else
              evNode349

/-- For `i < 50`, the stored values of node `300 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG6 i`. -/
theorem evShard6_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (300 + i))
      (fun v ↦ evenKernel.profStage1 v (300 + i)) (300 + i) (evNodeLitG6 i) = true := by
  interval_cases i
  · exact evNode300_check
  · exact evNode301_check
  · exact evNode302_check
  · exact evNode303_check
  · exact evNode304_check
  · exact evNode305_check
  · exact evNode306_check
  · exact evNode307_check
  · exact evNode308_check
  · exact evNode309_check
  · exact evNode310_check
  · exact evNode311_check
  · exact evNode312_check
  · exact evNode313_check
  · exact evNode314_check
  · exact evNode315_check
  · exact evNode316_check
  · exact evNode317_check
  · exact evNode318_check
  · exact evNode319_check
  · exact evNode320_check
  · exact evNode321_check
  · exact evNode322_check
  · exact evNode323_check
  · exact evNode324_check
  · exact evNode325_check
  · exact evNode326_check
  · exact evNode327_check
  · exact evNode328_check
  · exact evNode329_check
  · exact evNode330_check
  · exact evNode331_check
  · exact evNode332_check
  · exact evNode333_check
  · exact evNode334_check
  · exact evNode335_check
  · exact evNode336_check
  · exact evNode337_check
  · exact evNode338_check
  · exact evNode339_check
  · exact evNode340_check
  · exact evNode341_check
  · exact evNode342_check
  · exact evNode343_check
  · exact evNode344_check
  · exact evNode345_check
  · exact evNode346_check
  · exact evNode347_check
  · exact evNode348_check
  · exact evNode349_check

end NavierStokes.Nonuniqueness.EvenResidual
