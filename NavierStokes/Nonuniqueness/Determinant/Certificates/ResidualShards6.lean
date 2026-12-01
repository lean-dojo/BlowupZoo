/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes12
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes13
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 300 to 349

The stored packed pairings of the node `300 + i` (`resNodeLitG6 i`) and the checks of the nodes 300
to 349 (`Certificates/ResidualNodes/Nodes12` to `Nodes13`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `300 + i`. -/
def resNodeLitG6 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode300
          else
            if i < 2 then
              resNode301
            else
              resNode302
        else
          if i < 4 then
            resNode303
          else
            if i < 5 then
              resNode304
            else
              resNode305
      else
        if i < 9 then
          if i < 7 then
            resNode306
          else
            if i < 8 then
              resNode307
            else
              resNode308
        else
          if i < 10 then
            resNode309
          else
            if i < 11 then
              resNode310
            else
              resNode311
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode312
          else
            if i < 14 then
              resNode313
            else
              resNode314
        else
          if i < 16 then
            resNode315
          else
            if i < 17 then
              resNode316
            else
              resNode317
      else
        if i < 21 then
          if i < 19 then
            resNode318
          else
            if i < 20 then
              resNode319
            else
              resNode320
        else
          if i < 23 then
            if i < 22 then
              resNode321
            else
              resNode322
          else
            if i < 24 then
              resNode323
            else
              resNode324
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode325
          else
            if i < 27 then
              resNode326
            else
              resNode327
        else
          if i < 29 then
            resNode328
          else
            if i < 30 then
              resNode329
            else
              resNode330
      else
        if i < 34 then
          if i < 32 then
            resNode331
          else
            if i < 33 then
              resNode332
            else
              resNode333
        else
          if i < 35 then
            resNode334
          else
            if i < 36 then
              resNode335
            else
              resNode336
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode337
          else
            if i < 39 then
              resNode338
            else
              resNode339
        else
          if i < 41 then
            resNode340
          else
            if i < 42 then
              resNode341
            else
              resNode342
      else
        if i < 46 then
          if i < 44 then
            resNode343
          else
            if i < 45 then
              resNode344
            else
              resNode345
        else
          if i < 48 then
            if i < 47 then
              resNode346
            else
              resNode347
          else
            if i < 49 then
              resNode348
            else
              resNode349

/-- For `i < 50`, node `300 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG6 i`. -/
theorem resShard6_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (300 + i))
      (fun v ↦ residualKernel.profStage1 v (300 + i)) (300 + i) (resNodeLitG6 i) = true := by
  interval_cases i
  · exact resNode300_check
  · exact resNode301_check
  · exact resNode302_check
  · exact resNode303_check
  · exact resNode304_check
  · exact resNode305_check
  · exact resNode306_check
  · exact resNode307_check
  · exact resNode308_check
  · exact resNode309_check
  · exact resNode310_check
  · exact resNode311_check
  · exact resNode312_check
  · exact resNode313_check
  · exact resNode314_check
  · exact resNode315_check
  · exact resNode316_check
  · exact resNode317_check
  · exact resNode318_check
  · exact resNode319_check
  · exact resNode320_check
  · exact resNode321_check
  · exact resNode322_check
  · exact resNode323_check
  · exact resNode324_check
  · exact resNode325_check
  · exact resNode326_check
  · exact resNode327_check
  · exact resNode328_check
  · exact resNode329_check
  · exact resNode330_check
  · exact resNode331_check
  · exact resNode332_check
  · exact resNode333_check
  · exact resNode334_check
  · exact resNode335_check
  · exact resNode336_check
  · exact resNode337_check
  · exact resNode338_check
  · exact resNode339_check
  · exact resNode340_check
  · exact resNode341_check
  · exact resNode342_check
  · exact resNode343_check
  · exact resNode344_check
  · exact resNode345_check
  · exact resNode346_check
  · exact resNode347_check
  · exact resNode348_check
  · exact resNode349_check

end NavierStokes.Nonuniqueness.Determinant
