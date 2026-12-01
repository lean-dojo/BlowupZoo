/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes14
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes15
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 350 to 399

The stored packed pairings of the node `350 + i` (`resNodeLitG7 i`) and the checks of the nodes 350
to 399 (`Certificates/ResidualNodes/Nodes14` to `Nodes15`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `350 + i`. -/
def resNodeLitG7 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode350
          else
            if i < 2 then
              resNode351
            else
              resNode352
        else
          if i < 4 then
            resNode353
          else
            if i < 5 then
              resNode354
            else
              resNode355
      else
        if i < 9 then
          if i < 7 then
            resNode356
          else
            if i < 8 then
              resNode357
            else
              resNode358
        else
          if i < 10 then
            resNode359
          else
            if i < 11 then
              resNode360
            else
              resNode361
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode362
          else
            if i < 14 then
              resNode363
            else
              resNode364
        else
          if i < 16 then
            resNode365
          else
            if i < 17 then
              resNode366
            else
              resNode367
      else
        if i < 21 then
          if i < 19 then
            resNode368
          else
            if i < 20 then
              resNode369
            else
              resNode370
        else
          if i < 23 then
            if i < 22 then
              resNode371
            else
              resNode372
          else
            if i < 24 then
              resNode373
            else
              resNode374
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode375
          else
            if i < 27 then
              resNode376
            else
              resNode377
        else
          if i < 29 then
            resNode378
          else
            if i < 30 then
              resNode379
            else
              resNode380
      else
        if i < 34 then
          if i < 32 then
            resNode381
          else
            if i < 33 then
              resNode382
            else
              resNode383
        else
          if i < 35 then
            resNode384
          else
            if i < 36 then
              resNode385
            else
              resNode386
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode387
          else
            if i < 39 then
              resNode388
            else
              resNode389
        else
          if i < 41 then
            resNode390
          else
            if i < 42 then
              resNode391
            else
              resNode392
      else
        if i < 46 then
          if i < 44 then
            resNode393
          else
            if i < 45 then
              resNode394
            else
              resNode395
        else
          if i < 48 then
            if i < 47 then
              resNode396
            else
              resNode397
          else
            if i < 49 then
              resNode398
            else
              resNode399

/-- For `i < 50`, node `350 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG7 i`. -/
theorem resShard7_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (350 + i))
      (fun v ↦ residualKernel.profStage1 v (350 + i)) (350 + i) (resNodeLitG7 i) = true := by
  interval_cases i
  · exact resNode350_check
  · exact resNode351_check
  · exact resNode352_check
  · exact resNode353_check
  · exact resNode354_check
  · exact resNode355_check
  · exact resNode356_check
  · exact resNode357_check
  · exact resNode358_check
  · exact resNode359_check
  · exact resNode360_check
  · exact resNode361_check
  · exact resNode362_check
  · exact resNode363_check
  · exact resNode364_check
  · exact resNode365_check
  · exact resNode366_check
  · exact resNode367_check
  · exact resNode368_check
  · exact resNode369_check
  · exact resNode370_check
  · exact resNode371_check
  · exact resNode372_check
  · exact resNode373_check
  · exact resNode374_check
  · exact resNode375_check
  · exact resNode376_check
  · exact resNode377_check
  · exact resNode378_check
  · exact resNode379_check
  · exact resNode380_check
  · exact resNode381_check
  · exact resNode382_check
  · exact resNode383_check
  · exact resNode384_check
  · exact resNode385_check
  · exact resNode386_check
  · exact resNode387_check
  · exact resNode388_check
  · exact resNode389_check
  · exact resNode390_check
  · exact resNode391_check
  · exact resNode392_check
  · exact resNode393_check
  · exact resNode394_check
  · exact resNode395_check
  · exact resNode396_check
  · exact resNode397_check
  · exact resNode398_check
  · exact resNode399_check

end NavierStokes.Nonuniqueness.Determinant
