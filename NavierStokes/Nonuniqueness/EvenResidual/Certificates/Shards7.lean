/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes14
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes15
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 350 to 399

The stored packed pairings of the node `350 + i` (`evNodeLitG7 i`) and the checks of the nodes 350
to 399 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `350 + i`. -/
def evNodeLitG7 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode350
          else
            if i < 2 then
              evNode351
            else
              evNode352
        else
          if i < 4 then
            evNode353
          else
            if i < 5 then
              evNode354
            else
              evNode355
      else
        if i < 9 then
          if i < 7 then
            evNode356
          else
            if i < 8 then
              evNode357
            else
              evNode358
        else
          if i < 10 then
            evNode359
          else
            if i < 11 then
              evNode360
            else
              evNode361
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode362
          else
            if i < 14 then
              evNode363
            else
              evNode364
        else
          if i < 16 then
            evNode365
          else
            if i < 17 then
              evNode366
            else
              evNode367
      else
        if i < 21 then
          if i < 19 then
            evNode368
          else
            if i < 20 then
              evNode369
            else
              evNode370
        else
          if i < 23 then
            if i < 22 then
              evNode371
            else
              evNode372
          else
            if i < 24 then
              evNode373
            else
              evNode374
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode375
          else
            if i < 27 then
              evNode376
            else
              evNode377
        else
          if i < 29 then
            evNode378
          else
            if i < 30 then
              evNode379
            else
              evNode380
      else
        if i < 34 then
          if i < 32 then
            evNode381
          else
            if i < 33 then
              evNode382
            else
              evNode383
        else
          if i < 35 then
            evNode384
          else
            if i < 36 then
              evNode385
            else
              evNode386
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode387
          else
            if i < 39 then
              evNode388
            else
              evNode389
        else
          if i < 41 then
            evNode390
          else
            if i < 42 then
              evNode391
            else
              evNode392
      else
        if i < 46 then
          if i < 44 then
            evNode393
          else
            if i < 45 then
              evNode394
            else
              evNode395
        else
          if i < 48 then
            if i < 47 then
              evNode396
            else
              evNode397
          else
            if i < 49 then
              evNode398
            else
              evNode399

/-- For `i < 50`, the stored values of node `350 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG7 i`. -/
theorem evShard7_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (350 + i))
      (fun v ↦ evenKernel.profStage1 v (350 + i)) (350 + i) (evNodeLitG7 i) = true := by
  interval_cases i
  · exact evNode350_check
  · exact evNode351_check
  · exact evNode352_check
  · exact evNode353_check
  · exact evNode354_check
  · exact evNode355_check
  · exact evNode356_check
  · exact evNode357_check
  · exact evNode358_check
  · exact evNode359_check
  · exact evNode360_check
  · exact evNode361_check
  · exact evNode362_check
  · exact evNode363_check
  · exact evNode364_check
  · exact evNode365_check
  · exact evNode366_check
  · exact evNode367_check
  · exact evNode368_check
  · exact evNode369_check
  · exact evNode370_check
  · exact evNode371_check
  · exact evNode372_check
  · exact evNode373_check
  · exact evNode374_check
  · exact evNode375_check
  · exact evNode376_check
  · exact evNode377_check
  · exact evNode378_check
  · exact evNode379_check
  · exact evNode380_check
  · exact evNode381_check
  · exact evNode382_check
  · exact evNode383_check
  · exact evNode384_check
  · exact evNode385_check
  · exact evNode386_check
  · exact evNode387_check
  · exact evNode388_check
  · exact evNode389_check
  · exact evNode390_check
  · exact evNode391_check
  · exact evNode392_check
  · exact evNode393_check
  · exact evNode394_check
  · exact evNode395_check
  · exact evNode396_check
  · exact evNode397_check
  · exact evNode398_check
  · exact evNode399_check

end NavierStokes.Nonuniqueness.EvenResidual
