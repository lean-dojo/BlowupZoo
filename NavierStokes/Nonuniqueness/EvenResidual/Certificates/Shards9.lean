/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes18
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes19
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 450 to 499

The stored packed pairings of the node `450 + i` (`evNodeLitG9 i`) and the checks of the nodes 450
to 499 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `450 + i`. -/
def evNodeLitG9 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode450
          else
            if i < 2 then
              evNode451
            else
              evNode452
        else
          if i < 4 then
            evNode453
          else
            if i < 5 then
              evNode454
            else
              evNode455
      else
        if i < 9 then
          if i < 7 then
            evNode456
          else
            if i < 8 then
              evNode457
            else
              evNode458
        else
          if i < 10 then
            evNode459
          else
            if i < 11 then
              evNode460
            else
              evNode461
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode462
          else
            if i < 14 then
              evNode463
            else
              evNode464
        else
          if i < 16 then
            evNode465
          else
            if i < 17 then
              evNode466
            else
              evNode467
      else
        if i < 21 then
          if i < 19 then
            evNode468
          else
            if i < 20 then
              evNode469
            else
              evNode470
        else
          if i < 23 then
            if i < 22 then
              evNode471
            else
              evNode472
          else
            if i < 24 then
              evNode473
            else
              evNode474
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode475
          else
            if i < 27 then
              evNode476
            else
              evNode477
        else
          if i < 29 then
            evNode478
          else
            if i < 30 then
              evNode479
            else
              evNode480
      else
        if i < 34 then
          if i < 32 then
            evNode481
          else
            if i < 33 then
              evNode482
            else
              evNode483
        else
          if i < 35 then
            evNode484
          else
            if i < 36 then
              evNode485
            else
              evNode486
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode487
          else
            if i < 39 then
              evNode488
            else
              evNode489
        else
          if i < 41 then
            evNode490
          else
            if i < 42 then
              evNode491
            else
              evNode492
      else
        if i < 46 then
          if i < 44 then
            evNode493
          else
            if i < 45 then
              evNode494
            else
              evNode495
        else
          if i < 48 then
            if i < 47 then
              evNode496
            else
              evNode497
          else
            if i < 49 then
              evNode498
            else
              evNode499

/-- For `i < 50`, the stored values of node `450 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG9 i`. -/
theorem evShard9_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (450 + i))
      (fun v ↦ evenKernel.profStage1 v (450 + i)) (450 + i) (evNodeLitG9 i) = true := by
  interval_cases i
  · exact evNode450_check
  · exact evNode451_check
  · exact evNode452_check
  · exact evNode453_check
  · exact evNode454_check
  · exact evNode455_check
  · exact evNode456_check
  · exact evNode457_check
  · exact evNode458_check
  · exact evNode459_check
  · exact evNode460_check
  · exact evNode461_check
  · exact evNode462_check
  · exact evNode463_check
  · exact evNode464_check
  · exact evNode465_check
  · exact evNode466_check
  · exact evNode467_check
  · exact evNode468_check
  · exact evNode469_check
  · exact evNode470_check
  · exact evNode471_check
  · exact evNode472_check
  · exact evNode473_check
  · exact evNode474_check
  · exact evNode475_check
  · exact evNode476_check
  · exact evNode477_check
  · exact evNode478_check
  · exact evNode479_check
  · exact evNode480_check
  · exact evNode481_check
  · exact evNode482_check
  · exact evNode483_check
  · exact evNode484_check
  · exact evNode485_check
  · exact evNode486_check
  · exact evNode487_check
  · exact evNode488_check
  · exact evNode489_check
  · exact evNode490_check
  · exact evNode491_check
  · exact evNode492_check
  · exact evNode493_check
  · exact evNode494_check
  · exact evNode495_check
  · exact evNode496_check
  · exact evNode497_check
  · exact evNode498_check
  · exact evNode499_check

end NavierStokes.Nonuniqueness.EvenResidual
