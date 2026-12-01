/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes18
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes19
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 450 to 499

The stored packed pairings of the node `450 + i` (`resNodeLitG9 i`) and the checks of the nodes 450
to 499 (`Certificates/ResidualNodes/Nodes18` to `Nodes19`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `450 + i`. -/
def resNodeLitG9 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode450
          else
            if i < 2 then
              resNode451
            else
              resNode452
        else
          if i < 4 then
            resNode453
          else
            if i < 5 then
              resNode454
            else
              resNode455
      else
        if i < 9 then
          if i < 7 then
            resNode456
          else
            if i < 8 then
              resNode457
            else
              resNode458
        else
          if i < 10 then
            resNode459
          else
            if i < 11 then
              resNode460
            else
              resNode461
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode462
          else
            if i < 14 then
              resNode463
            else
              resNode464
        else
          if i < 16 then
            resNode465
          else
            if i < 17 then
              resNode466
            else
              resNode467
      else
        if i < 21 then
          if i < 19 then
            resNode468
          else
            if i < 20 then
              resNode469
            else
              resNode470
        else
          if i < 23 then
            if i < 22 then
              resNode471
            else
              resNode472
          else
            if i < 24 then
              resNode473
            else
              resNode474
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode475
          else
            if i < 27 then
              resNode476
            else
              resNode477
        else
          if i < 29 then
            resNode478
          else
            if i < 30 then
              resNode479
            else
              resNode480
      else
        if i < 34 then
          if i < 32 then
            resNode481
          else
            if i < 33 then
              resNode482
            else
              resNode483
        else
          if i < 35 then
            resNode484
          else
            if i < 36 then
              resNode485
            else
              resNode486
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode487
          else
            if i < 39 then
              resNode488
            else
              resNode489
        else
          if i < 41 then
            resNode490
          else
            if i < 42 then
              resNode491
            else
              resNode492
      else
        if i < 46 then
          if i < 44 then
            resNode493
          else
            if i < 45 then
              resNode494
            else
              resNode495
        else
          if i < 48 then
            if i < 47 then
              resNode496
            else
              resNode497
          else
            if i < 49 then
              resNode498
            else
              resNode499

/-- For `i < 50`, node `450 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG9 i`. -/
theorem resShard9_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (450 + i))
      (fun v ↦ residualKernel.profStage1 v (450 + i)) (450 + i) (resNodeLitG9 i) = true := by
  interval_cases i
  · exact resNode450_check
  · exact resNode451_check
  · exact resNode452_check
  · exact resNode453_check
  · exact resNode454_check
  · exact resNode455_check
  · exact resNode456_check
  · exact resNode457_check
  · exact resNode458_check
  · exact resNode459_check
  · exact resNode460_check
  · exact resNode461_check
  · exact resNode462_check
  · exact resNode463_check
  · exact resNode464_check
  · exact resNode465_check
  · exact resNode466_check
  · exact resNode467_check
  · exact resNode468_check
  · exact resNode469_check
  · exact resNode470_check
  · exact resNode471_check
  · exact resNode472_check
  · exact resNode473_check
  · exact resNode474_check
  · exact resNode475_check
  · exact resNode476_check
  · exact resNode477_check
  · exact resNode478_check
  · exact resNode479_check
  · exact resNode480_check
  · exact resNode481_check
  · exact resNode482_check
  · exact resNode483_check
  · exact resNode484_check
  · exact resNode485_check
  · exact resNode486_check
  · exact resNode487_check
  · exact resNode488_check
  · exact resNode489_check
  · exact resNode490_check
  · exact resNode491_check
  · exact resNode492_check
  · exact resNode493_check
  · exact resNode494_check
  · exact resNode495_check
  · exact resNode496_check
  · exact resNode497_check
  · exact resNode498_check
  · exact resNode499_check

end NavierStokes.Nonuniqueness.Determinant
