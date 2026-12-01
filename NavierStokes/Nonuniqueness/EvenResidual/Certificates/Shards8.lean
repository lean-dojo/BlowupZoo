/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes16
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes17
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 400 to 449

The stored packed pairings of the node `400 + i` (`evNodeLitG8 i`) and the checks of the nodes 400
to 449 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `400 + i`. -/
def evNodeLitG8 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode400
          else
            if i < 2 then
              evNode401
            else
              evNode402
        else
          if i < 4 then
            evNode403
          else
            if i < 5 then
              evNode404
            else
              evNode405
      else
        if i < 9 then
          if i < 7 then
            evNode406
          else
            if i < 8 then
              evNode407
            else
              evNode408
        else
          if i < 10 then
            evNode409
          else
            if i < 11 then
              evNode410
            else
              evNode411
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode412
          else
            if i < 14 then
              evNode413
            else
              evNode414
        else
          if i < 16 then
            evNode415
          else
            if i < 17 then
              evNode416
            else
              evNode417
      else
        if i < 21 then
          if i < 19 then
            evNode418
          else
            if i < 20 then
              evNode419
            else
              evNode420
        else
          if i < 23 then
            if i < 22 then
              evNode421
            else
              evNode422
          else
            if i < 24 then
              evNode423
            else
              evNode424
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode425
          else
            if i < 27 then
              evNode426
            else
              evNode427
        else
          if i < 29 then
            evNode428
          else
            if i < 30 then
              evNode429
            else
              evNode430
      else
        if i < 34 then
          if i < 32 then
            evNode431
          else
            if i < 33 then
              evNode432
            else
              evNode433
        else
          if i < 35 then
            evNode434
          else
            if i < 36 then
              evNode435
            else
              evNode436
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode437
          else
            if i < 39 then
              evNode438
            else
              evNode439
        else
          if i < 41 then
            evNode440
          else
            if i < 42 then
              evNode441
            else
              evNode442
      else
        if i < 46 then
          if i < 44 then
            evNode443
          else
            if i < 45 then
              evNode444
            else
              evNode445
        else
          if i < 48 then
            if i < 47 then
              evNode446
            else
              evNode447
          else
            if i < 49 then
              evNode448
            else
              evNode449

/-- For `i < 50`, the stored values of node `400 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG8 i`. -/
theorem evShard8_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (400 + i))
      (fun v ↦ evenKernel.profStage1 v (400 + i)) (400 + i) (evNodeLitG8 i) = true := by
  interval_cases i
  · exact evNode400_check
  · exact evNode401_check
  · exact evNode402_check
  · exact evNode403_check
  · exact evNode404_check
  · exact evNode405_check
  · exact evNode406_check
  · exact evNode407_check
  · exact evNode408_check
  · exact evNode409_check
  · exact evNode410_check
  · exact evNode411_check
  · exact evNode412_check
  · exact evNode413_check
  · exact evNode414_check
  · exact evNode415_check
  · exact evNode416_check
  · exact evNode417_check
  · exact evNode418_check
  · exact evNode419_check
  · exact evNode420_check
  · exact evNode421_check
  · exact evNode422_check
  · exact evNode423_check
  · exact evNode424_check
  · exact evNode425_check
  · exact evNode426_check
  · exact evNode427_check
  · exact evNode428_check
  · exact evNode429_check
  · exact evNode430_check
  · exact evNode431_check
  · exact evNode432_check
  · exact evNode433_check
  · exact evNode434_check
  · exact evNode435_check
  · exact evNode436_check
  · exact evNode437_check
  · exact evNode438_check
  · exact evNode439_check
  · exact evNode440_check
  · exact evNode441_check
  · exact evNode442_check
  · exact evNode443_check
  · exact evNode444_check
  · exact evNode445_check
  · exact evNode446_check
  · exact evNode447_check
  · exact evNode448_check
  · exact evNode449_check

end NavierStokes.Nonuniqueness.EvenResidual
