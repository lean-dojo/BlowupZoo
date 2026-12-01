/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes16
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes17
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 400 to 449

The stored packed pairings of the node `400 + i` (`resNodeLitG8 i`) and the checks of the nodes 400
to 449 (`Certificates/ResidualNodes/Nodes16` to `Nodes17`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `400 + i`. -/
def resNodeLitG8 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode400
          else
            if i < 2 then
              resNode401
            else
              resNode402
        else
          if i < 4 then
            resNode403
          else
            if i < 5 then
              resNode404
            else
              resNode405
      else
        if i < 9 then
          if i < 7 then
            resNode406
          else
            if i < 8 then
              resNode407
            else
              resNode408
        else
          if i < 10 then
            resNode409
          else
            if i < 11 then
              resNode410
            else
              resNode411
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode412
          else
            if i < 14 then
              resNode413
            else
              resNode414
        else
          if i < 16 then
            resNode415
          else
            if i < 17 then
              resNode416
            else
              resNode417
      else
        if i < 21 then
          if i < 19 then
            resNode418
          else
            if i < 20 then
              resNode419
            else
              resNode420
        else
          if i < 23 then
            if i < 22 then
              resNode421
            else
              resNode422
          else
            if i < 24 then
              resNode423
            else
              resNode424
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode425
          else
            if i < 27 then
              resNode426
            else
              resNode427
        else
          if i < 29 then
            resNode428
          else
            if i < 30 then
              resNode429
            else
              resNode430
      else
        if i < 34 then
          if i < 32 then
            resNode431
          else
            if i < 33 then
              resNode432
            else
              resNode433
        else
          if i < 35 then
            resNode434
          else
            if i < 36 then
              resNode435
            else
              resNode436
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode437
          else
            if i < 39 then
              resNode438
            else
              resNode439
        else
          if i < 41 then
            resNode440
          else
            if i < 42 then
              resNode441
            else
              resNode442
      else
        if i < 46 then
          if i < 44 then
            resNode443
          else
            if i < 45 then
              resNode444
            else
              resNode445
        else
          if i < 48 then
            if i < 47 then
              resNode446
            else
              resNode447
          else
            if i < 49 then
              resNode448
            else
              resNode449

/-- For `i < 50`, node `400 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG8 i`. -/
theorem resShard8_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (400 + i))
      (fun v ↦ residualKernel.profStage1 v (400 + i)) (400 + i) (resNodeLitG8 i) = true := by
  interval_cases i
  · exact resNode400_check
  · exact resNode401_check
  · exact resNode402_check
  · exact resNode403_check
  · exact resNode404_check
  · exact resNode405_check
  · exact resNode406_check
  · exact resNode407_check
  · exact resNode408_check
  · exact resNode409_check
  · exact resNode410_check
  · exact resNode411_check
  · exact resNode412_check
  · exact resNode413_check
  · exact resNode414_check
  · exact resNode415_check
  · exact resNode416_check
  · exact resNode417_check
  · exact resNode418_check
  · exact resNode419_check
  · exact resNode420_check
  · exact resNode421_check
  · exact resNode422_check
  · exact resNode423_check
  · exact resNode424_check
  · exact resNode425_check
  · exact resNode426_check
  · exact resNode427_check
  · exact resNode428_check
  · exact resNode429_check
  · exact resNode430_check
  · exact resNode431_check
  · exact resNode432_check
  · exact resNode433_check
  · exact resNode434_check
  · exact resNode435_check
  · exact resNode436_check
  · exact resNode437_check
  · exact resNode438_check
  · exact resNode439_check
  · exact resNode440_check
  · exact resNode441_check
  · exact resNode442_check
  · exact resNode443_check
  · exact resNode444_check
  · exact resNode445_check
  · exact resNode446_check
  · exact resNode447_check
  · exact resNode448_check
  · exact resNode449_check

end NavierStokes.Nonuniqueness.Determinant
