/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes20
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes21
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 500 to 549

The stored packed pairings of the node `500 + i` (`resNodeLitG10 i`) and the checks of the nodes 500
to 549 (`Certificates/ResidualNodes/Nodes20` to `Nodes21`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `500 + i`. -/
def resNodeLitG10 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode500
          else
            if i < 2 then
              resNode501
            else
              resNode502
        else
          if i < 4 then
            resNode503
          else
            if i < 5 then
              resNode504
            else
              resNode505
      else
        if i < 9 then
          if i < 7 then
            resNode506
          else
            if i < 8 then
              resNode507
            else
              resNode508
        else
          if i < 10 then
            resNode509
          else
            if i < 11 then
              resNode510
            else
              resNode511
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode512
          else
            if i < 14 then
              resNode513
            else
              resNode514
        else
          if i < 16 then
            resNode515
          else
            if i < 17 then
              resNode516
            else
              resNode517
      else
        if i < 21 then
          if i < 19 then
            resNode518
          else
            if i < 20 then
              resNode519
            else
              resNode520
        else
          if i < 23 then
            if i < 22 then
              resNode521
            else
              resNode522
          else
            if i < 24 then
              resNode523
            else
              resNode524
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode525
          else
            if i < 27 then
              resNode526
            else
              resNode527
        else
          if i < 29 then
            resNode528
          else
            if i < 30 then
              resNode529
            else
              resNode530
      else
        if i < 34 then
          if i < 32 then
            resNode531
          else
            if i < 33 then
              resNode532
            else
              resNode533
        else
          if i < 35 then
            resNode534
          else
            if i < 36 then
              resNode535
            else
              resNode536
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode537
          else
            if i < 39 then
              resNode538
            else
              resNode539
        else
          if i < 41 then
            resNode540
          else
            if i < 42 then
              resNode541
            else
              resNode542
      else
        if i < 46 then
          if i < 44 then
            resNode543
          else
            if i < 45 then
              resNode544
            else
              resNode545
        else
          if i < 48 then
            if i < 47 then
              resNode546
            else
              resNode547
          else
            if i < 49 then
              resNode548
            else
              resNode549

/-- For `i < 50`, node `500 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG10 i`. -/
theorem resShard10_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (500 + i))
      (fun v ↦ residualKernel.profStage1 v (500 + i)) (500 + i) (resNodeLitG10 i) = true := by
  interval_cases i
  · exact resNode500_check
  · exact resNode501_check
  · exact resNode502_check
  · exact resNode503_check
  · exact resNode504_check
  · exact resNode505_check
  · exact resNode506_check
  · exact resNode507_check
  · exact resNode508_check
  · exact resNode509_check
  · exact resNode510_check
  · exact resNode511_check
  · exact resNode512_check
  · exact resNode513_check
  · exact resNode514_check
  · exact resNode515_check
  · exact resNode516_check
  · exact resNode517_check
  · exact resNode518_check
  · exact resNode519_check
  · exact resNode520_check
  · exact resNode521_check
  · exact resNode522_check
  · exact resNode523_check
  · exact resNode524_check
  · exact resNode525_check
  · exact resNode526_check
  · exact resNode527_check
  · exact resNode528_check
  · exact resNode529_check
  · exact resNode530_check
  · exact resNode531_check
  · exact resNode532_check
  · exact resNode533_check
  · exact resNode534_check
  · exact resNode535_check
  · exact resNode536_check
  · exact resNode537_check
  · exact resNode538_check
  · exact resNode539_check
  · exact resNode540_check
  · exact resNode541_check
  · exact resNode542_check
  · exact resNode543_check
  · exact resNode544_check
  · exact resNode545_check
  · exact resNode546_check
  · exact resNode547_check
  · exact resNode548_check
  · exact resNode549_check

end NavierStokes.Nonuniqueness.Determinant
