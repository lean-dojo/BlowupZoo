/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes20
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes21
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 500 to 549

The stored packed pairings of the node `500 + i` (`evNodeLitG10 i`) and the checks of the nodes 500
to 549 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `500 + i`. -/
def evNodeLitG10 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode500
          else
            if i < 2 then
              evNode501
            else
              evNode502
        else
          if i < 4 then
            evNode503
          else
            if i < 5 then
              evNode504
            else
              evNode505
      else
        if i < 9 then
          if i < 7 then
            evNode506
          else
            if i < 8 then
              evNode507
            else
              evNode508
        else
          if i < 10 then
            evNode509
          else
            if i < 11 then
              evNode510
            else
              evNode511
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode512
          else
            if i < 14 then
              evNode513
            else
              evNode514
        else
          if i < 16 then
            evNode515
          else
            if i < 17 then
              evNode516
            else
              evNode517
      else
        if i < 21 then
          if i < 19 then
            evNode518
          else
            if i < 20 then
              evNode519
            else
              evNode520
        else
          if i < 23 then
            if i < 22 then
              evNode521
            else
              evNode522
          else
            if i < 24 then
              evNode523
            else
              evNode524
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode525
          else
            if i < 27 then
              evNode526
            else
              evNode527
        else
          if i < 29 then
            evNode528
          else
            if i < 30 then
              evNode529
            else
              evNode530
      else
        if i < 34 then
          if i < 32 then
            evNode531
          else
            if i < 33 then
              evNode532
            else
              evNode533
        else
          if i < 35 then
            evNode534
          else
            if i < 36 then
              evNode535
            else
              evNode536
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode537
          else
            if i < 39 then
              evNode538
            else
              evNode539
        else
          if i < 41 then
            evNode540
          else
            if i < 42 then
              evNode541
            else
              evNode542
      else
        if i < 46 then
          if i < 44 then
            evNode543
          else
            if i < 45 then
              evNode544
            else
              evNode545
        else
          if i < 48 then
            if i < 47 then
              evNode546
            else
              evNode547
          else
            if i < 49 then
              evNode548
            else
              evNode549

/-- For `i < 50`, the stored values of node `500 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG10 i`. -/
theorem evShard10_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (500 + i))
      (fun v ↦ evenKernel.profStage1 v (500 + i)) (500 + i) (evNodeLitG10 i) = true := by
  interval_cases i
  · exact evNode500_check
  · exact evNode501_check
  · exact evNode502_check
  · exact evNode503_check
  · exact evNode504_check
  · exact evNode505_check
  · exact evNode506_check
  · exact evNode507_check
  · exact evNode508_check
  · exact evNode509_check
  · exact evNode510_check
  · exact evNode511_check
  · exact evNode512_check
  · exact evNode513_check
  · exact evNode514_check
  · exact evNode515_check
  · exact evNode516_check
  · exact evNode517_check
  · exact evNode518_check
  · exact evNode519_check
  · exact evNode520_check
  · exact evNode521_check
  · exact evNode522_check
  · exact evNode523_check
  · exact evNode524_check
  · exact evNode525_check
  · exact evNode526_check
  · exact evNode527_check
  · exact evNode528_check
  · exact evNode529_check
  · exact evNode530_check
  · exact evNode531_check
  · exact evNode532_check
  · exact evNode533_check
  · exact evNode534_check
  · exact evNode535_check
  · exact evNode536_check
  · exact evNode537_check
  · exact evNode538_check
  · exact evNode539_check
  · exact evNode540_check
  · exact evNode541_check
  · exact evNode542_check
  · exact evNode543_check
  · exact evNode544_check
  · exact evNode545_check
  · exact evNode546_check
  · exact evNode547_check
  · exact evNode548_check
  · exact evNode549_check

end NavierStokes.Nonuniqueness.EvenResidual
