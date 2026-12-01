/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes0
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes1
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 0 to 49

The stored packed pairings of the node `0 + i` (`evNodeLitG0 i`) and the checks of the nodes 0 to 49
in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `0 + i`. -/
def evNodeLitG0 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode0
          else
            if i < 2 then
              evNode1
            else
              evNode2
        else
          if i < 4 then
            evNode3
          else
            if i < 5 then
              evNode4
            else
              evNode5
      else
        if i < 9 then
          if i < 7 then
            evNode6
          else
            if i < 8 then
              evNode7
            else
              evNode8
        else
          if i < 10 then
            evNode9
          else
            if i < 11 then
              evNode10
            else
              evNode11
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode12
          else
            if i < 14 then
              evNode13
            else
              evNode14
        else
          if i < 16 then
            evNode15
          else
            if i < 17 then
              evNode16
            else
              evNode17
      else
        if i < 21 then
          if i < 19 then
            evNode18
          else
            if i < 20 then
              evNode19
            else
              evNode20
        else
          if i < 23 then
            if i < 22 then
              evNode21
            else
              evNode22
          else
            if i < 24 then
              evNode23
            else
              evNode24
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode25
          else
            if i < 27 then
              evNode26
            else
              evNode27
        else
          if i < 29 then
            evNode28
          else
            if i < 30 then
              evNode29
            else
              evNode30
      else
        if i < 34 then
          if i < 32 then
            evNode31
          else
            if i < 33 then
              evNode32
            else
              evNode33
        else
          if i < 35 then
            evNode34
          else
            if i < 36 then
              evNode35
            else
              evNode36
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode37
          else
            if i < 39 then
              evNode38
            else
              evNode39
        else
          if i < 41 then
            evNode40
          else
            if i < 42 then
              evNode41
            else
              evNode42
      else
        if i < 46 then
          if i < 44 then
            evNode43
          else
            if i < 45 then
              evNode44
            else
              evNode45
        else
          if i < 48 then
            if i < 47 then
              evNode46
            else
              evNode47
          else
            if i < 49 then
              evNode48
            else
              evNode49

/-- For `i < 50`, the stored values of node `0 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG0 i`. -/
theorem evShard0_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (0 + i))
      (fun v ↦ evenKernel.profStage1 v (0 + i)) (0 + i) (evNodeLitG0 i) = true := by
  interval_cases i
  · exact evNode0_check
  · exact evNode1_check
  · exact evNode2_check
  · exact evNode3_check
  · exact evNode4_check
  · exact evNode5_check
  · exact evNode6_check
  · exact evNode7_check
  · exact evNode8_check
  · exact evNode9_check
  · exact evNode10_check
  · exact evNode11_check
  · exact evNode12_check
  · exact evNode13_check
  · exact evNode14_check
  · exact evNode15_check
  · exact evNode16_check
  · exact evNode17_check
  · exact evNode18_check
  · exact evNode19_check
  · exact evNode20_check
  · exact evNode21_check
  · exact evNode22_check
  · exact evNode23_check
  · exact evNode24_check
  · exact evNode25_check
  · exact evNode26_check
  · exact evNode27_check
  · exact evNode28_check
  · exact evNode29_check
  · exact evNode30_check
  · exact evNode31_check
  · exact evNode32_check
  · exact evNode33_check
  · exact evNode34_check
  · exact evNode35_check
  · exact evNode36_check
  · exact evNode37_check
  · exact evNode38_check
  · exact evNode39_check
  · exact evNode40_check
  · exact evNode41_check
  · exact evNode42_check
  · exact evNode43_check
  · exact evNode44_check
  · exact evNode45_check
  · exact evNode46_check
  · exact evNode47_check
  · exact evNode48_check
  · exact evNode49_check

end NavierStokes.Nonuniqueness.EvenResidual
