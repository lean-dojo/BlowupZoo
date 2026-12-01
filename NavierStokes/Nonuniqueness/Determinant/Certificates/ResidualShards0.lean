/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes0
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes1
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 0 to 49

The stored packed pairings of the node `0 + i` (`resNodeLitG0 i`) and the checks of the nodes 0 to
49 (`Certificates/ResidualNodes/Nodes0` to `Nodes1`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `0 + i`. -/
def resNodeLitG0 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode0
          else
            if i < 2 then
              resNode1
            else
              resNode2
        else
          if i < 4 then
            resNode3
          else
            if i < 5 then
              resNode4
            else
              resNode5
      else
        if i < 9 then
          if i < 7 then
            resNode6
          else
            if i < 8 then
              resNode7
            else
              resNode8
        else
          if i < 10 then
            resNode9
          else
            if i < 11 then
              resNode10
            else
              resNode11
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode12
          else
            if i < 14 then
              resNode13
            else
              resNode14
        else
          if i < 16 then
            resNode15
          else
            if i < 17 then
              resNode16
            else
              resNode17
      else
        if i < 21 then
          if i < 19 then
            resNode18
          else
            if i < 20 then
              resNode19
            else
              resNode20
        else
          if i < 23 then
            if i < 22 then
              resNode21
            else
              resNode22
          else
            if i < 24 then
              resNode23
            else
              resNode24
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode25
          else
            if i < 27 then
              resNode26
            else
              resNode27
        else
          if i < 29 then
            resNode28
          else
            if i < 30 then
              resNode29
            else
              resNode30
      else
        if i < 34 then
          if i < 32 then
            resNode31
          else
            if i < 33 then
              resNode32
            else
              resNode33
        else
          if i < 35 then
            resNode34
          else
            if i < 36 then
              resNode35
            else
              resNode36
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode37
          else
            if i < 39 then
              resNode38
            else
              resNode39
        else
          if i < 41 then
            resNode40
          else
            if i < 42 then
              resNode41
            else
              resNode42
      else
        if i < 46 then
          if i < 44 then
            resNode43
          else
            if i < 45 then
              resNode44
            else
              resNode45
        else
          if i < 48 then
            if i < 47 then
              resNode46
            else
              resNode47
          else
            if i < 49 then
              resNode48
            else
              resNode49

/-- For `i < 50`, node `0 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG0 i`. -/
theorem resShard0_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (0 + i))
      (fun v ↦ residualKernel.profStage1 v (0 + i)) (0 + i) (resNodeLitG0 i) = true := by
  interval_cases i
  · exact resNode0_check
  · exact resNode1_check
  · exact resNode2_check
  · exact resNode3_check
  · exact resNode4_check
  · exact resNode5_check
  · exact resNode6_check
  · exact resNode7_check
  · exact resNode8_check
  · exact resNode9_check
  · exact resNode10_check
  · exact resNode11_check
  · exact resNode12_check
  · exact resNode13_check
  · exact resNode14_check
  · exact resNode15_check
  · exact resNode16_check
  · exact resNode17_check
  · exact resNode18_check
  · exact resNode19_check
  · exact resNode20_check
  · exact resNode21_check
  · exact resNode22_check
  · exact resNode23_check
  · exact resNode24_check
  · exact resNode25_check
  · exact resNode26_check
  · exact resNode27_check
  · exact resNode28_check
  · exact resNode29_check
  · exact resNode30_check
  · exact resNode31_check
  · exact resNode32_check
  · exact resNode33_check
  · exact resNode34_check
  · exact resNode35_check
  · exact resNode36_check
  · exact resNode37_check
  · exact resNode38_check
  · exact resNode39_check
  · exact resNode40_check
  · exact resNode41_check
  · exact resNode42_check
  · exact resNode43_check
  · exact resNode44_check
  · exact resNode45_check
  · exact resNode46_check
  · exact resNode47_check
  · exact resNode48_check
  · exact resNode49_check

end NavierStokes.Nonuniqueness.Determinant
