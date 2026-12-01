/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes2
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes3
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 50 to 99

The stored packed pairings of the node `50 + i` (`resNodeLitG1 i`) and the checks of the nodes 50 to
99 (`Certificates/ResidualNodes/Nodes2` to `Nodes3`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `50 + i`. -/
def resNodeLitG1 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode50
          else
            if i < 2 then
              resNode51
            else
              resNode52
        else
          if i < 4 then
            resNode53
          else
            if i < 5 then
              resNode54
            else
              resNode55
      else
        if i < 9 then
          if i < 7 then
            resNode56
          else
            if i < 8 then
              resNode57
            else
              resNode58
        else
          if i < 10 then
            resNode59
          else
            if i < 11 then
              resNode60
            else
              resNode61
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode62
          else
            if i < 14 then
              resNode63
            else
              resNode64
        else
          if i < 16 then
            resNode65
          else
            if i < 17 then
              resNode66
            else
              resNode67
      else
        if i < 21 then
          if i < 19 then
            resNode68
          else
            if i < 20 then
              resNode69
            else
              resNode70
        else
          if i < 23 then
            if i < 22 then
              resNode71
            else
              resNode72
          else
            if i < 24 then
              resNode73
            else
              resNode74
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode75
          else
            if i < 27 then
              resNode76
            else
              resNode77
        else
          if i < 29 then
            resNode78
          else
            if i < 30 then
              resNode79
            else
              resNode80
      else
        if i < 34 then
          if i < 32 then
            resNode81
          else
            if i < 33 then
              resNode82
            else
              resNode83
        else
          if i < 35 then
            resNode84
          else
            if i < 36 then
              resNode85
            else
              resNode86
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode87
          else
            if i < 39 then
              resNode88
            else
              resNode89
        else
          if i < 41 then
            resNode90
          else
            if i < 42 then
              resNode91
            else
              resNode92
      else
        if i < 46 then
          if i < 44 then
            resNode93
          else
            if i < 45 then
              resNode94
            else
              resNode95
        else
          if i < 48 then
            if i < 47 then
              resNode96
            else
              resNode97
          else
            if i < 49 then
              resNode98
            else
              resNode99

/-- For `i < 50`, node `50 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG1 i`. -/
theorem resShard1_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (50 + i))
      (fun v ↦ residualKernel.profStage1 v (50 + i)) (50 + i) (resNodeLitG1 i) = true := by
  interval_cases i
  · exact resNode50_check
  · exact resNode51_check
  · exact resNode52_check
  · exact resNode53_check
  · exact resNode54_check
  · exact resNode55_check
  · exact resNode56_check
  · exact resNode57_check
  · exact resNode58_check
  · exact resNode59_check
  · exact resNode60_check
  · exact resNode61_check
  · exact resNode62_check
  · exact resNode63_check
  · exact resNode64_check
  · exact resNode65_check
  · exact resNode66_check
  · exact resNode67_check
  · exact resNode68_check
  · exact resNode69_check
  · exact resNode70_check
  · exact resNode71_check
  · exact resNode72_check
  · exact resNode73_check
  · exact resNode74_check
  · exact resNode75_check
  · exact resNode76_check
  · exact resNode77_check
  · exact resNode78_check
  · exact resNode79_check
  · exact resNode80_check
  · exact resNode81_check
  · exact resNode82_check
  · exact resNode83_check
  · exact resNode84_check
  · exact resNode85_check
  · exact resNode86_check
  · exact resNode87_check
  · exact resNode88_check
  · exact resNode89_check
  · exact resNode90_check
  · exact resNode91_check
  · exact resNode92_check
  · exact resNode93_check
  · exact resNode94_check
  · exact resNode95_check
  · exact resNode96_check
  · exact resNode97_check
  · exact resNode98_check
  · exact resNode99_check

end NavierStokes.Nonuniqueness.Determinant
