/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes4
public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes5
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 100 to 149

The stored packed pairings of the node `100 + i` (`resNodeLitG2 i`) and the checks of the nodes 100
to 149 (`Certificates/ResidualNodes/Nodes4` to `Nodes5`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `100 + i`. -/
def resNodeLitG2 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            resNode100
          else
            if i < 2 then
              resNode101
            else
              resNode102
        else
          if i < 4 then
            resNode103
          else
            if i < 5 then
              resNode104
            else
              resNode105
      else
        if i < 9 then
          if i < 7 then
            resNode106
          else
            if i < 8 then
              resNode107
            else
              resNode108
        else
          if i < 10 then
            resNode109
          else
            if i < 11 then
              resNode110
            else
              resNode111
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            resNode112
          else
            if i < 14 then
              resNode113
            else
              resNode114
        else
          if i < 16 then
            resNode115
          else
            if i < 17 then
              resNode116
            else
              resNode117
      else
        if i < 21 then
          if i < 19 then
            resNode118
          else
            if i < 20 then
              resNode119
            else
              resNode120
        else
          if i < 23 then
            if i < 22 then
              resNode121
            else
              resNode122
          else
            if i < 24 then
              resNode123
            else
              resNode124
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            resNode125
          else
            if i < 27 then
              resNode126
            else
              resNode127
        else
          if i < 29 then
            resNode128
          else
            if i < 30 then
              resNode129
            else
              resNode130
      else
        if i < 34 then
          if i < 32 then
            resNode131
          else
            if i < 33 then
              resNode132
            else
              resNode133
        else
          if i < 35 then
            resNode134
          else
            if i < 36 then
              resNode135
            else
              resNode136
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            resNode137
          else
            if i < 39 then
              resNode138
            else
              resNode139
        else
          if i < 41 then
            resNode140
          else
            if i < 42 then
              resNode141
            else
              resNode142
      else
        if i < 46 then
          if i < 44 then
            resNode143
          else
            if i < 45 then
              resNode144
            else
              resNode145
        else
          if i < 48 then
            if i < 47 then
              resNode146
            else
              resNode147
          else
            if i < 49 then
              resNode148
            else
              resNode149

/-- For `i < 50`, node `100 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG2 i`. -/
theorem resShard2_check {i : ℕ} (hi : i < 50) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (100 + i))
      (fun v ↦ residualKernel.profStage1 v (100 + i)) (100 + i) (resNodeLitG2 i) = true := by
  interval_cases i
  · exact resNode100_check
  · exact resNode101_check
  · exact resNode102_check
  · exact resNode103_check
  · exact resNode104_check
  · exact resNode105_check
  · exact resNode106_check
  · exact resNode107_check
  · exact resNode108_check
  · exact resNode109_check
  · exact resNode110_check
  · exact resNode111_check
  · exact resNode112_check
  · exact resNode113_check
  · exact resNode114_check
  · exact resNode115_check
  · exact resNode116_check
  · exact resNode117_check
  · exact resNode118_check
  · exact resNode119_check
  · exact resNode120_check
  · exact resNode121_check
  · exact resNode122_check
  · exact resNode123_check
  · exact resNode124_check
  · exact resNode125_check
  · exact resNode126_check
  · exact resNode127_check
  · exact resNode128_check
  · exact resNode129_check
  · exact resNode130_check
  · exact resNode131_check
  · exact resNode132_check
  · exact resNode133_check
  · exact resNode134_check
  · exact resNode135_check
  · exact resNode136_check
  · exact resNode137_check
  · exact resNode138_check
  · exact resNode139_check
  · exact resNode140_check
  · exact resNode141_check
  · exact resNode142_check
  · exact resNode143_check
  · exact resNode144_check
  · exact resNode145_check
  · exact resNode146_check
  · exact resNode147_check
  · exact resNode148_check
  · exact resNode149_check

end NavierStokes.Nonuniqueness.Determinant
