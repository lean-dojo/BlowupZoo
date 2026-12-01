/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes4
public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes5
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 100 to 149

The stored packed pairings of the node `100 + i` (`evNodeLitG2 i`) and the checks of the nodes 100
to 149 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `100 + i`. -/
def evNodeLitG2 (i : ℕ) : ℕ :=
  if i < 25 then
    if i < 12 then
      if i < 6 then
        if i < 3 then
          if i < 1 then
            evNode100
          else
            if i < 2 then
              evNode101
            else
              evNode102
        else
          if i < 4 then
            evNode103
          else
            if i < 5 then
              evNode104
            else
              evNode105
      else
        if i < 9 then
          if i < 7 then
            evNode106
          else
            if i < 8 then
              evNode107
            else
              evNode108
        else
          if i < 10 then
            evNode109
          else
            if i < 11 then
              evNode110
            else
              evNode111
    else
      if i < 18 then
        if i < 15 then
          if i < 13 then
            evNode112
          else
            if i < 14 then
              evNode113
            else
              evNode114
        else
          if i < 16 then
            evNode115
          else
            if i < 17 then
              evNode116
            else
              evNode117
      else
        if i < 21 then
          if i < 19 then
            evNode118
          else
            if i < 20 then
              evNode119
            else
              evNode120
        else
          if i < 23 then
            if i < 22 then
              evNode121
            else
              evNode122
          else
            if i < 24 then
              evNode123
            else
              evNode124
  else
    if i < 37 then
      if i < 31 then
        if i < 28 then
          if i < 26 then
            evNode125
          else
            if i < 27 then
              evNode126
            else
              evNode127
        else
          if i < 29 then
            evNode128
          else
            if i < 30 then
              evNode129
            else
              evNode130
      else
        if i < 34 then
          if i < 32 then
            evNode131
          else
            if i < 33 then
              evNode132
            else
              evNode133
        else
          if i < 35 then
            evNode134
          else
            if i < 36 then
              evNode135
            else
              evNode136
    else
      if i < 43 then
        if i < 40 then
          if i < 38 then
            evNode137
          else
            if i < 39 then
              evNode138
            else
              evNode139
        else
          if i < 41 then
            evNode140
          else
            if i < 42 then
              evNode141
            else
              evNode142
      else
        if i < 46 then
          if i < 44 then
            evNode143
          else
            if i < 45 then
              evNode144
            else
              evNode145
        else
          if i < 48 then
            if i < 47 then
              evNode146
            else
              evNode147
          else
            if i < 49 then
              evNode148
            else
              evNode149

/-- For `i < 50`, the stored values of node `100 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG2 i`. -/
theorem evShard2_check {i : ℕ} (hi : i < 50) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (100 + i))
      (fun v ↦ evenKernel.profStage1 v (100 + i)) (100 + i) (evNodeLitG2 i) = true := by
  interval_cases i
  · exact evNode100_check
  · exact evNode101_check
  · exact evNode102_check
  · exact evNode103_check
  · exact evNode104_check
  · exact evNode105_check
  · exact evNode106_check
  · exact evNode107_check
  · exact evNode108_check
  · exact evNode109_check
  · exact evNode110_check
  · exact evNode111_check
  · exact evNode112_check
  · exact evNode113_check
  · exact evNode114_check
  · exact evNode115_check
  · exact evNode116_check
  · exact evNode117_check
  · exact evNode118_check
  · exact evNode119_check
  · exact evNode120_check
  · exact evNode121_check
  · exact evNode122_check
  · exact evNode123_check
  · exact evNode124_check
  · exact evNode125_check
  · exact evNode126_check
  · exact evNode127_check
  · exact evNode128_check
  · exact evNode129_check
  · exact evNode130_check
  · exact evNode131_check
  · exact evNode132_check
  · exact evNode133_check
  · exact evNode134_check
  · exact evNode135_check
  · exact evNode136_check
  · exact evNode137_check
  · exact evNode138_check
  · exact evNode139_check
  · exact evNode140_check
  · exact evNode141_check
  · exact evNode142_check
  · exact evNode143_check
  · exact evNode144_check
  · exact evNode145_check
  · exact evNode146_check
  · exact evNode147_check
  · exact evNode148_check
  · exact evNode149_check

end NavierStokes.Nonuniqueness.EvenResidual
