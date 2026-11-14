/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes8
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes9

/-!
# The residual node checks of the upper family, nodes 120 to 149

The stored packed pairings of the node `120 + i` (`nodeLitG4 i`) and the checks of the nodes 120 to
149 (`ResidualNodes.Nodes8` to `Nodes9`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `120 + i`. -/
def nodeLitG4 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit120
        else
          if i < 2 then
            nodeLit121
          else
            nodeLit122
      else
        if i < 5 then
          if i < 4 then
            nodeLit123
          else
            nodeLit124
        else
          if i < 6 then
            nodeLit125
          else
            nodeLit126
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit127
          else
            nodeLit128
        else
          if i < 10 then
            nodeLit129
          else
            nodeLit130
      else
        if i < 13 then
          if i < 12 then
            nodeLit131
          else
            nodeLit132
        else
          if i < 14 then
            nodeLit133
          else
            nodeLit134
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit135
        else
          if i < 17 then
            nodeLit136
          else
            nodeLit137
      else
        if i < 20 then
          if i < 19 then
            nodeLit138
          else
            nodeLit139
        else
          if i < 21 then
            nodeLit140
          else
            nodeLit141
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit142
          else
            nodeLit143
        else
          if i < 25 then
            nodeLit144
          else
            nodeLit145
      else
        if i < 28 then
          if i < 27 then
            nodeLit146
          else
            nodeLit147
        else
          if i < 29 then
            nodeLit148
          else
            nodeLit149

/-- The checks of the nodes `120` to `149`. -/
theorem shard4_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (120 + i))
      (fun v ↦ residualKernel.profStage1 v (120 + i)) (120 + i) (nodeLitG4 i) = true := by
  interval_cases i
  · exact nodeLit120_check
  · exact nodeLit121_check
  · exact nodeLit122_check
  · exact nodeLit123_check
  · exact nodeLit124_check
  · exact nodeLit125_check
  · exact nodeLit126_check
  · exact nodeLit127_check
  · exact nodeLit128_check
  · exact nodeLit129_check
  · exact nodeLit130_check
  · exact nodeLit131_check
  · exact nodeLit132_check
  · exact nodeLit133_check
  · exact nodeLit134_check
  · exact nodeLit135_check
  · exact nodeLit136_check
  · exact nodeLit137_check
  · exact nodeLit138_check
  · exact nodeLit139_check
  · exact nodeLit140_check
  · exact nodeLit141_check
  · exact nodeLit142_check
  · exact nodeLit143_check
  · exact nodeLit144_check
  · exact nodeLit145_check
  · exact nodeLit146_check
  · exact nodeLit147_check
  · exact nodeLit148_check
  · exact nodeLit149_check

end NavierStokes.Nonuniqueness.Shifted.Upper
