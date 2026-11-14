/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes4
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes5

/-!
# The residual node checks of the lower family, nodes 60 to 89

The stored packed pairings of the node `60 + i` (`nodeLitG2 i`) and the checks of the nodes 60 to 89
(`ResidualNodes.Nodes4` to `Nodes5`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `60 + i`. -/
def nodeLitG2 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit60
        else
          if i < 2 then
            nodeLit61
          else
            nodeLit62
      else
        if i < 5 then
          if i < 4 then
            nodeLit63
          else
            nodeLit64
        else
          if i < 6 then
            nodeLit65
          else
            nodeLit66
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit67
          else
            nodeLit68
        else
          if i < 10 then
            nodeLit69
          else
            nodeLit70
      else
        if i < 13 then
          if i < 12 then
            nodeLit71
          else
            nodeLit72
        else
          if i < 14 then
            nodeLit73
          else
            nodeLit74
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit75
        else
          if i < 17 then
            nodeLit76
          else
            nodeLit77
      else
        if i < 20 then
          if i < 19 then
            nodeLit78
          else
            nodeLit79
        else
          if i < 21 then
            nodeLit80
          else
            nodeLit81
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit82
          else
            nodeLit83
        else
          if i < 25 then
            nodeLit84
          else
            nodeLit85
      else
        if i < 28 then
          if i < 27 then
            nodeLit86
          else
            nodeLit87
        else
          if i < 29 then
            nodeLit88
          else
            nodeLit89

/-- The checks of the nodes `60` to `89`. -/
theorem shard2_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (60 + i))
      (fun v ↦ residualKernel.profStage1 v (60 + i)) (60 + i) (nodeLitG2 i) = true := by
  interval_cases i
  · exact nodeLit60_check
  · exact nodeLit61_check
  · exact nodeLit62_check
  · exact nodeLit63_check
  · exact nodeLit64_check
  · exact nodeLit65_check
  · exact nodeLit66_check
  · exact nodeLit67_check
  · exact nodeLit68_check
  · exact nodeLit69_check
  · exact nodeLit70_check
  · exact nodeLit71_check
  · exact nodeLit72_check
  · exact nodeLit73_check
  · exact nodeLit74_check
  · exact nodeLit75_check
  · exact nodeLit76_check
  · exact nodeLit77_check
  · exact nodeLit78_check
  · exact nodeLit79_check
  · exact nodeLit80_check
  · exact nodeLit81_check
  · exact nodeLit82_check
  · exact nodeLit83_check
  · exact nodeLit84_check
  · exact nodeLit85_check
  · exact nodeLit86_check
  · exact nodeLit87_check
  · exact nodeLit88_check
  · exact nodeLit89_check

end NavierStokes.Nonuniqueness.Shifted.Lower
