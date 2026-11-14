/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes1

/-!
# The residual node checks of the lower family, nodes 0 to 29

The stored packed pairings of the node `0 + i` (`nodeLitG0 i`) and the checks of the nodes 0 to 29
(`ResidualNodes.Nodes0` to `Nodes1`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `0 + i`. -/
def nodeLitG0 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit0
        else
          if i < 2 then
            nodeLit1
          else
            nodeLit2
      else
        if i < 5 then
          if i < 4 then
            nodeLit3
          else
            nodeLit4
        else
          if i < 6 then
            nodeLit5
          else
            nodeLit6
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit7
          else
            nodeLit8
        else
          if i < 10 then
            nodeLit9
          else
            nodeLit10
      else
        if i < 13 then
          if i < 12 then
            nodeLit11
          else
            nodeLit12
        else
          if i < 14 then
            nodeLit13
          else
            nodeLit14
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit15
        else
          if i < 17 then
            nodeLit16
          else
            nodeLit17
      else
        if i < 20 then
          if i < 19 then
            nodeLit18
          else
            nodeLit19
        else
          if i < 21 then
            nodeLit20
          else
            nodeLit21
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit22
          else
            nodeLit23
        else
          if i < 25 then
            nodeLit24
          else
            nodeLit25
      else
        if i < 28 then
          if i < 27 then
            nodeLit26
          else
            nodeLit27
        else
          if i < 29 then
            nodeLit28
          else
            nodeLit29

/-- The checks of the nodes `0` to `29`. -/
theorem shard0_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (0 + i))
      (fun v ↦ residualKernel.profStage1 v (0 + i)) (0 + i) (nodeLitG0 i) = true := by
  interval_cases i
  · exact nodeLit0_check
  · exact nodeLit1_check
  · exact nodeLit2_check
  · exact nodeLit3_check
  · exact nodeLit4_check
  · exact nodeLit5_check
  · exact nodeLit6_check
  · exact nodeLit7_check
  · exact nodeLit8_check
  · exact nodeLit9_check
  · exact nodeLit10_check
  · exact nodeLit11_check
  · exact nodeLit12_check
  · exact nodeLit13_check
  · exact nodeLit14_check
  · exact nodeLit15_check
  · exact nodeLit16_check
  · exact nodeLit17_check
  · exact nodeLit18_check
  · exact nodeLit19_check
  · exact nodeLit20_check
  · exact nodeLit21_check
  · exact nodeLit22_check
  · exact nodeLit23_check
  · exact nodeLit24_check
  · exact nodeLit25_check
  · exact nodeLit26_check
  · exact nodeLit27_check
  · exact nodeLit28_check
  · exact nodeLit29_check

end NavierStokes.Nonuniqueness.Shifted.Lower
