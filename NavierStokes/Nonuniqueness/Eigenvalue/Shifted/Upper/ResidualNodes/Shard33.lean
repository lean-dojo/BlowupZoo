/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes66
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes67

/-!
# The residual node checks of the upper family, nodes 990 to 1019

The stored packed pairings of the node `990 + i` (`nodeLitG33 i`) and the checks of the nodes 990 to
1019 (`ResidualNodes.Nodes66` to `Nodes67`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `990 + i`. -/
def nodeLitG33 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit990
        else
          if i < 2 then
            nodeLit991
          else
            nodeLit992
      else
        if i < 5 then
          if i < 4 then
            nodeLit993
          else
            nodeLit994
        else
          if i < 6 then
            nodeLit995
          else
            nodeLit996
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit997
          else
            nodeLit998
        else
          if i < 10 then
            nodeLit999
          else
            nodeLit1000
      else
        if i < 13 then
          if i < 12 then
            nodeLit1001
          else
            nodeLit1002
        else
          if i < 14 then
            nodeLit1003
          else
            nodeLit1004
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1005
        else
          if i < 17 then
            nodeLit1006
          else
            nodeLit1007
      else
        if i < 20 then
          if i < 19 then
            nodeLit1008
          else
            nodeLit1009
        else
          if i < 21 then
            nodeLit1010
          else
            nodeLit1011
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1012
          else
            nodeLit1013
        else
          if i < 25 then
            nodeLit1014
          else
            nodeLit1015
      else
        if i < 28 then
          if i < 27 then
            nodeLit1016
          else
            nodeLit1017
        else
          if i < 29 then
            nodeLit1018
          else
            nodeLit1019

/-- The checks of the nodes `990` to `1019`. -/
theorem shard33_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (990 + i))
      (fun v ↦ residualKernel.profStage1 v (990 + i)) (990 + i) (nodeLitG33 i) = true := by
  interval_cases i
  · exact nodeLit990_check
  · exact nodeLit991_check
  · exact nodeLit992_check
  · exact nodeLit993_check
  · exact nodeLit994_check
  · exact nodeLit995_check
  · exact nodeLit996_check
  · exact nodeLit997_check
  · exact nodeLit998_check
  · exact nodeLit999_check
  · exact nodeLit1000_check
  · exact nodeLit1001_check
  · exact nodeLit1002_check
  · exact nodeLit1003_check
  · exact nodeLit1004_check
  · exact nodeLit1005_check
  · exact nodeLit1006_check
  · exact nodeLit1007_check
  · exact nodeLit1008_check
  · exact nodeLit1009_check
  · exact nodeLit1010_check
  · exact nodeLit1011_check
  · exact nodeLit1012_check
  · exact nodeLit1013_check
  · exact nodeLit1014_check
  · exact nodeLit1015_check
  · exact nodeLit1016_check
  · exact nodeLit1017_check
  · exact nodeLit1018_check
  · exact nodeLit1019_check

end NavierStokes.Nonuniqueness.Shifted.Upper
