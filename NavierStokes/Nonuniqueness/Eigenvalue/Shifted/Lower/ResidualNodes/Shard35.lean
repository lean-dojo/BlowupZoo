/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes70
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes71

/-!
# The residual node checks of the lower family, nodes 1050 to 1079

The stored packed pairings of the node `1050 + i` (`nodeLitG35 i`) and the checks of the nodes 1050
to 1079 (`ResidualNodes.Nodes70` to `Nodes71`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1050 + i`. -/
def nodeLitG35 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit1050
        else
          if i < 2 then
            nodeLit1051
          else
            nodeLit1052
      else
        if i < 5 then
          if i < 4 then
            nodeLit1053
          else
            nodeLit1054
        else
          if i < 6 then
            nodeLit1055
          else
            nodeLit1056
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit1057
          else
            nodeLit1058
        else
          if i < 10 then
            nodeLit1059
          else
            nodeLit1060
      else
        if i < 13 then
          if i < 12 then
            nodeLit1061
          else
            nodeLit1062
        else
          if i < 14 then
            nodeLit1063
          else
            nodeLit1064
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit1065
        else
          if i < 17 then
            nodeLit1066
          else
            nodeLit1067
      else
        if i < 20 then
          if i < 19 then
            nodeLit1068
          else
            nodeLit1069
        else
          if i < 21 then
            nodeLit1070
          else
            nodeLit1071
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit1072
          else
            nodeLit1073
        else
          if i < 25 then
            nodeLit1074
          else
            nodeLit1075
      else
        if i < 28 then
          if i < 27 then
            nodeLit1076
          else
            nodeLit1077
        else
          if i < 29 then
            nodeLit1078
          else
            nodeLit1079

/-- The checks of the nodes `1050` to `1079`. -/
theorem shard35_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1050 + i))
      (fun v ↦ residualKernel.profStage1 v (1050 + i)) (1050 + i) (nodeLitG35 i) = true := by
  interval_cases i
  · exact nodeLit1050_check
  · exact nodeLit1051_check
  · exact nodeLit1052_check
  · exact nodeLit1053_check
  · exact nodeLit1054_check
  · exact nodeLit1055_check
  · exact nodeLit1056_check
  · exact nodeLit1057_check
  · exact nodeLit1058_check
  · exact nodeLit1059_check
  · exact nodeLit1060_check
  · exact nodeLit1061_check
  · exact nodeLit1062_check
  · exact nodeLit1063_check
  · exact nodeLit1064_check
  · exact nodeLit1065_check
  · exact nodeLit1066_check
  · exact nodeLit1067_check
  · exact nodeLit1068_check
  · exact nodeLit1069_check
  · exact nodeLit1070_check
  · exact nodeLit1071_check
  · exact nodeLit1072_check
  · exact nodeLit1073_check
  · exact nodeLit1074_check
  · exact nodeLit1075_check
  · exact nodeLit1076_check
  · exact nodeLit1077_check
  · exact nodeLit1078_check
  · exact nodeLit1079_check

end NavierStokes.Nonuniqueness.Shifted.Lower
