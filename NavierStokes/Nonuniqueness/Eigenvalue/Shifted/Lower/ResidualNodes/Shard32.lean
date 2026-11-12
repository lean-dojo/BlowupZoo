/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes64
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes65

/-!
# The residual node checks of the lower family, nodes 960 to 989

The stored packed pairings of the node `960 + i` (`nodeLitG32 i`) and the checks of the nodes 960 to
989 (`ResidualNodes.Nodes64` to `Nodes65`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `960 + i`. -/
def nodeLitG32 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit960
        else
          if i < 2 then
            nodeLit961
          else
            nodeLit962
      else
        if i < 5 then
          if i < 4 then
            nodeLit963
          else
            nodeLit964
        else
          if i < 6 then
            nodeLit965
          else
            nodeLit966
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit967
          else
            nodeLit968
        else
          if i < 10 then
            nodeLit969
          else
            nodeLit970
      else
        if i < 13 then
          if i < 12 then
            nodeLit971
          else
            nodeLit972
        else
          if i < 14 then
            nodeLit973
          else
            nodeLit974
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit975
        else
          if i < 17 then
            nodeLit976
          else
            nodeLit977
      else
        if i < 20 then
          if i < 19 then
            nodeLit978
          else
            nodeLit979
        else
          if i < 21 then
            nodeLit980
          else
            nodeLit981
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit982
          else
            nodeLit983
        else
          if i < 25 then
            nodeLit984
          else
            nodeLit985
      else
        if i < 28 then
          if i < 27 then
            nodeLit986
          else
            nodeLit987
        else
          if i < 29 then
            nodeLit988
          else
            nodeLit989

/-- The checks of the nodes `960` to `989`. -/
theorem shard32_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (960 + i))
      (fun v ↦ residualKernel.profStage1 v (960 + i)) (960 + i) (nodeLitG32 i) = true := by
  interval_cases i
  · exact nodeLit960_check
  · exact nodeLit961_check
  · exact nodeLit962_check
  · exact nodeLit963_check
  · exact nodeLit964_check
  · exact nodeLit965_check
  · exact nodeLit966_check
  · exact nodeLit967_check
  · exact nodeLit968_check
  · exact nodeLit969_check
  · exact nodeLit970_check
  · exact nodeLit971_check
  · exact nodeLit972_check
  · exact nodeLit973_check
  · exact nodeLit974_check
  · exact nodeLit975_check
  · exact nodeLit976_check
  · exact nodeLit977_check
  · exact nodeLit978_check
  · exact nodeLit979_check
  · exact nodeLit980_check
  · exact nodeLit981_check
  · exact nodeLit982_check
  · exact nodeLit983_check
  · exact nodeLit984_check
  · exact nodeLit985_check
  · exact nodeLit986_check
  · exact nodeLit987_check
  · exact nodeLit988_check
  · exact nodeLit989_check

end NavierStokes.Nonuniqueness.Shifted.Lower
