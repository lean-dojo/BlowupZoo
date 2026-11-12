/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes50
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes51

/-!
# The residual node checks of the upper family, nodes 750 to 779

The stored packed pairings of the node `750 + i` (`nodeLitG25 i`) and the checks of the nodes 750 to
779 (`ResidualNodes.Nodes50` to `Nodes51`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `750 + i`. -/
def nodeLitG25 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit750
        else
          if i < 2 then
            nodeLit751
          else
            nodeLit752
      else
        if i < 5 then
          if i < 4 then
            nodeLit753
          else
            nodeLit754
        else
          if i < 6 then
            nodeLit755
          else
            nodeLit756
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit757
          else
            nodeLit758
        else
          if i < 10 then
            nodeLit759
          else
            nodeLit760
      else
        if i < 13 then
          if i < 12 then
            nodeLit761
          else
            nodeLit762
        else
          if i < 14 then
            nodeLit763
          else
            nodeLit764
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit765
        else
          if i < 17 then
            nodeLit766
          else
            nodeLit767
      else
        if i < 20 then
          if i < 19 then
            nodeLit768
          else
            nodeLit769
        else
          if i < 21 then
            nodeLit770
          else
            nodeLit771
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit772
          else
            nodeLit773
        else
          if i < 25 then
            nodeLit774
          else
            nodeLit775
      else
        if i < 28 then
          if i < 27 then
            nodeLit776
          else
            nodeLit777
        else
          if i < 29 then
            nodeLit778
          else
            nodeLit779

/-- The checks of the nodes `750` to `779`. -/
theorem shard25_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (750 + i))
      (fun v ↦ residualKernel.profStage1 v (750 + i)) (750 + i) (nodeLitG25 i) = true := by
  interval_cases i
  · exact nodeLit750_check
  · exact nodeLit751_check
  · exact nodeLit752_check
  · exact nodeLit753_check
  · exact nodeLit754_check
  · exact nodeLit755_check
  · exact nodeLit756_check
  · exact nodeLit757_check
  · exact nodeLit758_check
  · exact nodeLit759_check
  · exact nodeLit760_check
  · exact nodeLit761_check
  · exact nodeLit762_check
  · exact nodeLit763_check
  · exact nodeLit764_check
  · exact nodeLit765_check
  · exact nodeLit766_check
  · exact nodeLit767_check
  · exact nodeLit768_check
  · exact nodeLit769_check
  · exact nodeLit770_check
  · exact nodeLit771_check
  · exact nodeLit772_check
  · exact nodeLit773_check
  · exact nodeLit774_check
  · exact nodeLit775_check
  · exact nodeLit776_check
  · exact nodeLit777_check
  · exact nodeLit778_check
  · exact nodeLit779_check

end NavierStokes.Nonuniqueness.Shifted.Upper
