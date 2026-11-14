/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualNodes.Nodes120

/-!
# The residual node checks of the upper family, nodes 1800 to 1806

The stored packed pairings of the node `1800 + i` (`nodeLitG60 i`) and the checks of the nodes 1800
to 1806 (`ResidualNodes.Nodes120` to `Nodes120`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `1800 + i`. -/
def nodeLitG60 (i : ℕ) : ℕ :=
  if i < 3 then
    if i < 1 then
      nodeLit1800
    else
      if i < 2 then
        nodeLit1801
      else
        nodeLit1802
  else
    if i < 5 then
      if i < 4 then
        nodeLit1803
      else
        nodeLit1804
    else
      if i < 6 then
        nodeLit1805
      else
        nodeLit1806

/-- The checks of the nodes `1800` to `1806`. -/
theorem shard60_check {i : ℕ} (hi : i < 7) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (1800 + i))
      (fun v ↦ residualKernel.profStage1 v (1800 + i)) (1800 + i) (nodeLitG60 i) = true := by
  interval_cases i
  · exact nodeLit1800_check
  · exact nodeLit1801_check
  · exact nodeLit1802_check
  · exact nodeLit1803_check
  · exact nodeLit1804_check
  · exact nodeLit1805_check
  · exact nodeLit1806_check

end NavierStokes.Nonuniqueness.Shifted.Upper
