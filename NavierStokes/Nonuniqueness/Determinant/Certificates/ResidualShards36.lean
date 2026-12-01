/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Certificates.ResidualNodes.Nodes72
import Mathlib.Tactic.IntervalCases

/-!
# The residual node checks, nodes 1800 to 1806

The stored packed pairings of the node `1800 + i` (`resNodeLitG36 i`) and the checks of the nodes
1800 to 1806 (`Certificates/ResidualNodes/Nodes72` to `Nodes72`) in one statement. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

/-- The stored packed pairings of the node `1800 + i`. -/
def resNodeLitG36 (i : ℕ) : ℕ :=
  if i < 3 then
    if i < 1 then
      resNode1800
    else
      if i < 2 then
        resNode1801
      else
        resNode1802
  else
    if i < 5 then
      if i < 4 then
        resNode1803
      else
        resNode1804
    else
      if i < 6 then
        resNode1805
      else
        resNode1806

/-- For `i < 7`, node `1800 + i` satisfies the residual coefficient bounds, profile-series guards
and field guards for the stored first-stage vectors, and its packed pairings equal
`resNodeLitG36 i`. -/
theorem resShard36_check {i : ℕ} (hi : i < 7) :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v (1800 + i))
      (fun v ↦ residualKernel.profStage1 v (1800 + i)) (1800 + i) (resNodeLitG36 i) = true := by
  interval_cases i
  · exact resNode1800_check
  · exact resNode1801_check
  · exact resNode1802_check
  · exact resNode1803_check
  · exact resNode1804_check
  · exact resNode1805_check
  · exact resNode1806_check

end NavierStokes.Nonuniqueness.Determinant
