/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Certificates.Nodes.Nodes72
import Mathlib.Tactic.IntervalCases

/-!
# The even residual node checks, nodes 1800 to 1806

The stored packed pairings of the node `1800 + i` (`evNodeLitG36 i`) and the checks of the nodes
1800 to 1806 in one statement. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The stored packed pairings of the node `1800 + i`. -/
def evNodeLitG36 (i : ℕ) : ℕ :=
  if i < 3 then
    if i < 1 then
      evNode1800
    else
      if i < 2 then
        evNode1801
      else
        evNode1802
  else
    if i < 5 then
      if i < 4 then
        evNode1803
      else
        evNode1804
    else
      if i < 6 then
        evNode1805
      else
        evNode1806

/-- For `i < 7`, the stored values of node `1800 + i` pass the even residual node check: the
coefficient bounds and the profile series and field guards hold, and the packed node values equal
`evNodeLitG36 i`. -/
theorem evShard36_check {i : ℕ} (hi : i < 7) :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v (1800 + i))
      (fun v ↦ evenKernel.profStage1 v (1800 + i)) (1800 + i) (evNodeLitG36 i) = true := by
  interval_cases i
  · exact evNode1800_check
  · exact evNode1801_check
  · exact evNode1802_check
  · exact evNode1803_check
  · exact evNode1804_check
  · exact evNode1805_check
  · exact evNode1806_check

end NavierStokes.Nonuniqueness.EvenResidual
