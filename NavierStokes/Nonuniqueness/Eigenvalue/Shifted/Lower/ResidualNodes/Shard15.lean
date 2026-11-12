/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes30
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualNodes.Nodes31

/-!
# The residual node checks of the lower family, nodes 450 to 479

The stored packed pairings of the node `450 + i` (`nodeLitG15 i`) and the checks of the nodes 450 to
479 (`ResidualNodes.Nodes30` to `Nodes31`) in one statement. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The stored packed pairings of the node `450 + i`. -/
def nodeLitG15 (i : ℕ) : ℕ :=
  if i < 15 then
    if i < 7 then
      if i < 3 then
        if i < 1 then
          nodeLit450
        else
          if i < 2 then
            nodeLit451
          else
            nodeLit452
      else
        if i < 5 then
          if i < 4 then
            nodeLit453
          else
            nodeLit454
        else
          if i < 6 then
            nodeLit455
          else
            nodeLit456
    else
      if i < 11 then
        if i < 9 then
          if i < 8 then
            nodeLit457
          else
            nodeLit458
        else
          if i < 10 then
            nodeLit459
          else
            nodeLit460
      else
        if i < 13 then
          if i < 12 then
            nodeLit461
          else
            nodeLit462
        else
          if i < 14 then
            nodeLit463
          else
            nodeLit464
  else
    if i < 22 then
      if i < 18 then
        if i < 16 then
          nodeLit465
        else
          if i < 17 then
            nodeLit466
          else
            nodeLit467
      else
        if i < 20 then
          if i < 19 then
            nodeLit468
          else
            nodeLit469
        else
          if i < 21 then
            nodeLit470
          else
            nodeLit471
    else
      if i < 26 then
        if i < 24 then
          if i < 23 then
            nodeLit472
          else
            nodeLit473
        else
          if i < 25 then
            nodeLit474
          else
            nodeLit475
      else
        if i < 28 then
          if i < 27 then
            nodeLit476
          else
            nodeLit477
        else
          if i < 29 then
            nodeLit478
          else
            nodeLit479

/-- The checks of the nodes `450` to `479`. -/
theorem shard15_check {i : ℕ} (hi : i < 30) :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v (450 + i))
      (fun v ↦ residualKernel.profStage1 v (450 + i)) (450 + i) (nodeLitG15 i) = true := by
  interval_cases i
  · exact nodeLit450_check
  · exact nodeLit451_check
  · exact nodeLit452_check
  · exact nodeLit453_check
  · exact nodeLit454_check
  · exact nodeLit455_check
  · exact nodeLit456_check
  · exact nodeLit457_check
  · exact nodeLit458_check
  · exact nodeLit459_check
  · exact nodeLit460_check
  · exact nodeLit461_check
  · exact nodeLit462_check
  · exact nodeLit463_check
  · exact nodeLit464_check
  · exact nodeLit465_check
  · exact nodeLit466_check
  · exact nodeLit467_check
  · exact nodeLit468_check
  · exact nodeLit469_check
  · exact nodeLit470_check
  · exact nodeLit471_check
  · exact nodeLit472_check
  · exact nodeLit473_check
  · exact nodeLit474_check
  · exact nodeLit475_check
  · exact nodeLit476_check
  · exact nodeLit477_check
  · exact nodeLit478_check
  · exact nodeLit479_check

end NavierStokes.Nonuniqueness.Shifted.Lower
