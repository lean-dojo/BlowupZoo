/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 450 to 464

For every node `j` of this range, `nodeLit450` to `nodeLit464` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `450`. -/
def nodeLit450 : ℕ := precomputed% 26775 0xd3e99126d66bfe62
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 450)
    (fun v ↦ residualKernel.profStage1 v 450) 450)

/-- The check of the node `450`. -/
theorem nodeLit450_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 450)
      (fun v ↦ residualKernel.profStage1 v 450) 450 nodeLit450 = true := by
  decide +kernel

/-- The packed pairings at the node `451`. -/
def nodeLit451 : ℕ := precomputed% 26775 0x5823288b64d031a2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 451)
    (fun v ↦ residualKernel.profStage1 v 451) 451)

/-- The check of the node `451`. -/
theorem nodeLit451_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 451)
      (fun v ↦ residualKernel.profStage1 v 451) 451 nodeLit451 = true := by
  decide +kernel

/-- The packed pairings at the node `452`. -/
def nodeLit452 : ℕ := precomputed% 26775 0x9f4833b75b3691bb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 452)
    (fun v ↦ residualKernel.profStage1 v 452) 452)

/-- The check of the node `452`. -/
theorem nodeLit452_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 452)
      (fun v ↦ residualKernel.profStage1 v 452) 452 nodeLit452 = true := by
  decide +kernel

/-- The packed pairings at the node `453`. -/
def nodeLit453 : ℕ := precomputed% 26775 0x8748bd7a8955fd03
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 453)
    (fun v ↦ residualKernel.profStage1 v 453) 453)

/-- The check of the node `453`. -/
theorem nodeLit453_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 453)
      (fun v ↦ residualKernel.profStage1 v 453) 453 nodeLit453 = true := by
  decide +kernel

/-- The packed pairings at the node `454`. -/
def nodeLit454 : ℕ := precomputed% 26775 0xfb0636393d80d543
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 454)
    (fun v ↦ residualKernel.profStage1 v 454) 454)

/-- The check of the node `454`. -/
theorem nodeLit454_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 454)
      (fun v ↦ residualKernel.profStage1 v 454) 454 nodeLit454 = true := by
  decide +kernel

/-- The packed pairings at the node `455`. -/
def nodeLit455 : ℕ := precomputed% 26775 0xf9a68006e3f00571
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 455)
    (fun v ↦ residualKernel.profStage1 v 455) 455)

/-- The check of the node `455`. -/
theorem nodeLit455_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 455)
      (fun v ↦ residualKernel.profStage1 v 455) 455 nodeLit455 = true := by
  decide +kernel

/-- The packed pairings at the node `456`. -/
def nodeLit456 : ℕ := precomputed% 26775 0xce66fe275ac0f68d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 456)
    (fun v ↦ residualKernel.profStage1 v 456) 456)

/-- The check of the node `456`. -/
theorem nodeLit456_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 456)
      (fun v ↦ residualKernel.profStage1 v 456) 456 nodeLit456 = true := by
  decide +kernel

/-- The packed pairings at the node `457`. -/
def nodeLit457 : ℕ := precomputed% 26775 0x3678c3ecbf805cdf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 457)
    (fun v ↦ residualKernel.profStage1 v 457) 457)

/-- The check of the node `457`. -/
theorem nodeLit457_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 457)
      (fun v ↦ residualKernel.profStage1 v 457) 457 nodeLit457 = true := by
  decide +kernel

/-- The packed pairings at the node `458`. -/
def nodeLit458 : ℕ := precomputed% 26775 0xd0fe0879c67d72b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 458)
    (fun v ↦ residualKernel.profStage1 v 458) 458)

/-- The check of the node `458`. -/
theorem nodeLit458_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 458)
      (fun v ↦ residualKernel.profStage1 v 458) 458 nodeLit458 = true := by
  decide +kernel

/-- The packed pairings at the node `459`. -/
def nodeLit459 : ℕ := precomputed% 26775 0x12aaecc9dfea1025
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 459)
    (fun v ↦ residualKernel.profStage1 v 459) 459)

/-- The check of the node `459`. -/
theorem nodeLit459_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 459)
      (fun v ↦ residualKernel.profStage1 v 459) 459 nodeLit459 = true := by
  decide +kernel

/-- The packed pairings at the node `460`. -/
def nodeLit460 : ℕ := precomputed% 26775 0x68e28b1930e27811
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 460)
    (fun v ↦ residualKernel.profStage1 v 460) 460)

/-- The check of the node `460`. -/
theorem nodeLit460_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 460)
      (fun v ↦ residualKernel.profStage1 v 460) 460 nodeLit460 = true := by
  decide +kernel

/-- The packed pairings at the node `461`. -/
def nodeLit461 : ℕ := precomputed% 26775 0xd648393c691de841
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 461)
    (fun v ↦ residualKernel.profStage1 v 461) 461)

/-- The check of the node `461`. -/
theorem nodeLit461_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 461)
      (fun v ↦ residualKernel.profStage1 v 461) 461 nodeLit461 = true := by
  decide +kernel

/-- The packed pairings at the node `462`. -/
def nodeLit462 : ℕ := precomputed% 26775 0x4460c17fb2edb3a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 462)
    (fun v ↦ residualKernel.profStage1 v 462) 462)

/-- The check of the node `462`. -/
theorem nodeLit462_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 462)
      (fun v ↦ residualKernel.profStage1 v 462) 462 nodeLit462 = true := by
  decide +kernel

/-- The packed pairings at the node `463`. -/
def nodeLit463 : ℕ := precomputed% 26775 0x279907d356b3af6c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 463)
    (fun v ↦ residualKernel.profStage1 v 463) 463)

/-- The check of the node `463`. -/
theorem nodeLit463_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 463)
      (fun v ↦ residualKernel.profStage1 v 463) 463 nodeLit463 = true := by
  decide +kernel

/-- The packed pairings at the node `464`. -/
def nodeLit464 : ℕ := precomputed% 26775 0xc928b1958c5a3543
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 464)
    (fun v ↦ residualKernel.profStage1 v 464) 464)

/-- The check of the node `464`. -/
theorem nodeLit464_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 464)
      (fun v ↦ residualKernel.profStage1 v 464) 464 nodeLit464 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
