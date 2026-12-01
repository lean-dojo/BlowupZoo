/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 450 to 479

For every node `j` of this range, `nodeLit450` to `nodeLit479` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `450`. -/
def nodeLit450 : ℕ := precomputed% 26775 0xaf5d589ecf8e2233
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 450)
    (fun v ↦ residualKernel.profStage1 v 450) 450)

/-- The check of the node `450`. -/
theorem nodeLit450_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 450)
      (fun v ↦ residualKernel.profStage1 v 450) 450 nodeLit450 = true := by
  decide +kernel

/-- The packed pairings at the node `451`. -/
def nodeLit451 : ℕ := precomputed% 26775 0x7b7ee80ec9524c30
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 451)
    (fun v ↦ residualKernel.profStage1 v 451) 451)

/-- The check of the node `451`. -/
theorem nodeLit451_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 451)
      (fun v ↦ residualKernel.profStage1 v 451) 451 nodeLit451 = true := by
  decide +kernel

/-- The packed pairings at the node `452`. -/
def nodeLit452 : ℕ := precomputed% 26775 0x1b4887244953c79d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 452)
    (fun v ↦ residualKernel.profStage1 v 452) 452)

/-- The check of the node `452`. -/
theorem nodeLit452_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 452)
      (fun v ↦ residualKernel.profStage1 v 452) 452 nodeLit452 = true := by
  decide +kernel

/-- The packed pairings at the node `453`. -/
def nodeLit453 : ℕ := precomputed% 26775 0x4f1a12551a0ecbd7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 453)
    (fun v ↦ residualKernel.profStage1 v 453) 453)

/-- The check of the node `453`. -/
theorem nodeLit453_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 453)
      (fun v ↦ residualKernel.profStage1 v 453) 453 nodeLit453 = true := by
  decide +kernel

/-- The packed pairings at the node `454`. -/
def nodeLit454 : ℕ := precomputed% 26775 0xc209e2cbc9dfa952
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 454)
    (fun v ↦ residualKernel.profStage1 v 454) 454)

/-- The check of the node `454`. -/
theorem nodeLit454_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 454)
      (fun v ↦ residualKernel.profStage1 v 454) 454 nodeLit454 = true := by
  decide +kernel

/-- The packed pairings at the node `455`. -/
def nodeLit455 : ℕ := precomputed% 26775 0xe398657af7e05231
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 455)
    (fun v ↦ residualKernel.profStage1 v 455) 455)

/-- The check of the node `455`. -/
theorem nodeLit455_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 455)
      (fun v ↦ residualKernel.profStage1 v 455) 455 nodeLit455 = true := by
  decide +kernel

/-- The packed pairings at the node `456`. -/
def nodeLit456 : ℕ := precomputed% 26775 0xcd396853670cc1d8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 456)
    (fun v ↦ residualKernel.profStage1 v 456) 456)

/-- The check of the node `456`. -/
theorem nodeLit456_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 456)
      (fun v ↦ residualKernel.profStage1 v 456) 456 nodeLit456 = true := by
  decide +kernel

/-- The packed pairings at the node `457`. -/
def nodeLit457 : ℕ := precomputed% 26775 0x8f0902d23bdb5f88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 457)
    (fun v ↦ residualKernel.profStage1 v 457) 457)

/-- The check of the node `457`. -/
theorem nodeLit457_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 457)
      (fun v ↦ residualKernel.profStage1 v 457) 457 nodeLit457 = true := by
  decide +kernel

/-- The packed pairings at the node `458`. -/
def nodeLit458 : ℕ := precomputed% 26775 0x27652defb1d159d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 458)
    (fun v ↦ residualKernel.profStage1 v 458) 458)

/-- The check of the node `458`. -/
theorem nodeLit458_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 458)
      (fun v ↦ residualKernel.profStage1 v 458) 458 nodeLit458 = true := by
  decide +kernel

/-- The packed pairings at the node `459`. -/
def nodeLit459 : ℕ := precomputed% 26775 0xc48688f811c6a814
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 459)
    (fun v ↦ residualKernel.profStage1 v 459) 459)

/-- The check of the node `459`. -/
theorem nodeLit459_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 459)
      (fun v ↦ residualKernel.profStage1 v 459) 459 nodeLit459 = true := by
  decide +kernel

/-- The packed pairings at the node `460`. -/
def nodeLit460 : ℕ := precomputed% 26775 0x300fdb32bc24b890
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 460)
    (fun v ↦ residualKernel.profStage1 v 460) 460)

/-- The check of the node `460`. -/
theorem nodeLit460_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 460)
      (fun v ↦ residualKernel.profStage1 v 460) 460 nodeLit460 = true := by
  decide +kernel

/-- The packed pairings at the node `461`. -/
def nodeLit461 : ℕ := precomputed% 26775 0x870a594389eead2d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 461)
    (fun v ↦ residualKernel.profStage1 v 461) 461)

/-- The check of the node `461`. -/
theorem nodeLit461_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 461)
      (fun v ↦ residualKernel.profStage1 v 461) 461 nodeLit461 = true := by
  decide +kernel

/-- The packed pairings at the node `462`. -/
def nodeLit462 : ℕ := precomputed% 26775 0xd46540d10b703cb0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 462)
    (fun v ↦ residualKernel.profStage1 v 462) 462)

/-- The check of the node `462`. -/
theorem nodeLit462_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 462)
      (fun v ↦ residualKernel.profStage1 v 462) 462 nodeLit462 = true := by
  decide +kernel

/-- The packed pairings at the node `463`. -/
def nodeLit463 : ℕ := precomputed% 26775 0xe3cec6c65def905e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 463)
    (fun v ↦ residualKernel.profStage1 v 463) 463)

/-- The check of the node `463`. -/
theorem nodeLit463_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 463)
      (fun v ↦ residualKernel.profStage1 v 463) 463 nodeLit463 = true := by
  decide +kernel

/-- The packed pairings at the node `464`. -/
def nodeLit464 : ℕ := precomputed% 26775 0x1385a7f1e7684c24
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 464)
    (fun v ↦ residualKernel.profStage1 v 464) 464)

/-- The check of the node `464`. -/
theorem nodeLit464_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 464)
      (fun v ↦ residualKernel.profStage1 v 464) 464 nodeLit464 = true := by
  decide +kernel

/-- The packed pairings at the node `465`. -/
def nodeLit465 : ℕ := precomputed% 26775 0xc31cea054fb1bfd0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 465)
    (fun v ↦ residualKernel.profStage1 v 465) 465)

/-- The check of the node `465`. -/
theorem nodeLit465_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 465)
      (fun v ↦ residualKernel.profStage1 v 465) 465 nodeLit465 = true := by
  decide +kernel

/-- The packed pairings at the node `466`. -/
def nodeLit466 : ℕ := precomputed% 26775 0xad03481deba05b8e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 466)
    (fun v ↦ residualKernel.profStage1 v 466) 466)

/-- The check of the node `466`. -/
theorem nodeLit466_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 466)
      (fun v ↦ residualKernel.profStage1 v 466) 466 nodeLit466 = true := by
  decide +kernel

/-- The packed pairings at the node `467`. -/
def nodeLit467 : ℕ := precomputed% 26775 0x55f34e5f9c123a97
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 467)
    (fun v ↦ residualKernel.profStage1 v 467) 467)

/-- The check of the node `467`. -/
theorem nodeLit467_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 467)
      (fun v ↦ residualKernel.profStage1 v 467) 467 nodeLit467 = true := by
  decide +kernel

/-- The packed pairings at the node `468`. -/
def nodeLit468 : ℕ := precomputed% 26775 0xd77324112a18add9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 468)
    (fun v ↦ residualKernel.profStage1 v 468) 468)

/-- The check of the node `468`. -/
theorem nodeLit468_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 468)
      (fun v ↦ residualKernel.profStage1 v 468) 468 nodeLit468 = true := by
  decide +kernel

/-- The packed pairings at the node `469`. -/
def nodeLit469 : ℕ := precomputed% 26775 0x6f653e635bedb550
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 469)
    (fun v ↦ residualKernel.profStage1 v 469) 469)

/-- The check of the node `469`. -/
theorem nodeLit469_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 469)
      (fun v ↦ residualKernel.profStage1 v 469) 469 nodeLit469 = true := by
  decide +kernel

/-- The packed pairings at the node `470`. -/
def nodeLit470 : ℕ := precomputed% 26775 0xb35ec3d513bef0a0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 470)
    (fun v ↦ residualKernel.profStage1 v 470) 470)

/-- The check of the node `470`. -/
theorem nodeLit470_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 470)
      (fun v ↦ residualKernel.profStage1 v 470) 470 nodeLit470 = true := by
  decide +kernel

/-- The packed pairings at the node `471`. -/
def nodeLit471 : ℕ := precomputed% 26775 0xb7715fef368222d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 471)
    (fun v ↦ residualKernel.profStage1 v 471) 471)

/-- The check of the node `471`. -/
theorem nodeLit471_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 471)
      (fun v ↦ residualKernel.profStage1 v 471) 471 nodeLit471 = true := by
  decide +kernel

/-- The packed pairings at the node `472`. -/
def nodeLit472 : ℕ := precomputed% 26775 0xc70c643ea9cd5f54
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 472)
    (fun v ↦ residualKernel.profStage1 v 472) 472)

/-- The check of the node `472`. -/
theorem nodeLit472_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 472)
      (fun v ↦ residualKernel.profStage1 v 472) 472 nodeLit472 = true := by
  decide +kernel

/-- The packed pairings at the node `473`. -/
def nodeLit473 : ℕ := precomputed% 26775 0x43fcc88d87c81ead
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 473)
    (fun v ↦ residualKernel.profStage1 v 473) 473)

/-- The check of the node `473`. -/
theorem nodeLit473_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 473)
      (fun v ↦ residualKernel.profStage1 v 473) 473 nodeLit473 = true := by
  decide +kernel

/-- The packed pairings at the node `474`. -/
def nodeLit474 : ℕ := precomputed% 26775 0x249325a27c007092
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 474)
    (fun v ↦ residualKernel.profStage1 v 474) 474)

/-- The check of the node `474`. -/
theorem nodeLit474_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 474)
      (fun v ↦ residualKernel.profStage1 v 474) 474 nodeLit474 = true := by
  decide +kernel

/-- The packed pairings at the node `475`. -/
def nodeLit475 : ℕ := precomputed% 26775 0x49c9df08da0c0106
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 475)
    (fun v ↦ residualKernel.profStage1 v 475) 475)

/-- The check of the node `475`. -/
theorem nodeLit475_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 475)
      (fun v ↦ residualKernel.profStage1 v 475) 475 nodeLit475 = true := by
  decide +kernel

/-- The packed pairings at the node `476`. -/
def nodeLit476 : ℕ := precomputed% 26775 0x3f576b579ef09730
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 476)
    (fun v ↦ residualKernel.profStage1 v 476) 476)

/-- The check of the node `476`. -/
theorem nodeLit476_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 476)
      (fun v ↦ residualKernel.profStage1 v 476) 476 nodeLit476 = true := by
  decide +kernel

/-- The packed pairings at the node `477`. -/
def nodeLit477 : ℕ := precomputed% 26775 0xcd8a6f74b685d08c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 477)
    (fun v ↦ residualKernel.profStage1 v 477) 477)

/-- The check of the node `477`. -/
theorem nodeLit477_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 477)
      (fun v ↦ residualKernel.profStage1 v 477) 477 nodeLit477 = true := by
  decide +kernel

/-- The packed pairings at the node `478`. -/
def nodeLit478 : ℕ := precomputed% 26775 0xb32fb34414d6b64b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 478)
    (fun v ↦ residualKernel.profStage1 v 478) 478)

/-- The check of the node `478`. -/
theorem nodeLit478_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 478)
      (fun v ↦ residualKernel.profStage1 v 478) 478 nodeLit478 = true := by
  decide +kernel

/-- The packed pairings at the node `479`. -/
def nodeLit479 : ℕ := precomputed% 26775 0xa3cd217f1f655a6f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 479)
    (fun v ↦ residualKernel.profStage1 v 479) 479)

/-- The check of the node `479`. -/
theorem nodeLit479_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 479)
      (fun v ↦ residualKernel.profStage1 v 479) 479 nodeLit479 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
