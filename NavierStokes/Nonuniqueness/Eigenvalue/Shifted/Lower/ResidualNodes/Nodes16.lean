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
# The residual pairings of the lower family at the nodes 480 to 509

For every node `j` of this range, `nodeLit480` to `nodeLit509` store the packed pairings of the 25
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

/-- The packed pairings at the node `480`. -/
def nodeLit480 : ℕ := precomputed% 26775 0xac32db84af8a1517
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 480)
    (fun v ↦ residualKernel.profStage1 v 480) 480)

/-- The check of the node `480`. -/
theorem nodeLit480_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 480)
      (fun v ↦ residualKernel.profStage1 v 480) 480 nodeLit480 = true := by
  decide +kernel

/-- The packed pairings at the node `481`. -/
def nodeLit481 : ℕ := precomputed% 26775 0x8d4529a0eda38e81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 481)
    (fun v ↦ residualKernel.profStage1 v 481) 481)

/-- The check of the node `481`. -/
theorem nodeLit481_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 481)
      (fun v ↦ residualKernel.profStage1 v 481) 481 nodeLit481 = true := by
  decide +kernel

/-- The packed pairings at the node `482`. -/
def nodeLit482 : ℕ := precomputed% 26775 0x08a6d0d9a6d51cc3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 482)
    (fun v ↦ residualKernel.profStage1 v 482) 482)

/-- The check of the node `482`. -/
theorem nodeLit482_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 482)
      (fun v ↦ residualKernel.profStage1 v 482) 482 nodeLit482 = true := by
  decide +kernel

/-- The packed pairings at the node `483`. -/
def nodeLit483 : ℕ := precomputed% 26775 0x50f0a490f8d54c72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 483)
    (fun v ↦ residualKernel.profStage1 v 483) 483)

/-- The check of the node `483`. -/
theorem nodeLit483_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 483)
      (fun v ↦ residualKernel.profStage1 v 483) 483 nodeLit483 = true := by
  decide +kernel

/-- The packed pairings at the node `484`. -/
def nodeLit484 : ℕ := precomputed% 26775 0xf2cdd12678747050
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 484)
    (fun v ↦ residualKernel.profStage1 v 484) 484)

/-- The check of the node `484`. -/
theorem nodeLit484_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 484)
      (fun v ↦ residualKernel.profStage1 v 484) 484 nodeLit484 = true := by
  decide +kernel

/-- The packed pairings at the node `485`. -/
def nodeLit485 : ℕ := precomputed% 26775 0x52f9ab7d5e3b112a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 485)
    (fun v ↦ residualKernel.profStage1 v 485) 485)

/-- The check of the node `485`. -/
theorem nodeLit485_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 485)
      (fun v ↦ residualKernel.profStage1 v 485) 485 nodeLit485 = true := by
  decide +kernel

/-- The packed pairings at the node `486`. -/
def nodeLit486 : ℕ := precomputed% 26775 0x25af51d2d57e212d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 486)
    (fun v ↦ residualKernel.profStage1 v 486) 486)

/-- The check of the node `486`. -/
theorem nodeLit486_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 486)
      (fun v ↦ residualKernel.profStage1 v 486) 486 nodeLit486 = true := by
  decide +kernel

/-- The packed pairings at the node `487`. -/
def nodeLit487 : ℕ := precomputed% 26775 0x0cdf375a910cc90d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 487)
    (fun v ↦ residualKernel.profStage1 v 487) 487)

/-- The check of the node `487`. -/
theorem nodeLit487_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 487)
      (fun v ↦ residualKernel.profStage1 v 487) 487 nodeLit487 = true := by
  decide +kernel

/-- The packed pairings at the node `488`. -/
def nodeLit488 : ℕ := precomputed% 26775 0x2f2a206b948ec80a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 488)
    (fun v ↦ residualKernel.profStage1 v 488) 488)

/-- The check of the node `488`. -/
theorem nodeLit488_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 488)
      (fun v ↦ residualKernel.profStage1 v 488) 488 nodeLit488 = true := by
  decide +kernel

/-- The packed pairings at the node `489`. -/
def nodeLit489 : ℕ := precomputed% 26775 0x4887e0a04cbfb48e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 489)
    (fun v ↦ residualKernel.profStage1 v 489) 489)

/-- The check of the node `489`. -/
theorem nodeLit489_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 489)
      (fun v ↦ residualKernel.profStage1 v 489) 489 nodeLit489 = true := by
  decide +kernel

/-- The packed pairings at the node `490`. -/
def nodeLit490 : ℕ := precomputed% 26775 0xc855083d5e1e0525
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 490)
    (fun v ↦ residualKernel.profStage1 v 490) 490)

/-- The check of the node `490`. -/
theorem nodeLit490_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 490)
      (fun v ↦ residualKernel.profStage1 v 490) 490 nodeLit490 = true := by
  decide +kernel

/-- The packed pairings at the node `491`. -/
def nodeLit491 : ℕ := precomputed% 26775 0xe890ace7c9988324
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 491)
    (fun v ↦ residualKernel.profStage1 v 491) 491)

/-- The check of the node `491`. -/
theorem nodeLit491_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 491)
      (fun v ↦ residualKernel.profStage1 v 491) 491 nodeLit491 = true := by
  decide +kernel

/-- The packed pairings at the node `492`. -/
def nodeLit492 : ℕ := precomputed% 26775 0x198fd18279b4b02c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 492)
    (fun v ↦ residualKernel.profStage1 v 492) 492)

/-- The check of the node `492`. -/
theorem nodeLit492_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 492)
      (fun v ↦ residualKernel.profStage1 v 492) 492 nodeLit492 = true := by
  decide +kernel

/-- The packed pairings at the node `493`. -/
def nodeLit493 : ℕ := precomputed% 26775 0x62a162df6093111a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 493)
    (fun v ↦ residualKernel.profStage1 v 493) 493)

/-- The check of the node `493`. -/
theorem nodeLit493_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 493)
      (fun v ↦ residualKernel.profStage1 v 493) 493 nodeLit493 = true := by
  decide +kernel

/-- The packed pairings at the node `494`. -/
def nodeLit494 : ℕ := precomputed% 26775 0xad1be936750d0acb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 494)
    (fun v ↦ residualKernel.profStage1 v 494) 494)

/-- The check of the node `494`. -/
theorem nodeLit494_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 494)
      (fun v ↦ residualKernel.profStage1 v 494) 494 nodeLit494 = true := by
  decide +kernel

/-- The packed pairings at the node `495`. -/
def nodeLit495 : ℕ := precomputed% 26775 0xc5ccc5dd8172368d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 495)
    (fun v ↦ residualKernel.profStage1 v 495) 495)

/-- The check of the node `495`. -/
theorem nodeLit495_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 495)
      (fun v ↦ residualKernel.profStage1 v 495) 495 nodeLit495 = true := by
  decide +kernel

/-- The packed pairings at the node `496`. -/
def nodeLit496 : ℕ := precomputed% 26775 0xc8828d2071abdb0c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 496)
    (fun v ↦ residualKernel.profStage1 v 496) 496)

/-- The check of the node `496`. -/
theorem nodeLit496_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 496)
      (fun v ↦ residualKernel.profStage1 v 496) 496 nodeLit496 = true := by
  decide +kernel

/-- The packed pairings at the node `497`. -/
def nodeLit497 : ℕ := precomputed% 26775 0x7206dbad336e0ed5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 497)
    (fun v ↦ residualKernel.profStage1 v 497) 497)

/-- The check of the node `497`. -/
theorem nodeLit497_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 497)
      (fun v ↦ residualKernel.profStage1 v 497) 497 nodeLit497 = true := by
  decide +kernel

/-- The packed pairings at the node `498`. -/
def nodeLit498 : ℕ := precomputed% 26775 0xaeae7d13274f0b64
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 498)
    (fun v ↦ residualKernel.profStage1 v 498) 498)

/-- The check of the node `498`. -/
theorem nodeLit498_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 498)
      (fun v ↦ residualKernel.profStage1 v 498) 498 nodeLit498 = true := by
  decide +kernel

/-- The packed pairings at the node `499`. -/
def nodeLit499 : ℕ := precomputed% 26775 0x55e22f9a9382a948
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 499)
    (fun v ↦ residualKernel.profStage1 v 499) 499)

/-- The check of the node `499`. -/
theorem nodeLit499_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 499)
      (fun v ↦ residualKernel.profStage1 v 499) 499 nodeLit499 = true := by
  decide +kernel

/-- The packed pairings at the node `500`. -/
def nodeLit500 : ℕ := precomputed% 26775 0x953caa0173c92ae2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 500)
    (fun v ↦ residualKernel.profStage1 v 500) 500)

/-- The check of the node `500`. -/
theorem nodeLit500_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 500)
      (fun v ↦ residualKernel.profStage1 v 500) 500 nodeLit500 = true := by
  decide +kernel

/-- The packed pairings at the node `501`. -/
def nodeLit501 : ℕ := precomputed% 26775 0x70c7508b8e8341b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 501)
    (fun v ↦ residualKernel.profStage1 v 501) 501)

/-- The check of the node `501`. -/
theorem nodeLit501_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 501)
      (fun v ↦ residualKernel.profStage1 v 501) 501 nodeLit501 = true := by
  decide +kernel

/-- The packed pairings at the node `502`. -/
def nodeLit502 : ℕ := precomputed% 26775 0x218763a721cd1150
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 502)
    (fun v ↦ residualKernel.profStage1 v 502) 502)

/-- The check of the node `502`. -/
theorem nodeLit502_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 502)
      (fun v ↦ residualKernel.profStage1 v 502) 502 nodeLit502 = true := by
  decide +kernel

/-- The packed pairings at the node `503`. -/
def nodeLit503 : ℕ := precomputed% 26775 0xda6e74c9798f580d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 503)
    (fun v ↦ residualKernel.profStage1 v 503) 503)

/-- The check of the node `503`. -/
theorem nodeLit503_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 503)
      (fun v ↦ residualKernel.profStage1 v 503) 503 nodeLit503 = true := by
  decide +kernel

/-- The packed pairings at the node `504`. -/
def nodeLit504 : ℕ := precomputed% 26775 0x3650045fdf402c0f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 504)
    (fun v ↦ residualKernel.profStage1 v 504) 504)

/-- The check of the node `504`. -/
theorem nodeLit504_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 504)
      (fun v ↦ residualKernel.profStage1 v 504) 504 nodeLit504 = true := by
  decide +kernel

/-- The packed pairings at the node `505`. -/
def nodeLit505 : ℕ := precomputed% 26775 0xa14ba40971cb24d7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 505)
    (fun v ↦ residualKernel.profStage1 v 505) 505)

/-- The check of the node `505`. -/
theorem nodeLit505_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 505)
      (fun v ↦ residualKernel.profStage1 v 505) 505 nodeLit505 = true := by
  decide +kernel

/-- The packed pairings at the node `506`. -/
def nodeLit506 : ℕ := precomputed% 26775 0xc44235582e0e1c59
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 506)
    (fun v ↦ residualKernel.profStage1 v 506) 506)

/-- The check of the node `506`. -/
theorem nodeLit506_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 506)
      (fun v ↦ residualKernel.profStage1 v 506) 506 nodeLit506 = true := by
  decide +kernel

/-- The packed pairings at the node `507`. -/
def nodeLit507 : ℕ := precomputed% 26775 0x1decba6635b26a71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 507)
    (fun v ↦ residualKernel.profStage1 v 507) 507)

/-- The check of the node `507`. -/
theorem nodeLit507_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 507)
      (fun v ↦ residualKernel.profStage1 v 507) 507 nodeLit507 = true := by
  decide +kernel

/-- The packed pairings at the node `508`. -/
def nodeLit508 : ℕ := precomputed% 26775 0xb7569876a831d66a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 508)
    (fun v ↦ residualKernel.profStage1 v 508) 508)

/-- The check of the node `508`. -/
theorem nodeLit508_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 508)
      (fun v ↦ residualKernel.profStage1 v 508) 508 nodeLit508 = true := by
  decide +kernel

/-- The packed pairings at the node `509`. -/
def nodeLit509 : ℕ := precomputed% 26775 0x24f194b44b3fd5ea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 509)
    (fun v ↦ residualKernel.profStage1 v 509) 509)

/-- The check of the node `509`. -/
theorem nodeLit509_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 509)
      (fun v ↦ residualKernel.profStage1 v 509) 509 nodeLit509 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
