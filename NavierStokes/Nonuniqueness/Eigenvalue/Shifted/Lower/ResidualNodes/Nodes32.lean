/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the lower family at the nodes 480 to 494

For every node `j` of this range, `nodeLit480` to `nodeLit494` store the packed pairings of the 25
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

end NavierStokes.Nonuniqueness.Shifted.Lower
