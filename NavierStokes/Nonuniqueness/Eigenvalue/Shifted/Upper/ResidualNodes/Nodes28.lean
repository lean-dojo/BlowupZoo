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
# The residual pairings of the upper family at the nodes 420 to 434

For every node `j` of this range, `nodeLit420` to `nodeLit434` store the packed pairings of the 25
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

/-- The packed pairings at the node `420`. -/
def nodeLit420 : ℕ := precomputed% 26775 0xae362de05ff3ae5f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 420)
    (fun v ↦ residualKernel.profStage1 v 420) 420)

/-- The check of the node `420`. -/
theorem nodeLit420_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 420)
      (fun v ↦ residualKernel.profStage1 v 420) 420 nodeLit420 = true := by
  decide +kernel

/-- The packed pairings at the node `421`. -/
def nodeLit421 : ℕ := precomputed% 26775 0x674e489b04b5442f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 421)
    (fun v ↦ residualKernel.profStage1 v 421) 421)

/-- The check of the node `421`. -/
theorem nodeLit421_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 421)
      (fun v ↦ residualKernel.profStage1 v 421) 421 nodeLit421 = true := by
  decide +kernel

/-- The packed pairings at the node `422`. -/
def nodeLit422 : ℕ := precomputed% 26775 0x823d7bdd45c61051
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 422)
    (fun v ↦ residualKernel.profStage1 v 422) 422)

/-- The check of the node `422`. -/
theorem nodeLit422_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 422)
      (fun v ↦ residualKernel.profStage1 v 422) 422 nodeLit422 = true := by
  decide +kernel

/-- The packed pairings at the node `423`. -/
def nodeLit423 : ℕ := precomputed% 26775 0x390bf5b2740b0d0a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 423)
    (fun v ↦ residualKernel.profStage1 v 423) 423)

/-- The check of the node `423`. -/
theorem nodeLit423_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 423)
      (fun v ↦ residualKernel.profStage1 v 423) 423 nodeLit423 = true := by
  decide +kernel

/-- The packed pairings at the node `424`. -/
def nodeLit424 : ℕ := precomputed% 26775 0x990f3f3565060d8e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 424)
    (fun v ↦ residualKernel.profStage1 v 424) 424)

/-- The check of the node `424`. -/
theorem nodeLit424_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 424)
      (fun v ↦ residualKernel.profStage1 v 424) 424 nodeLit424 = true := by
  decide +kernel

/-- The packed pairings at the node `425`. -/
def nodeLit425 : ℕ := precomputed% 26775 0xfc73b3903491d375
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 425)
    (fun v ↦ residualKernel.profStage1 v 425) 425)

/-- The check of the node `425`. -/
theorem nodeLit425_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 425)
      (fun v ↦ residualKernel.profStage1 v 425) 425 nodeLit425 = true := by
  decide +kernel

/-- The packed pairings at the node `426`. -/
def nodeLit426 : ℕ := precomputed% 26775 0x27c925c4060d78bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 426)
    (fun v ↦ residualKernel.profStage1 v 426) 426)

/-- The check of the node `426`. -/
theorem nodeLit426_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 426)
      (fun v ↦ residualKernel.profStage1 v 426) 426 nodeLit426 = true := by
  decide +kernel

/-- The packed pairings at the node `427`. -/
def nodeLit427 : ℕ := precomputed% 26775 0x305bc61e4c407e7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 427)
    (fun v ↦ residualKernel.profStage1 v 427) 427)

/-- The check of the node `427`. -/
theorem nodeLit427_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 427)
      (fun v ↦ residualKernel.profStage1 v 427) 427 nodeLit427 = true := by
  decide +kernel

/-- The packed pairings at the node `428`. -/
def nodeLit428 : ℕ := precomputed% 26775 0x7794c20805fab0e7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 428)
    (fun v ↦ residualKernel.profStage1 v 428) 428)

/-- The check of the node `428`. -/
theorem nodeLit428_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 428)
      (fun v ↦ residualKernel.profStage1 v 428) 428 nodeLit428 = true := by
  decide +kernel

/-- The packed pairings at the node `429`. -/
def nodeLit429 : ℕ := precomputed% 26775 0x4061c96a4c5d1b37
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 429)
    (fun v ↦ residualKernel.profStage1 v 429) 429)

/-- The check of the node `429`. -/
theorem nodeLit429_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 429)
      (fun v ↦ residualKernel.profStage1 v 429) 429 nodeLit429 = true := by
  decide +kernel

/-- The packed pairings at the node `430`. -/
def nodeLit430 : ℕ := precomputed% 26775 0x6bf4794866383b66
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 430)
    (fun v ↦ residualKernel.profStage1 v 430) 430)

/-- The check of the node `430`. -/
theorem nodeLit430_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 430)
      (fun v ↦ residualKernel.profStage1 v 430) 430 nodeLit430 = true := by
  decide +kernel

/-- The packed pairings at the node `431`. -/
def nodeLit431 : ℕ := precomputed% 26775 0xca7d8ed72dec1f1a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 431)
    (fun v ↦ residualKernel.profStage1 v 431) 431)

/-- The check of the node `431`. -/
theorem nodeLit431_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 431)
      (fun v ↦ residualKernel.profStage1 v 431) 431 nodeLit431 = true := by
  decide +kernel

/-- The packed pairings at the node `432`. -/
def nodeLit432 : ℕ := precomputed% 26775 0x5c71de73fdd19bce
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 432)
    (fun v ↦ residualKernel.profStage1 v 432) 432)

/-- The check of the node `432`. -/
theorem nodeLit432_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 432)
      (fun v ↦ residualKernel.profStage1 v 432) 432 nodeLit432 = true := by
  decide +kernel

/-- The packed pairings at the node `433`. -/
def nodeLit433 : ℕ := precomputed% 26775 0x5b7849b9326db5b1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 433)
    (fun v ↦ residualKernel.profStage1 v 433) 433)

/-- The check of the node `433`. -/
theorem nodeLit433_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 433)
      (fun v ↦ residualKernel.profStage1 v 433) 433 nodeLit433 = true := by
  decide +kernel

/-- The packed pairings at the node `434`. -/
def nodeLit434 : ℕ := precomputed% 26775 0xf2cc3231ac530c5e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 434)
    (fun v ↦ residualKernel.profStage1 v 434) 434)

/-- The check of the node `434`. -/
theorem nodeLit434_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 434)
      (fun v ↦ residualKernel.profStage1 v 434) 434 nodeLit434 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
