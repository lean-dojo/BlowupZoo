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
# The residual pairings of the lower family at the nodes 345 to 359

For every node `j` of this range, `nodeLit345` to `nodeLit359` store the packed pairings of the 25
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

/-- The packed pairings at the node `345`. -/
def nodeLit345 : ℕ := precomputed% 26775 0x403aead57710e75b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 345)
    (fun v ↦ residualKernel.profStage1 v 345) 345)

/-- The check of the node `345`. -/
theorem nodeLit345_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 345)
      (fun v ↦ residualKernel.profStage1 v 345) 345 nodeLit345 = true := by
  decide +kernel

/-- The packed pairings at the node `346`. -/
def nodeLit346 : ℕ := precomputed% 26775 0xba799f094d9ff7dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 346)
    (fun v ↦ residualKernel.profStage1 v 346) 346)

/-- The check of the node `346`. -/
theorem nodeLit346_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 346)
      (fun v ↦ residualKernel.profStage1 v 346) 346 nodeLit346 = true := by
  decide +kernel

/-- The packed pairings at the node `347`. -/
def nodeLit347 : ℕ := precomputed% 26775 0xf09a81f3778efef6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 347)
    (fun v ↦ residualKernel.profStage1 v 347) 347)

/-- The check of the node `347`. -/
theorem nodeLit347_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 347)
      (fun v ↦ residualKernel.profStage1 v 347) 347 nodeLit347 = true := by
  decide +kernel

/-- The packed pairings at the node `348`. -/
def nodeLit348 : ℕ := precomputed% 26775 0x3b29316f927044b1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 348)
    (fun v ↦ residualKernel.profStage1 v 348) 348)

/-- The check of the node `348`. -/
theorem nodeLit348_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 348)
      (fun v ↦ residualKernel.profStage1 v 348) 348 nodeLit348 = true := by
  decide +kernel

/-- The packed pairings at the node `349`. -/
def nodeLit349 : ℕ := precomputed% 26775 0xdfcbe3254e0701d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 349)
    (fun v ↦ residualKernel.profStage1 v 349) 349)

/-- The check of the node `349`. -/
theorem nodeLit349_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 349)
      (fun v ↦ residualKernel.profStage1 v 349) 349 nodeLit349 = true := by
  decide +kernel

/-- The packed pairings at the node `350`. -/
def nodeLit350 : ℕ := precomputed% 26775 0xa415b50a3fe179e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 350)
    (fun v ↦ residualKernel.profStage1 v 350) 350)

/-- The check of the node `350`. -/
theorem nodeLit350_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 350)
      (fun v ↦ residualKernel.profStage1 v 350) 350 nodeLit350 = true := by
  decide +kernel

/-- The packed pairings at the node `351`. -/
def nodeLit351 : ℕ := precomputed% 26775 0x7121cfe8978c186c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 351)
    (fun v ↦ residualKernel.profStage1 v 351) 351)

/-- The check of the node `351`. -/
theorem nodeLit351_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 351)
      (fun v ↦ residualKernel.profStage1 v 351) 351 nodeLit351 = true := by
  decide +kernel

/-- The packed pairings at the node `352`. -/
def nodeLit352 : ℕ := precomputed% 26775 0x0e47fb2d930960a8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 352)
    (fun v ↦ residualKernel.profStage1 v 352) 352)

/-- The check of the node `352`. -/
theorem nodeLit352_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 352)
      (fun v ↦ residualKernel.profStage1 v 352) 352 nodeLit352 = true := by
  decide +kernel

/-- The packed pairings at the node `353`. -/
def nodeLit353 : ℕ := precomputed% 26775 0xcdfe1bb15815d4eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 353)
    (fun v ↦ residualKernel.profStage1 v 353) 353)

/-- The check of the node `353`. -/
theorem nodeLit353_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 353)
      (fun v ↦ residualKernel.profStage1 v 353) 353 nodeLit353 = true := by
  decide +kernel

/-- The packed pairings at the node `354`. -/
def nodeLit354 : ℕ := precomputed% 26775 0x23b5dcb858843701
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 354)
    (fun v ↦ residualKernel.profStage1 v 354) 354)

/-- The check of the node `354`. -/
theorem nodeLit354_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 354)
      (fun v ↦ residualKernel.profStage1 v 354) 354 nodeLit354 = true := by
  decide +kernel

/-- The packed pairings at the node `355`. -/
def nodeLit355 : ℕ := precomputed% 26775 0x730b9962a666961d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 355)
    (fun v ↦ residualKernel.profStage1 v 355) 355)

/-- The check of the node `355`. -/
theorem nodeLit355_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 355)
      (fun v ↦ residualKernel.profStage1 v 355) 355 nodeLit355 = true := by
  decide +kernel

/-- The packed pairings at the node `356`. -/
def nodeLit356 : ℕ := precomputed% 26775 0x2aca987b59c8486b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 356)
    (fun v ↦ residualKernel.profStage1 v 356) 356)

/-- The check of the node `356`. -/
theorem nodeLit356_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 356)
      (fun v ↦ residualKernel.profStage1 v 356) 356 nodeLit356 = true := by
  decide +kernel

/-- The packed pairings at the node `357`. -/
def nodeLit357 : ℕ := precomputed% 26775 0x15cd8baed62d8199
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 357)
    (fun v ↦ residualKernel.profStage1 v 357) 357)

/-- The check of the node `357`. -/
theorem nodeLit357_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 357)
      (fun v ↦ residualKernel.profStage1 v 357) 357 nodeLit357 = true := by
  decide +kernel

/-- The packed pairings at the node `358`. -/
def nodeLit358 : ℕ := precomputed% 26775 0xb887a8e1b98dc62c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 358)
    (fun v ↦ residualKernel.profStage1 v 358) 358)

/-- The check of the node `358`. -/
theorem nodeLit358_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 358)
      (fun v ↦ residualKernel.profStage1 v 358) 358 nodeLit358 = true := by
  decide +kernel

/-- The packed pairings at the node `359`. -/
def nodeLit359 : ℕ := precomputed% 26775 0x3cf16ec8fd5e1813
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 359)
    (fun v ↦ residualKernel.profStage1 v 359) 359)

/-- The check of the node `359`. -/
theorem nodeLit359_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 359)
      (fun v ↦ residualKernel.profStage1 v 359) 359 nodeLit359 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
