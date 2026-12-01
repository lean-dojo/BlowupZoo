/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 360 to 389

For every node `j` of this range, `nodeLit360` to `nodeLit389` store the packed pairings of the 25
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

/-- The packed pairings at the node `360`. -/
def nodeLit360 : ℕ := precomputed% 26775 0x50964e2d890e831d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 360)
    (fun v ↦ residualKernel.profStage1 v 360) 360)

/-- The check of the node `360`. -/
theorem nodeLit360_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 360)
      (fun v ↦ residualKernel.profStage1 v 360) 360 nodeLit360 = true := by
  decide +kernel

/-- The packed pairings at the node `361`. -/
def nodeLit361 : ℕ := precomputed% 26775 0x946dbf786ee3b0ae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 361)
    (fun v ↦ residualKernel.profStage1 v 361) 361)

/-- The check of the node `361`. -/
theorem nodeLit361_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 361)
      (fun v ↦ residualKernel.profStage1 v 361) 361 nodeLit361 = true := by
  decide +kernel

/-- The packed pairings at the node `362`. -/
def nodeLit362 : ℕ := precomputed% 26775 0x371d4c658e58f0c5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 362)
    (fun v ↦ residualKernel.profStage1 v 362) 362)

/-- The check of the node `362`. -/
theorem nodeLit362_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 362)
      (fun v ↦ residualKernel.profStage1 v 362) 362 nodeLit362 = true := by
  decide +kernel

/-- The packed pairings at the node `363`. -/
def nodeLit363 : ℕ := precomputed% 26775 0x1f15d330306ed622
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 363)
    (fun v ↦ residualKernel.profStage1 v 363) 363)

/-- The check of the node `363`. -/
theorem nodeLit363_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 363)
      (fun v ↦ residualKernel.profStage1 v 363) 363 nodeLit363 = true := by
  decide +kernel

/-- The packed pairings at the node `364`. -/
def nodeLit364 : ℕ := precomputed% 26775 0x9d70c6931d86e483
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 364)
    (fun v ↦ residualKernel.profStage1 v 364) 364)

/-- The check of the node `364`. -/
theorem nodeLit364_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 364)
      (fun v ↦ residualKernel.profStage1 v 364) 364 nodeLit364 = true := by
  decide +kernel

/-- The packed pairings at the node `365`. -/
def nodeLit365 : ℕ := precomputed% 26775 0x6d1a6c498e367b14
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 365)
    (fun v ↦ residualKernel.profStage1 v 365) 365)

/-- The check of the node `365`. -/
theorem nodeLit365_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 365)
      (fun v ↦ residualKernel.profStage1 v 365) 365 nodeLit365 = true := by
  decide +kernel

/-- The packed pairings at the node `366`. -/
def nodeLit366 : ℕ := precomputed% 26775 0x1262e97ee32cf784
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 366)
    (fun v ↦ residualKernel.profStage1 v 366) 366)

/-- The check of the node `366`. -/
theorem nodeLit366_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 366)
      (fun v ↦ residualKernel.profStage1 v 366) 366 nodeLit366 = true := by
  decide +kernel

/-- The packed pairings at the node `367`. -/
def nodeLit367 : ℕ := precomputed% 26775 0x7b73c318613f6d85
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 367)
    (fun v ↦ residualKernel.profStage1 v 367) 367)

/-- The check of the node `367`. -/
theorem nodeLit367_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 367)
      (fun v ↦ residualKernel.profStage1 v 367) 367 nodeLit367 = true := by
  decide +kernel

/-- The packed pairings at the node `368`. -/
def nodeLit368 : ℕ := precomputed% 26775 0xf3acb1c2fa745315
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 368)
    (fun v ↦ residualKernel.profStage1 v 368) 368)

/-- The check of the node `368`. -/
theorem nodeLit368_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 368)
      (fun v ↦ residualKernel.profStage1 v 368) 368 nodeLit368 = true := by
  decide +kernel

/-- The packed pairings at the node `369`. -/
def nodeLit369 : ℕ := precomputed% 26775 0x236f75117081c0cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 369)
    (fun v ↦ residualKernel.profStage1 v 369) 369)

/-- The check of the node `369`. -/
theorem nodeLit369_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 369)
      (fun v ↦ residualKernel.profStage1 v 369) 369 nodeLit369 = true := by
  decide +kernel

/-- The packed pairings at the node `370`. -/
def nodeLit370 : ℕ := precomputed% 26775 0xc2f7cc058c2559b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 370)
    (fun v ↦ residualKernel.profStage1 v 370) 370)

/-- The check of the node `370`. -/
theorem nodeLit370_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 370)
      (fun v ↦ residualKernel.profStage1 v 370) 370 nodeLit370 = true := by
  decide +kernel

/-- The packed pairings at the node `371`. -/
def nodeLit371 : ℕ := precomputed% 26775 0x80e40eb5528e5abe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 371)
    (fun v ↦ residualKernel.profStage1 v 371) 371)

/-- The check of the node `371`. -/
theorem nodeLit371_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 371)
      (fun v ↦ residualKernel.profStage1 v 371) 371 nodeLit371 = true := by
  decide +kernel

/-- The packed pairings at the node `372`. -/
def nodeLit372 : ℕ := precomputed% 26775 0x74439c23157055e6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 372)
    (fun v ↦ residualKernel.profStage1 v 372) 372)

/-- The check of the node `372`. -/
theorem nodeLit372_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 372)
      (fun v ↦ residualKernel.profStage1 v 372) 372 nodeLit372 = true := by
  decide +kernel

/-- The packed pairings at the node `373`. -/
def nodeLit373 : ℕ := precomputed% 26775 0x2f58183e68a957ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 373)
    (fun v ↦ residualKernel.profStage1 v 373) 373)

/-- The check of the node `373`. -/
theorem nodeLit373_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 373)
      (fun v ↦ residualKernel.profStage1 v 373) 373 nodeLit373 = true := by
  decide +kernel

/-- The packed pairings at the node `374`. -/
def nodeLit374 : ℕ := precomputed% 26775 0x6ae85fd29b147522
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 374)
    (fun v ↦ residualKernel.profStage1 v 374) 374)

/-- The check of the node `374`. -/
theorem nodeLit374_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 374)
      (fun v ↦ residualKernel.profStage1 v 374) 374 nodeLit374 = true := by
  decide +kernel

/-- The packed pairings at the node `375`. -/
def nodeLit375 : ℕ := precomputed% 26775 0x58f8b74a1b7fd1cd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 375)
    (fun v ↦ residualKernel.profStage1 v 375) 375)

/-- The check of the node `375`. -/
theorem nodeLit375_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 375)
      (fun v ↦ residualKernel.profStage1 v 375) 375 nodeLit375 = true := by
  decide +kernel

/-- The packed pairings at the node `376`. -/
def nodeLit376 : ℕ := precomputed% 26775 0x59beac9a7edad496
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 376)
    (fun v ↦ residualKernel.profStage1 v 376) 376)

/-- The check of the node `376`. -/
theorem nodeLit376_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 376)
      (fun v ↦ residualKernel.profStage1 v 376) 376 nodeLit376 = true := by
  decide +kernel

/-- The packed pairings at the node `377`. -/
def nodeLit377 : ℕ := precomputed% 26775 0x45dd62a8721fe870
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 377)
    (fun v ↦ residualKernel.profStage1 v 377) 377)

/-- The check of the node `377`. -/
theorem nodeLit377_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 377)
      (fun v ↦ residualKernel.profStage1 v 377) 377 nodeLit377 = true := by
  decide +kernel

/-- The packed pairings at the node `378`. -/
def nodeLit378 : ℕ := precomputed% 26775 0xf42ccce22c2943c6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 378)
    (fun v ↦ residualKernel.profStage1 v 378) 378)

/-- The check of the node `378`. -/
theorem nodeLit378_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 378)
      (fun v ↦ residualKernel.profStage1 v 378) 378 nodeLit378 = true := by
  decide +kernel

/-- The packed pairings at the node `379`. -/
def nodeLit379 : ℕ := precomputed% 26775 0x946851bbcf7769d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 379)
    (fun v ↦ residualKernel.profStage1 v 379) 379)

/-- The check of the node `379`. -/
theorem nodeLit379_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 379)
      (fun v ↦ residualKernel.profStage1 v 379) 379 nodeLit379 = true := by
  decide +kernel

/-- The packed pairings at the node `380`. -/
def nodeLit380 : ℕ := precomputed% 26775 0x332f0f74441d85a7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 380)
    (fun v ↦ residualKernel.profStage1 v 380) 380)

/-- The check of the node `380`. -/
theorem nodeLit380_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 380)
      (fun v ↦ residualKernel.profStage1 v 380) 380 nodeLit380 = true := by
  decide +kernel

/-- The packed pairings at the node `381`. -/
def nodeLit381 : ℕ := precomputed% 26775 0xa4c9382bc1773cd8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 381)
    (fun v ↦ residualKernel.profStage1 v 381) 381)

/-- The check of the node `381`. -/
theorem nodeLit381_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 381)
      (fun v ↦ residualKernel.profStage1 v 381) 381 nodeLit381 = true := by
  decide +kernel

/-- The packed pairings at the node `382`. -/
def nodeLit382 : ℕ := precomputed% 26775 0x38ada0b2217a6add
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 382)
    (fun v ↦ residualKernel.profStage1 v 382) 382)

/-- The check of the node `382`. -/
theorem nodeLit382_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 382)
      (fun v ↦ residualKernel.profStage1 v 382) 382 nodeLit382 = true := by
  decide +kernel

/-- The packed pairings at the node `383`. -/
def nodeLit383 : ℕ := precomputed% 26775 0x083d556b1aa5759b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 383)
    (fun v ↦ residualKernel.profStage1 v 383) 383)

/-- The check of the node `383`. -/
theorem nodeLit383_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 383)
      (fun v ↦ residualKernel.profStage1 v 383) 383 nodeLit383 = true := by
  decide +kernel

/-- The packed pairings at the node `384`. -/
def nodeLit384 : ℕ := precomputed% 26775 0x9370adde9033f464
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 384)
    (fun v ↦ residualKernel.profStage1 v 384) 384)

/-- The check of the node `384`. -/
theorem nodeLit384_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 384)
      (fun v ↦ residualKernel.profStage1 v 384) 384 nodeLit384 = true := by
  decide +kernel

/-- The packed pairings at the node `385`. -/
def nodeLit385 : ℕ := precomputed% 26775 0x81dd0cb27898ae3c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 385)
    (fun v ↦ residualKernel.profStage1 v 385) 385)

/-- The check of the node `385`. -/
theorem nodeLit385_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 385)
      (fun v ↦ residualKernel.profStage1 v 385) 385 nodeLit385 = true := by
  decide +kernel

/-- The packed pairings at the node `386`. -/
def nodeLit386 : ℕ := precomputed% 26775 0x902bc4ea2092aa85
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 386)
    (fun v ↦ residualKernel.profStage1 v 386) 386)

/-- The check of the node `386`. -/
theorem nodeLit386_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 386)
      (fun v ↦ residualKernel.profStage1 v 386) 386 nodeLit386 = true := by
  decide +kernel

/-- The packed pairings at the node `387`. -/
def nodeLit387 : ℕ := precomputed% 26775 0xa62cb21b67020b88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 387)
    (fun v ↦ residualKernel.profStage1 v 387) 387)

/-- The check of the node `387`. -/
theorem nodeLit387_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 387)
      (fun v ↦ residualKernel.profStage1 v 387) 387 nodeLit387 = true := by
  decide +kernel

/-- The packed pairings at the node `388`. -/
def nodeLit388 : ℕ := precomputed% 26775 0x3d29c9de1c4da971
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 388)
    (fun v ↦ residualKernel.profStage1 v 388) 388)

/-- The check of the node `388`. -/
theorem nodeLit388_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 388)
      (fun v ↦ residualKernel.profStage1 v 388) 388 nodeLit388 = true := by
  decide +kernel

/-- The packed pairings at the node `389`. -/
def nodeLit389 : ℕ := precomputed% 26775 0xe4265d2d046e0bb8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 389)
    (fun v ↦ residualKernel.profStage1 v 389) 389)

/-- The check of the node `389`. -/
theorem nodeLit389_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 389)
      (fun v ↦ residualKernel.profStage1 v 389) 389 nodeLit389 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
