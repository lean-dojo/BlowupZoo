/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 375 to 399

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `375`. -/
def resNode375 : ℕ := precomputed% 26775 0x5ebd6a21417ddbb8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 375)
    (fun v ↦ residualKernel.profStage1 v 375) 375)

/-- At `β = 375π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode375`. -/
theorem resNode375_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 375)
      (fun v ↦ residualKernel.profStage1 v 375) 375 resNode375 = true := by
  decide +kernel

/-- The packed pairings at the node `376`. -/
def resNode376 : ℕ := precomputed% 26775 0xfe7ab86136e50748
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 376)
    (fun v ↦ residualKernel.profStage1 v 376) 376)

/-- At `β = 376π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode376`. -/
theorem resNode376_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 376)
      (fun v ↦ residualKernel.profStage1 v 376) 376 resNode376 = true := by
  decide +kernel

/-- The packed pairings at the node `377`. -/
def resNode377 : ℕ := precomputed% 26775 0xb074fd415f258416
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 377)
    (fun v ↦ residualKernel.profStage1 v 377) 377)

/-- At `β = 377π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode377`. -/
theorem resNode377_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 377)
      (fun v ↦ residualKernel.profStage1 v 377) 377 resNode377 = true := by
  decide +kernel

/-- The packed pairings at the node `378`. -/
def resNode378 : ℕ := precomputed% 26775 0xcb0f84d385191c4d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 378)
    (fun v ↦ residualKernel.profStage1 v 378) 378)

/-- At `β = 378π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode378`. -/
theorem resNode378_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 378)
      (fun v ↦ residualKernel.profStage1 v 378) 378 resNode378 = true := by
  decide +kernel

/-- The packed pairings at the node `379`. -/
def resNode379 : ℕ := precomputed% 26775 0xf9cf77acd45e3a9e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 379)
    (fun v ↦ residualKernel.profStage1 v 379) 379)

/-- At `β = 379π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode379`. -/
theorem resNode379_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 379)
      (fun v ↦ residualKernel.profStage1 v 379) 379 resNode379 = true := by
  decide +kernel

/-- The packed pairings at the node `380`. -/
def resNode380 : ℕ := precomputed% 26775 0xb1b89ecba01ce8af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 380)
    (fun v ↦ residualKernel.profStage1 v 380) 380)

/-- At `β = 380π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode380`. -/
theorem resNode380_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 380)
      (fun v ↦ residualKernel.profStage1 v 380) 380 resNode380 = true := by
  decide +kernel

/-- The packed pairings at the node `381`. -/
def resNode381 : ℕ := precomputed% 26775 0xdf080b1a8eb0d169
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 381)
    (fun v ↦ residualKernel.profStage1 v 381) 381)

/-- At `β = 381π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode381`. -/
theorem resNode381_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 381)
      (fun v ↦ residualKernel.profStage1 v 381) 381 resNode381 = true := by
  decide +kernel

/-- The packed pairings at the node `382`. -/
def resNode382 : ℕ := precomputed% 26775 0xbe9565b7ce37de51
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 382)
    (fun v ↦ residualKernel.profStage1 v 382) 382)

/-- At `β = 382π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode382`. -/
theorem resNode382_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 382)
      (fun v ↦ residualKernel.profStage1 v 382) 382 resNode382 = true := by
  decide +kernel

/-- The packed pairings at the node `383`. -/
def resNode383 : ℕ := precomputed% 26775 0x8dc7c527f26a0e7a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 383)
    (fun v ↦ residualKernel.profStage1 v 383) 383)

/-- At `β = 383π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode383`. -/
theorem resNode383_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 383)
      (fun v ↦ residualKernel.profStage1 v 383) 383 resNode383 = true := by
  decide +kernel

/-- The packed pairings at the node `384`. -/
def resNode384 : ℕ := precomputed% 26775 0x42b73e64ef382072
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 384)
    (fun v ↦ residualKernel.profStage1 v 384) 384)

/-- At `β = 384π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode384`. -/
theorem resNode384_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 384)
      (fun v ↦ residualKernel.profStage1 v 384) 384 resNode384 = true := by
  decide +kernel

/-- The packed pairings at the node `385`. -/
def resNode385 : ℕ := precomputed% 26775 0x31ff41b8ec63986b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 385)
    (fun v ↦ residualKernel.profStage1 v 385) 385)

/-- At `β = 385π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode385`. -/
theorem resNode385_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 385)
      (fun v ↦ residualKernel.profStage1 v 385) 385 resNode385 = true := by
  decide +kernel

/-- The packed pairings at the node `386`. -/
def resNode386 : ℕ := precomputed% 26775 0xf70231ab7ffd5543
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 386)
    (fun v ↦ residualKernel.profStage1 v 386) 386)

/-- At `β = 386π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode386`. -/
theorem resNode386_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 386)
      (fun v ↦ residualKernel.profStage1 v 386) 386 resNode386 = true := by
  decide +kernel

/-- The packed pairings at the node `387`. -/
def resNode387 : ℕ := precomputed% 26775 0x4f7bbaeb9710ca6f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 387)
    (fun v ↦ residualKernel.profStage1 v 387) 387)

/-- At `β = 387π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode387`. -/
theorem resNode387_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 387)
      (fun v ↦ residualKernel.profStage1 v 387) 387 resNode387 = true := by
  decide +kernel

/-- The packed pairings at the node `388`. -/
def resNode388 : ℕ := precomputed% 26775 0x8daf8a2d6ac61d10
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 388)
    (fun v ↦ residualKernel.profStage1 v 388) 388)

/-- At `β = 388π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode388`. -/
theorem resNode388_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 388)
      (fun v ↦ residualKernel.profStage1 v 388) 388 resNode388 = true := by
  decide +kernel

/-- The packed pairings at the node `389`. -/
def resNode389 : ℕ := precomputed% 26775 0x00150181e2f67509
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 389)
    (fun v ↦ residualKernel.profStage1 v 389) 389)

/-- At `β = 389π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode389`. -/
theorem resNode389_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 389)
      (fun v ↦ residualKernel.profStage1 v 389) 389 resNode389 = true := by
  decide +kernel

/-- The packed pairings at the node `390`. -/
def resNode390 : ℕ := precomputed% 26775 0xa68a9fefbed8e07d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 390)
    (fun v ↦ residualKernel.profStage1 v 390) 390)

/-- At `β = 390π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode390`. -/
theorem resNode390_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 390)
      (fun v ↦ residualKernel.profStage1 v 390) 390 resNode390 = true := by
  decide +kernel

/-- The packed pairings at the node `391`. -/
def resNode391 : ℕ := precomputed% 26775 0xdddcfe487d746315
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 391)
    (fun v ↦ residualKernel.profStage1 v 391) 391)

/-- At `β = 391π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode391`. -/
theorem resNode391_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 391)
      (fun v ↦ residualKernel.profStage1 v 391) 391 resNode391 = true := by
  decide +kernel

/-- The packed pairings at the node `392`. -/
def resNode392 : ℕ := precomputed% 26775 0x2bd4f3559c49bdff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 392)
    (fun v ↦ residualKernel.profStage1 v 392) 392)

/-- At `β = 392π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode392`. -/
theorem resNode392_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 392)
      (fun v ↦ residualKernel.profStage1 v 392) 392 resNode392 = true := by
  decide +kernel

/-- The packed pairings at the node `393`. -/
def resNode393 : ℕ := precomputed% 26775 0x3fc9e9e8eace39ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 393)
    (fun v ↦ residualKernel.profStage1 v 393) 393)

/-- At `β = 393π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode393`. -/
theorem resNode393_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 393)
      (fun v ↦ residualKernel.profStage1 v 393) 393 resNode393 = true := by
  decide +kernel

/-- The packed pairings at the node `394`. -/
def resNode394 : ℕ := precomputed% 26775 0x396dcfc16211f8df
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 394)
    (fun v ↦ residualKernel.profStage1 v 394) 394)

/-- At `β = 394π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode394`. -/
theorem resNode394_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 394)
      (fun v ↦ residualKernel.profStage1 v 394) 394 resNode394 = true := by
  decide +kernel

/-- The packed pairings at the node `395`. -/
def resNode395 : ℕ := precomputed% 26775 0x44dbfdcd7e71aca3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 395)
    (fun v ↦ residualKernel.profStage1 v 395) 395)

/-- At `β = 395π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode395`. -/
theorem resNode395_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 395)
      (fun v ↦ residualKernel.profStage1 v 395) 395 resNode395 = true := by
  decide +kernel

/-- The packed pairings at the node `396`. -/
def resNode396 : ℕ := precomputed% 26775 0x7acdcfa6aa0b3b97
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 396)
    (fun v ↦ residualKernel.profStage1 v 396) 396)

/-- At `β = 396π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode396`. -/
theorem resNode396_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 396)
      (fun v ↦ residualKernel.profStage1 v 396) 396 resNode396 = true := by
  decide +kernel

/-- The packed pairings at the node `397`. -/
def resNode397 : ℕ := precomputed% 26775 0x86a104083d8b144b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 397)
    (fun v ↦ residualKernel.profStage1 v 397) 397)

/-- At `β = 397π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode397`. -/
theorem resNode397_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 397)
      (fun v ↦ residualKernel.profStage1 v 397) 397 resNode397 = true := by
  decide +kernel

/-- The packed pairings at the node `398`. -/
def resNode398 : ℕ := precomputed% 26775 0x504a91f9e2c1ef4e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 398)
    (fun v ↦ residualKernel.profStage1 v 398) 398)

/-- At `β = 398π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode398`. -/
theorem resNode398_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 398)
      (fun v ↦ residualKernel.profStage1 v 398) 398 resNode398 = true := by
  decide +kernel

/-- The packed pairings at the node `399`. -/
def resNode399 : ℕ := precomputed% 26775 0x24670e0c864f797e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 399)
    (fun v ↦ residualKernel.profStage1 v 399) 399)

/-- At `β = 399π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode399`. -/
theorem resNode399_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 399)
      (fun v ↦ residualKernel.profStage1 v 399) 399 resNode399 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
