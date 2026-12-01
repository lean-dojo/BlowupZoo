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
# The residual pairings at the nodes 325 to 349

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `325`. -/
def resNode325 : ℕ := precomputed% 26775 0xadebfc1987dd626c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 325)
    (fun v ↦ residualKernel.profStage1 v 325) 325)

/-- At `β = 325π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode325`. -/
theorem resNode325_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 325)
      (fun v ↦ residualKernel.profStage1 v 325) 325 resNode325 = true := by
  decide +kernel

/-- The packed pairings at the node `326`. -/
def resNode326 : ℕ := precomputed% 26775 0xbdf3e954e3ebee3a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 326)
    (fun v ↦ residualKernel.profStage1 v 326) 326)

/-- At `β = 326π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode326`. -/
theorem resNode326_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 326)
      (fun v ↦ residualKernel.profStage1 v 326) 326 resNode326 = true := by
  decide +kernel

/-- The packed pairings at the node `327`. -/
def resNode327 : ℕ := precomputed% 26775 0xd957bcf85427ab35
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 327)
    (fun v ↦ residualKernel.profStage1 v 327) 327)

/-- At `β = 327π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode327`. -/
theorem resNode327_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 327)
      (fun v ↦ residualKernel.profStage1 v 327) 327 resNode327 = true := by
  decide +kernel

/-- The packed pairings at the node `328`. -/
def resNode328 : ℕ := precomputed% 26775 0x9b2055cc0aa470c8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 328)
    (fun v ↦ residualKernel.profStage1 v 328) 328)

/-- At `β = 328π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode328`. -/
theorem resNode328_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 328)
      (fun v ↦ residualKernel.profStage1 v 328) 328 resNode328 = true := by
  decide +kernel

/-- The packed pairings at the node `329`. -/
def resNode329 : ℕ := precomputed% 26775 0x3e579a4a93be15b3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 329)
    (fun v ↦ residualKernel.profStage1 v 329) 329)

/-- At `β = 329π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode329`. -/
theorem resNode329_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 329)
      (fun v ↦ residualKernel.profStage1 v 329) 329 resNode329 = true := by
  decide +kernel

/-- The packed pairings at the node `330`. -/
def resNode330 : ℕ := precomputed% 26775 0x9ffc740f6ae4d3d8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 330)
    (fun v ↦ residualKernel.profStage1 v 330) 330)

/-- At `β = 330π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode330`. -/
theorem resNode330_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 330)
      (fun v ↦ residualKernel.profStage1 v 330) 330 resNode330 = true := by
  decide +kernel

/-- The packed pairings at the node `331`. -/
def resNode331 : ℕ := precomputed% 26775 0x9783629aa8c21e2e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 331)
    (fun v ↦ residualKernel.profStage1 v 331) 331)

/-- At `β = 331π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode331`. -/
theorem resNode331_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 331)
      (fun v ↦ residualKernel.profStage1 v 331) 331 resNode331 = true := by
  decide +kernel

/-- The packed pairings at the node `332`. -/
def resNode332 : ℕ := precomputed% 26775 0x8694dbb176450991
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 332)
    (fun v ↦ residualKernel.profStage1 v 332) 332)

/-- At `β = 332π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode332`. -/
theorem resNode332_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 332)
      (fun v ↦ residualKernel.profStage1 v 332) 332 resNode332 = true := by
  decide +kernel

/-- The packed pairings at the node `333`. -/
def resNode333 : ℕ := precomputed% 26775 0x8ec8b16f8888f3e3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 333)
    (fun v ↦ residualKernel.profStage1 v 333) 333)

/-- At `β = 333π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode333`. -/
theorem resNode333_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 333)
      (fun v ↦ residualKernel.profStage1 v 333) 333 resNode333 = true := by
  decide +kernel

/-- The packed pairings at the node `334`. -/
def resNode334 : ℕ := precomputed% 26775 0xd5cab9a434b6dca7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 334)
    (fun v ↦ residualKernel.profStage1 v 334) 334)

/-- At `β = 334π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode334`. -/
theorem resNode334_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 334)
      (fun v ↦ residualKernel.profStage1 v 334) 334 resNode334 = true := by
  decide +kernel

/-- The packed pairings at the node `335`. -/
def resNode335 : ℕ := precomputed% 26775 0xb11b133e79b771d7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 335)
    (fun v ↦ residualKernel.profStage1 v 335) 335)

/-- At `β = 335π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode335`. -/
theorem resNode335_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 335)
      (fun v ↦ residualKernel.profStage1 v 335) 335 resNode335 = true := by
  decide +kernel

/-- The packed pairings at the node `336`. -/
def resNode336 : ℕ := precomputed% 26775 0x0cbb2f976d7bd2aa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 336)
    (fun v ↦ residualKernel.profStage1 v 336) 336)

/-- At `β = 336π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode336`. -/
theorem resNode336_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 336)
      (fun v ↦ residualKernel.profStage1 v 336) 336 resNode336 = true := by
  decide +kernel

/-- The packed pairings at the node `337`. -/
def resNode337 : ℕ := precomputed% 26775 0xabf25bbacb90a33b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 337)
    (fun v ↦ residualKernel.profStage1 v 337) 337)

/-- At `β = 337π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode337`. -/
theorem resNode337_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 337)
      (fun v ↦ residualKernel.profStage1 v 337) 337 resNode337 = true := by
  decide +kernel

/-- The packed pairings at the node `338`. -/
def resNode338 : ℕ := precomputed% 26775 0x5cd2a6fb5b7f36aa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 338)
    (fun v ↦ residualKernel.profStage1 v 338) 338)

/-- At `β = 338π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode338`. -/
theorem resNode338_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 338)
      (fun v ↦ residualKernel.profStage1 v 338) 338 resNode338 = true := by
  decide +kernel

/-- The packed pairings at the node `339`. -/
def resNode339 : ℕ := precomputed% 26775 0xabf1ac5a974f62b0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 339)
    (fun v ↦ residualKernel.profStage1 v 339) 339)

/-- At `β = 339π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode339`. -/
theorem resNode339_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 339)
      (fun v ↦ residualKernel.profStage1 v 339) 339 resNode339 = true := by
  decide +kernel

/-- The packed pairings at the node `340`. -/
def resNode340 : ℕ := precomputed% 26775 0xc86de6a671d49c6c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 340)
    (fun v ↦ residualKernel.profStage1 v 340) 340)

/-- At `β = 340π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode340`. -/
theorem resNode340_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 340)
      (fun v ↦ residualKernel.profStage1 v 340) 340 resNode340 = true := by
  decide +kernel

/-- The packed pairings at the node `341`. -/
def resNode341 : ℕ := precomputed% 26775 0x5f6f169c9f8b2c88
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 341)
    (fun v ↦ residualKernel.profStage1 v 341) 341)

/-- At `β = 341π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode341`. -/
theorem resNode341_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 341)
      (fun v ↦ residualKernel.profStage1 v 341) 341 resNode341 = true := by
  decide +kernel

/-- The packed pairings at the node `342`. -/
def resNode342 : ℕ := precomputed% 26775 0x337f4a45349eccbe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 342)
    (fun v ↦ residualKernel.profStage1 v 342) 342)

/-- At `β = 342π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode342`. -/
theorem resNode342_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 342)
      (fun v ↦ residualKernel.profStage1 v 342) 342 resNode342 = true := by
  decide +kernel

/-- The packed pairings at the node `343`. -/
def resNode343 : ℕ := precomputed% 26775 0x5dee7bc5d49e97f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 343)
    (fun v ↦ residualKernel.profStage1 v 343) 343)

/-- At `β = 343π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode343`. -/
theorem resNode343_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 343)
      (fun v ↦ residualKernel.profStage1 v 343) 343 resNode343 = true := by
  decide +kernel

/-- The packed pairings at the node `344`. -/
def resNode344 : ℕ := precomputed% 26775 0x30e867322bf57bb7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 344)
    (fun v ↦ residualKernel.profStage1 v 344) 344)

/-- At `β = 344π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode344`. -/
theorem resNode344_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 344)
      (fun v ↦ residualKernel.profStage1 v 344) 344 resNode344 = true := by
  decide +kernel

/-- The packed pairings at the node `345`. -/
def resNode345 : ℕ := precomputed% 26775 0xdf284db3d9abb237
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 345)
    (fun v ↦ residualKernel.profStage1 v 345) 345)

/-- At `β = 345π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode345`. -/
theorem resNode345_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 345)
      (fun v ↦ residualKernel.profStage1 v 345) 345 resNode345 = true := by
  decide +kernel

/-- The packed pairings at the node `346`. -/
def resNode346 : ℕ := precomputed% 26775 0x0f445a8bedd4989e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 346)
    (fun v ↦ residualKernel.profStage1 v 346) 346)

/-- At `β = 346π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode346`. -/
theorem resNode346_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 346)
      (fun v ↦ residualKernel.profStage1 v 346) 346 resNode346 = true := by
  decide +kernel

/-- The packed pairings at the node `347`. -/
def resNode347 : ℕ := precomputed% 26775 0x0ac6174b6a78fa05
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 347)
    (fun v ↦ residualKernel.profStage1 v 347) 347)

/-- At `β = 347π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode347`. -/
theorem resNode347_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 347)
      (fun v ↦ residualKernel.profStage1 v 347) 347 resNode347 = true := by
  decide +kernel

/-- The packed pairings at the node `348`. -/
def resNode348 : ℕ := precomputed% 26775 0x5fbe5cbf9e2b7239
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 348)
    (fun v ↦ residualKernel.profStage1 v 348) 348)

/-- At `β = 348π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode348`. -/
theorem resNode348_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 348)
      (fun v ↦ residualKernel.profStage1 v 348) 348 resNode348 = true := by
  decide +kernel

/-- The packed pairings at the node `349`. -/
def resNode349 : ℕ := precomputed% 26775 0x4d82585785ed095d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 349)
    (fun v ↦ residualKernel.profStage1 v 349) 349)

/-- At `β = 349π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode349`. -/
theorem resNode349_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 349)
      (fun v ↦ residualKernel.profStage1 v 349) 349 resNode349 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
