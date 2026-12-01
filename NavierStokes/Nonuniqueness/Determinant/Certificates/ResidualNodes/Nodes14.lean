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
# The residual pairings at the nodes 350 to 374

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `350`. -/
def resNode350 : ℕ := precomputed% 26775 0xa8c2a99c1600df20
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 350)
    (fun v ↦ residualKernel.profStage1 v 350) 350)

/-- At `β = 350π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode350`. -/
theorem resNode350_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 350)
      (fun v ↦ residualKernel.profStage1 v 350) 350 resNode350 = true := by
  decide +kernel

/-- The packed pairings at the node `351`. -/
def resNode351 : ℕ := precomputed% 26775 0x7c333ff62f874ea4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 351)
    (fun v ↦ residualKernel.profStage1 v 351) 351)

/-- At `β = 351π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode351`. -/
theorem resNode351_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 351)
      (fun v ↦ residualKernel.profStage1 v 351) 351 resNode351 = true := by
  decide +kernel

/-- The packed pairings at the node `352`. -/
def resNode352 : ℕ := precomputed% 26775 0xd7c944a4fd68d4d7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 352)
    (fun v ↦ residualKernel.profStage1 v 352) 352)

/-- At `β = 352π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode352`. -/
theorem resNode352_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 352)
      (fun v ↦ residualKernel.profStage1 v 352) 352 resNode352 = true := by
  decide +kernel

/-- The packed pairings at the node `353`. -/
def resNode353 : ℕ := precomputed% 26775 0xadf825245d754545
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 353)
    (fun v ↦ residualKernel.profStage1 v 353) 353)

/-- At `β = 353π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode353`. -/
theorem resNode353_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 353)
      (fun v ↦ residualKernel.profStage1 v 353) 353 resNode353 = true := by
  decide +kernel

/-- The packed pairings at the node `354`. -/
def resNode354 : ℕ := precomputed% 26775 0xa667774686784ad9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 354)
    (fun v ↦ residualKernel.profStage1 v 354) 354)

/-- At `β = 354π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode354`. -/
theorem resNode354_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 354)
      (fun v ↦ residualKernel.profStage1 v 354) 354 resNode354 = true := by
  decide +kernel

/-- The packed pairings at the node `355`. -/
def resNode355 : ℕ := precomputed% 26775 0xe37c18f9c4557cf0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 355)
    (fun v ↦ residualKernel.profStage1 v 355) 355)

/-- At `β = 355π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode355`. -/
theorem resNode355_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 355)
      (fun v ↦ residualKernel.profStage1 v 355) 355 resNode355 = true := by
  decide +kernel

/-- The packed pairings at the node `356`. -/
def resNode356 : ℕ := precomputed% 26775 0xd5f9d785711be3b9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 356)
    (fun v ↦ residualKernel.profStage1 v 356) 356)

/-- At `β = 356π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode356`. -/
theorem resNode356_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 356)
      (fun v ↦ residualKernel.profStage1 v 356) 356 resNode356 = true := by
  decide +kernel

/-- The packed pairings at the node `357`. -/
def resNode357 : ℕ := precomputed% 26775 0x4efab1257b5ea07c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 357)
    (fun v ↦ residualKernel.profStage1 v 357) 357)

/-- At `β = 357π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode357`. -/
theorem resNode357_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 357)
      (fun v ↦ residualKernel.profStage1 v 357) 357 resNode357 = true := by
  decide +kernel

/-- The packed pairings at the node `358`. -/
def resNode358 : ℕ := precomputed% 26775 0xaa1a820633b96e6a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 358)
    (fun v ↦ residualKernel.profStage1 v 358) 358)

/-- At `β = 358π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode358`. -/
theorem resNode358_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 358)
      (fun v ↦ residualKernel.profStage1 v 358) 358 resNode358 = true := by
  decide +kernel

/-- The packed pairings at the node `359`. -/
def resNode359 : ℕ := precomputed% 26775 0x1ce960fd0c2ec17c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 359)
    (fun v ↦ residualKernel.profStage1 v 359) 359)

/-- At `β = 359π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode359`. -/
theorem resNode359_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 359)
      (fun v ↦ residualKernel.profStage1 v 359) 359 resNode359 = true := by
  decide +kernel

/-- The packed pairings at the node `360`. -/
def resNode360 : ℕ := precomputed% 26775 0x94dce7eb8c8aa73f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 360)
    (fun v ↦ residualKernel.profStage1 v 360) 360)

/-- At `β = 360π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode360`. -/
theorem resNode360_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 360)
      (fun v ↦ residualKernel.profStage1 v 360) 360 resNode360 = true := by
  decide +kernel

/-- The packed pairings at the node `361`. -/
def resNode361 : ℕ := precomputed% 26775 0xb7b4a33402c631f9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 361)
    (fun v ↦ residualKernel.profStage1 v 361) 361)

/-- At `β = 361π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode361`. -/
theorem resNode361_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 361)
      (fun v ↦ residualKernel.profStage1 v 361) 361 resNode361 = true := by
  decide +kernel

/-- The packed pairings at the node `362`. -/
def resNode362 : ℕ := precomputed% 26775 0xb4589ae31819e03c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 362)
    (fun v ↦ residualKernel.profStage1 v 362) 362)

/-- At `β = 362π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode362`. -/
theorem resNode362_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 362)
      (fun v ↦ residualKernel.profStage1 v 362) 362 resNode362 = true := by
  decide +kernel

/-- The packed pairings at the node `363`. -/
def resNode363 : ℕ := precomputed% 26775 0x71b21eb2bca33c78
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 363)
    (fun v ↦ residualKernel.profStage1 v 363) 363)

/-- At `β = 363π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode363`. -/
theorem resNode363_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 363)
      (fun v ↦ residualKernel.profStage1 v 363) 363 resNode363 = true := by
  decide +kernel

/-- The packed pairings at the node `364`. -/
def resNode364 : ℕ := precomputed% 26775 0x8112fd317f876682
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 364)
    (fun v ↦ residualKernel.profStage1 v 364) 364)

/-- At `β = 364π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode364`. -/
theorem resNode364_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 364)
      (fun v ↦ residualKernel.profStage1 v 364) 364 resNode364 = true := by
  decide +kernel

/-- The packed pairings at the node `365`. -/
def resNode365 : ℕ := precomputed% 26775 0x120912a03b72104b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 365)
    (fun v ↦ residualKernel.profStage1 v 365) 365)

/-- At `β = 365π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode365`. -/
theorem resNode365_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 365)
      (fun v ↦ residualKernel.profStage1 v 365) 365 resNode365 = true := by
  decide +kernel

/-- The packed pairings at the node `366`. -/
def resNode366 : ℕ := precomputed% 26775 0x5602a083a4e446c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 366)
    (fun v ↦ residualKernel.profStage1 v 366) 366)

/-- At `β = 366π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode366`. -/
theorem resNode366_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 366)
      (fun v ↦ residualKernel.profStage1 v 366) 366 resNode366 = true := by
  decide +kernel

/-- The packed pairings at the node `367`. -/
def resNode367 : ℕ := precomputed% 26775 0xe11890fe4fd3925b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 367)
    (fun v ↦ residualKernel.profStage1 v 367) 367)

/-- At `β = 367π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode367`. -/
theorem resNode367_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 367)
      (fun v ↦ residualKernel.profStage1 v 367) 367 resNode367 = true := by
  decide +kernel

/-- The packed pairings at the node `368`. -/
def resNode368 : ℕ := precomputed% 26775 0x05bbf984877e7e91
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 368)
    (fun v ↦ residualKernel.profStage1 v 368) 368)

/-- At `β = 368π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode368`. -/
theorem resNode368_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 368)
      (fun v ↦ residualKernel.profStage1 v 368) 368 resNode368 = true := by
  decide +kernel

/-- The packed pairings at the node `369`. -/
def resNode369 : ℕ := precomputed% 26775 0x2bfec715a8affba1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 369)
    (fun v ↦ residualKernel.profStage1 v 369) 369)

/-- At `β = 369π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode369`. -/
theorem resNode369_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 369)
      (fun v ↦ residualKernel.profStage1 v 369) 369 resNode369 = true := by
  decide +kernel

/-- The packed pairings at the node `370`. -/
def resNode370 : ℕ := precomputed% 26775 0xcced02465c037731
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 370)
    (fun v ↦ residualKernel.profStage1 v 370) 370)

/-- At `β = 370π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode370`. -/
theorem resNode370_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 370)
      (fun v ↦ residualKernel.profStage1 v 370) 370 resNode370 = true := by
  decide +kernel

/-- The packed pairings at the node `371`. -/
def resNode371 : ℕ := precomputed% 26775 0x64c1fb0acd03192a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 371)
    (fun v ↦ residualKernel.profStage1 v 371) 371)

/-- At `β = 371π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode371`. -/
theorem resNode371_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 371)
      (fun v ↦ residualKernel.profStage1 v 371) 371 resNode371 = true := by
  decide +kernel

/-- The packed pairings at the node `372`. -/
def resNode372 : ℕ := precomputed% 26775 0x2924cbfc5db3ac90
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 372)
    (fun v ↦ residualKernel.profStage1 v 372) 372)

/-- At `β = 372π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode372`. -/
theorem resNode372_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 372)
      (fun v ↦ residualKernel.profStage1 v 372) 372 resNode372 = true := by
  decide +kernel

/-- The packed pairings at the node `373`. -/
def resNode373 : ℕ := precomputed% 26775 0x68e3d1845cf3e427
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 373)
    (fun v ↦ residualKernel.profStage1 v 373) 373)

/-- At `β = 373π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode373`. -/
theorem resNode373_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 373)
      (fun v ↦ residualKernel.profStage1 v 373) 373 resNode373 = true := by
  decide +kernel

/-- The packed pairings at the node `374`. -/
def resNode374 : ℕ := precomputed% 26775 0x52c66801581eeac8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 374)
    (fun v ↦ residualKernel.profStage1 v 374) 374)

/-- At `β = 374π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode374`. -/
theorem resNode374_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 374)
      (fun v ↦ residualKernel.profStage1 v 374) 374 resNode374 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
