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
# The residual pairings at the nodes 450 to 474

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `450`. -/
def resNode450 : ℕ := precomputed% 26775 0xa744c178988edada
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 450)
    (fun v ↦ residualKernel.profStage1 v 450) 450)

/-- At `β = 450π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode450`. -/
theorem resNode450_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 450)
      (fun v ↦ residualKernel.profStage1 v 450) 450 resNode450 = true := by
  decide +kernel

/-- The packed pairings at the node `451`. -/
def resNode451 : ℕ := precomputed% 26775 0x0a1395ab20ba7b3e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 451)
    (fun v ↦ residualKernel.profStage1 v 451) 451)

/-- At `β = 451π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode451`. -/
theorem resNode451_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 451)
      (fun v ↦ residualKernel.profStage1 v 451) 451 resNode451 = true := by
  decide +kernel

/-- The packed pairings at the node `452`. -/
def resNode452 : ℕ := precomputed% 26775 0x7d79a6709e7e4507
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 452)
    (fun v ↦ residualKernel.profStage1 v 452) 452)

/-- At `β = 452π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode452`. -/
theorem resNode452_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 452)
      (fun v ↦ residualKernel.profStage1 v 452) 452 resNode452 = true := by
  decide +kernel

/-- The packed pairings at the node `453`. -/
def resNode453 : ℕ := precomputed% 26775 0x537e817f0fd966af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 453)
    (fun v ↦ residualKernel.profStage1 v 453) 453)

/-- At `β = 453π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode453`. -/
theorem resNode453_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 453)
      (fun v ↦ residualKernel.profStage1 v 453) 453 resNode453 = true := by
  decide +kernel

/-- The packed pairings at the node `454`. -/
def resNode454 : ℕ := precomputed% 26775 0x1c148449c3d9a308
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 454)
    (fun v ↦ residualKernel.profStage1 v 454) 454)

/-- At `β = 454π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode454`. -/
theorem resNode454_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 454)
      (fun v ↦ residualKernel.profStage1 v 454) 454 resNode454 = true := by
  decide +kernel

/-- The packed pairings at the node `455`. -/
def resNode455 : ℕ := precomputed% 26775 0x4dc431df82a4dca3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 455)
    (fun v ↦ residualKernel.profStage1 v 455) 455)

/-- At `β = 455π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode455`. -/
theorem resNode455_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 455)
      (fun v ↦ residualKernel.profStage1 v 455) 455 resNode455 = true := by
  decide +kernel

/-- The packed pairings at the node `456`. -/
def resNode456 : ℕ := precomputed% 26775 0x681151f1dfad586e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 456)
    (fun v ↦ residualKernel.profStage1 v 456) 456)

/-- At `β = 456π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode456`. -/
theorem resNode456_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 456)
      (fun v ↦ residualKernel.profStage1 v 456) 456 resNode456 = true := by
  decide +kernel

/-- The packed pairings at the node `457`. -/
def resNode457 : ℕ := precomputed% 26775 0x643f388679675b67
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 457)
    (fun v ↦ residualKernel.profStage1 v 457) 457)

/-- At `β = 457π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode457`. -/
theorem resNode457_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 457)
      (fun v ↦ residualKernel.profStage1 v 457) 457 resNode457 = true := by
  decide +kernel

/-- The packed pairings at the node `458`. -/
def resNode458 : ℕ := precomputed% 26775 0x89ce4cd840d3543b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 458)
    (fun v ↦ residualKernel.profStage1 v 458) 458)

/-- At `β = 458π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode458`. -/
theorem resNode458_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 458)
      (fun v ↦ residualKernel.profStage1 v 458) 458 resNode458 = true := by
  decide +kernel

/-- The packed pairings at the node `459`. -/
def resNode459 : ℕ := precomputed% 26775 0x9b8b865afb936a29
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 459)
    (fun v ↦ residualKernel.profStage1 v 459) 459)

/-- At `β = 459π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode459`. -/
theorem resNode459_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 459)
      (fun v ↦ residualKernel.profStage1 v 459) 459 resNode459 = true := by
  decide +kernel

/-- The packed pairings at the node `460`. -/
def resNode460 : ℕ := precomputed% 26775 0x56898681ee4bf4b1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 460)
    (fun v ↦ residualKernel.profStage1 v 460) 460)

/-- At `β = 460π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode460`. -/
theorem resNode460_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 460)
      (fun v ↦ residualKernel.profStage1 v 460) 460 resNode460 = true := by
  decide +kernel

/-- The packed pairings at the node `461`. -/
def resNode461 : ℕ := precomputed% 26775 0x78bf5b115cab5656
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 461)
    (fun v ↦ residualKernel.profStage1 v 461) 461)

/-- At `β = 461π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode461`. -/
theorem resNode461_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 461)
      (fun v ↦ residualKernel.profStage1 v 461) 461 resNode461 = true := by
  decide +kernel

/-- The packed pairings at the node `462`. -/
def resNode462 : ℕ := precomputed% 26775 0x2c1dcdbd4774e5dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 462)
    (fun v ↦ residualKernel.profStage1 v 462) 462)

/-- At `β = 462π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode462`. -/
theorem resNode462_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 462)
      (fun v ↦ residualKernel.profStage1 v 462) 462 resNode462 = true := by
  decide +kernel

/-- The packed pairings at the node `463`. -/
def resNode463 : ℕ := precomputed% 26775 0x7051575380185df1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 463)
    (fun v ↦ residualKernel.profStage1 v 463) 463)

/-- At `β = 463π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode463`. -/
theorem resNode463_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 463)
      (fun v ↦ residualKernel.profStage1 v 463) 463 resNode463 = true := by
  decide +kernel

/-- The packed pairings at the node `464`. -/
def resNode464 : ℕ := precomputed% 26775 0x493d68ce74ee386f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 464)
    (fun v ↦ residualKernel.profStage1 v 464) 464)

/-- At `β = 464π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode464`. -/
theorem resNode464_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 464)
      (fun v ↦ residualKernel.profStage1 v 464) 464 resNode464 = true := by
  decide +kernel

/-- The packed pairings at the node `465`. -/
def resNode465 : ℕ := precomputed% 26775 0xb941a093efa65868
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 465)
    (fun v ↦ residualKernel.profStage1 v 465) 465)

/-- At `β = 465π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode465`. -/
theorem resNode465_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 465)
      (fun v ↦ residualKernel.profStage1 v 465) 465 resNode465 = true := by
  decide +kernel

/-- The packed pairings at the node `466`. -/
def resNode466 : ℕ := precomputed% 26775 0xa386ccc8e37fb86b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 466)
    (fun v ↦ residualKernel.profStage1 v 466) 466)

/-- At `β = 466π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode466`. -/
theorem resNode466_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 466)
      (fun v ↦ residualKernel.profStage1 v 466) 466 resNode466 = true := by
  decide +kernel

/-- The packed pairings at the node `467`. -/
def resNode467 : ℕ := precomputed% 26775 0x0184fb6af8219e6e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 467)
    (fun v ↦ residualKernel.profStage1 v 467) 467)

/-- At `β = 467π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode467`. -/
theorem resNode467_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 467)
      (fun v ↦ residualKernel.profStage1 v 467) 467 resNode467 = true := by
  decide +kernel

/-- The packed pairings at the node `468`. -/
def resNode468 : ℕ := precomputed% 26775 0x1e220df18bba0292
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 468)
    (fun v ↦ residualKernel.profStage1 v 468) 468)

/-- At `β = 468π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode468`. -/
theorem resNode468_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 468)
      (fun v ↦ residualKernel.profStage1 v 468) 468 resNode468 = true := by
  decide +kernel

/-- The packed pairings at the node `469`. -/
def resNode469 : ℕ := precomputed% 26775 0xb24635786d69ca0e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 469)
    (fun v ↦ residualKernel.profStage1 v 469) 469)

/-- At `β = 469π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode469`. -/
theorem resNode469_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 469)
      (fun v ↦ residualKernel.profStage1 v 469) 469 resNode469 = true := by
  decide +kernel

/-- The packed pairings at the node `470`. -/
def resNode470 : ℕ := precomputed% 26775 0xf0b17cf0ab475f42
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 470)
    (fun v ↦ residualKernel.profStage1 v 470) 470)

/-- At `β = 470π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode470`. -/
theorem resNode470_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 470)
      (fun v ↦ residualKernel.profStage1 v 470) 470 resNode470 = true := by
  decide +kernel

/-- The packed pairings at the node `471`. -/
def resNode471 : ℕ := precomputed% 26775 0xa7de7ad15de05406
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 471)
    (fun v ↦ residualKernel.profStage1 v 471) 471)

/-- At `β = 471π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode471`. -/
theorem resNode471_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 471)
      (fun v ↦ residualKernel.profStage1 v 471) 471 resNode471 = true := by
  decide +kernel

/-- The packed pairings at the node `472`. -/
def resNode472 : ℕ := precomputed% 26775 0x59511f0ca4ea6b0a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 472)
    (fun v ↦ residualKernel.profStage1 v 472) 472)

/-- At `β = 472π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode472`. -/
theorem resNode472_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 472)
      (fun v ↦ residualKernel.profStage1 v 472) 472 resNode472 = true := by
  decide +kernel

/-- The packed pairings at the node `473`. -/
def resNode473 : ℕ := precomputed% 26775 0x7167d6a9f173b52b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 473)
    (fun v ↦ residualKernel.profStage1 v 473) 473)

/-- At `β = 473π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode473`. -/
theorem resNode473_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 473)
      (fun v ↦ residualKernel.profStage1 v 473) 473 resNode473 = true := by
  decide +kernel

/-- The packed pairings at the node `474`. -/
def resNode474 : ℕ := precomputed% 26775 0x6c438941a7eafa02
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 474)
    (fun v ↦ residualKernel.profStage1 v 474) 474)

/-- At `β = 474π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode474`. -/
theorem resNode474_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 474)
      (fun v ↦ residualKernel.profStage1 v 474) 474 resNode474 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
