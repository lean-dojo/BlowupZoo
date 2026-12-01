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
# The residual pairings at the nodes 475 to 499

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `475`. -/
def resNode475 : ℕ := precomputed% 26775 0x0bfa499049f61472
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 475)
    (fun v ↦ residualKernel.profStage1 v 475) 475)

/-- At `β = 475π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode475`. -/
theorem resNode475_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 475)
      (fun v ↦ residualKernel.profStage1 v 475) 475 resNode475 = true := by
  decide +kernel

/-- The packed pairings at the node `476`. -/
def resNode476 : ℕ := precomputed% 26775 0x67da46d37423f926
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 476)
    (fun v ↦ residualKernel.profStage1 v 476) 476)

/-- At `β = 476π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode476`. -/
theorem resNode476_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 476)
      (fun v ↦ residualKernel.profStage1 v 476) 476 resNode476 = true := by
  decide +kernel

/-- The packed pairings at the node `477`. -/
def resNode477 : ℕ := precomputed% 26775 0x715e4c470881f70a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 477)
    (fun v ↦ residualKernel.profStage1 v 477) 477)

/-- At `β = 477π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode477`. -/
theorem resNode477_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 477)
      (fun v ↦ residualKernel.profStage1 v 477) 477 resNode477 = true := by
  decide +kernel

/-- The packed pairings at the node `478`. -/
def resNode478 : ℕ := precomputed% 26775 0x4bbb3f58e1b03473
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 478)
    (fun v ↦ residualKernel.profStage1 v 478) 478)

/-- At `β = 478π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode478`. -/
theorem resNode478_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 478)
      (fun v ↦ residualKernel.profStage1 v 478) 478 resNode478 = true := by
  decide +kernel

/-- The packed pairings at the node `479`. -/
def resNode479 : ℕ := precomputed% 26775 0x7d683eae38111a7d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 479)
    (fun v ↦ residualKernel.profStage1 v 479) 479)

/-- At `β = 479π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode479`. -/
theorem resNode479_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 479)
      (fun v ↦ residualKernel.profStage1 v 479) 479 resNode479 = true := by
  decide +kernel

/-- The packed pairings at the node `480`. -/
def resNode480 : ℕ := precomputed% 26775 0x1157492d69b0e1b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 480)
    (fun v ↦ residualKernel.profStage1 v 480) 480)

/-- At `β = 480π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode480`. -/
theorem resNode480_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 480)
      (fun v ↦ residualKernel.profStage1 v 480) 480 resNode480 = true := by
  decide +kernel

/-- The packed pairings at the node `481`. -/
def resNode481 : ℕ := precomputed% 26775 0x6e1195162c4a70c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 481)
    (fun v ↦ residualKernel.profStage1 v 481) 481)

/-- At `β = 481π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode481`. -/
theorem resNode481_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 481)
      (fun v ↦ residualKernel.profStage1 v 481) 481 resNode481 = true := by
  decide +kernel

/-- The packed pairings at the node `482`. -/
def resNode482 : ℕ := precomputed% 26775 0xddd93dde3b5ed31e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 482)
    (fun v ↦ residualKernel.profStage1 v 482) 482)

/-- At `β = 482π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode482`. -/
theorem resNode482_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 482)
      (fun v ↦ residualKernel.profStage1 v 482) 482 resNode482 = true := by
  decide +kernel

/-- The packed pairings at the node `483`. -/
def resNode483 : ℕ := precomputed% 26775 0x3b05b476cbf780af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 483)
    (fun v ↦ residualKernel.profStage1 v 483) 483)

/-- At `β = 483π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode483`. -/
theorem resNode483_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 483)
      (fun v ↦ residualKernel.profStage1 v 483) 483 resNode483 = true := by
  decide +kernel

/-- The packed pairings at the node `484`. -/
def resNode484 : ℕ := precomputed% 26775 0xb3ceac261f50606d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 484)
    (fun v ↦ residualKernel.profStage1 v 484) 484)

/-- At `β = 484π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode484`. -/
theorem resNode484_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 484)
      (fun v ↦ residualKernel.profStage1 v 484) 484 resNode484 = true := by
  decide +kernel

/-- The packed pairings at the node `485`. -/
def resNode485 : ℕ := precomputed% 26775 0x9a808b18d745f73a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 485)
    (fun v ↦ residualKernel.profStage1 v 485) 485)

/-- At `β = 485π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode485`. -/
theorem resNode485_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 485)
      (fun v ↦ residualKernel.profStage1 v 485) 485 resNode485 = true := by
  decide +kernel

/-- The packed pairings at the node `486`. -/
def resNode486 : ℕ := precomputed% 26775 0x69e2b8498284e676
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 486)
    (fun v ↦ residualKernel.profStage1 v 486) 486)

/-- At `β = 486π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode486`. -/
theorem resNode486_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 486)
      (fun v ↦ residualKernel.profStage1 v 486) 486 resNode486 = true := by
  decide +kernel

/-- The packed pairings at the node `487`. -/
def resNode487 : ℕ := precomputed% 26775 0x01224b4731569603
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 487)
    (fun v ↦ residualKernel.profStage1 v 487) 487)

/-- At `β = 487π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode487`. -/
theorem resNode487_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 487)
      (fun v ↦ residualKernel.profStage1 v 487) 487 resNode487 = true := by
  decide +kernel

/-- The packed pairings at the node `488`. -/
def resNode488 : ℕ := precomputed% 26775 0x57956b987a6b609f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 488)
    (fun v ↦ residualKernel.profStage1 v 488) 488)

/-- At `β = 488π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode488`. -/
theorem resNode488_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 488)
      (fun v ↦ residualKernel.profStage1 v 488) 488 resNode488 = true := by
  decide +kernel

/-- The packed pairings at the node `489`. -/
def resNode489 : ℕ := precomputed% 26775 0xf3ad5b0029aa80b8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 489)
    (fun v ↦ residualKernel.profStage1 v 489) 489)

/-- At `β = 489π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode489`. -/
theorem resNode489_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 489)
      (fun v ↦ residualKernel.profStage1 v 489) 489 resNode489 = true := by
  decide +kernel

/-- The packed pairings at the node `490`. -/
def resNode490 : ℕ := precomputed% 26775 0x5a8635d41ebb2406
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 490)
    (fun v ↦ residualKernel.profStage1 v 490) 490)

/-- At `β = 490π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode490`. -/
theorem resNode490_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 490)
      (fun v ↦ residualKernel.profStage1 v 490) 490 resNode490 = true := by
  decide +kernel

/-- The packed pairings at the node `491`. -/
def resNode491 : ℕ := precomputed% 26775 0x041fa21fe0b9dfb1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 491)
    (fun v ↦ residualKernel.profStage1 v 491) 491)

/-- At `β = 491π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode491`. -/
theorem resNode491_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 491)
      (fun v ↦ residualKernel.profStage1 v 491) 491 resNode491 = true := by
  decide +kernel

/-- The packed pairings at the node `492`. -/
def resNode492 : ℕ := precomputed% 26775 0x5401bdea8cc7e042
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 492)
    (fun v ↦ residualKernel.profStage1 v 492) 492)

/-- At `β = 492π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode492`. -/
theorem resNode492_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 492)
      (fun v ↦ residualKernel.profStage1 v 492) 492 resNode492 = true := by
  decide +kernel

/-- The packed pairings at the node `493`. -/
def resNode493 : ℕ := precomputed% 26775 0xbc6410aa21859028
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 493)
    (fun v ↦ residualKernel.profStage1 v 493) 493)

/-- At `β = 493π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode493`. -/
theorem resNode493_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 493)
      (fun v ↦ residualKernel.profStage1 v 493) 493 resNode493 = true := by
  decide +kernel

/-- The packed pairings at the node `494`. -/
def resNode494 : ℕ := precomputed% 26775 0x3ad5c93eac9d82ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 494)
    (fun v ↦ residualKernel.profStage1 v 494) 494)

/-- At `β = 494π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode494`. -/
theorem resNode494_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 494)
      (fun v ↦ residualKernel.profStage1 v 494) 494 resNode494 = true := by
  decide +kernel

/-- The packed pairings at the node `495`. -/
def resNode495 : ℕ := precomputed% 26775 0x0a3bdd679c48a38a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 495)
    (fun v ↦ residualKernel.profStage1 v 495) 495)

/-- At `β = 495π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode495`. -/
theorem resNode495_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 495)
      (fun v ↦ residualKernel.profStage1 v 495) 495 resNode495 = true := by
  decide +kernel

/-- The packed pairings at the node `496`. -/
def resNode496 : ℕ := precomputed% 26775 0xb0ffeead85505908
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 496)
    (fun v ↦ residualKernel.profStage1 v 496) 496)

/-- At `β = 496π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode496`. -/
theorem resNode496_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 496)
      (fun v ↦ residualKernel.profStage1 v 496) 496 resNode496 = true := by
  decide +kernel

/-- The packed pairings at the node `497`. -/
def resNode497 : ℕ := precomputed% 26775 0x9216f397168895a2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 497)
    (fun v ↦ residualKernel.profStage1 v 497) 497)

/-- At `β = 497π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode497`. -/
theorem resNode497_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 497)
      (fun v ↦ residualKernel.profStage1 v 497) 497 resNode497 = true := by
  decide +kernel

/-- The packed pairings at the node `498`. -/
def resNode498 : ℕ := precomputed% 26775 0x99ed1e5e4af879ee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 498)
    (fun v ↦ residualKernel.profStage1 v 498) 498)

/-- At `β = 498π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode498`. -/
theorem resNode498_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 498)
      (fun v ↦ residualKernel.profStage1 v 498) 498 resNode498 = true := by
  decide +kernel

/-- The packed pairings at the node `499`. -/
def resNode499 : ℕ := precomputed% 26775 0xbb54b4c205ca318f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 499)
    (fun v ↦ residualKernel.profStage1 v 499) 499)

/-- At `β = 499π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode499`. -/
theorem resNode499_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 499)
      (fun v ↦ residualKernel.profStage1 v 499) 499 resNode499 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
