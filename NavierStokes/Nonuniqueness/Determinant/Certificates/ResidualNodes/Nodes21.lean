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
# The residual pairings at the nodes 525 to 549

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `525`. -/
def resNode525 : ℕ := precomputed% 26775 0x6ca5e70f24e44cf7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 525)
    (fun v ↦ residualKernel.profStage1 v 525) 525)

/-- At `β = 525π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode525`. -/
theorem resNode525_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 525)
      (fun v ↦ residualKernel.profStage1 v 525) 525 resNode525 = true := by
  decide +kernel

/-- The packed pairings at the node `526`. -/
def resNode526 : ℕ := precomputed% 26775 0x1db39e7764b55df5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 526)
    (fun v ↦ residualKernel.profStage1 v 526) 526)

/-- At `β = 526π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode526`. -/
theorem resNode526_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 526)
      (fun v ↦ residualKernel.profStage1 v 526) 526 resNode526 = true := by
  decide +kernel

/-- The packed pairings at the node `527`. -/
def resNode527 : ℕ := precomputed% 26775 0xf0817690b2792dbe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 527)
    (fun v ↦ residualKernel.profStage1 v 527) 527)

/-- At `β = 527π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode527`. -/
theorem resNode527_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 527)
      (fun v ↦ residualKernel.profStage1 v 527) 527 resNode527 = true := by
  decide +kernel

/-- The packed pairings at the node `528`. -/
def resNode528 : ℕ := precomputed% 26775 0x115fa8e1a590c649
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 528)
    (fun v ↦ residualKernel.profStage1 v 528) 528)

/-- At `β = 528π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode528`. -/
theorem resNode528_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 528)
      (fun v ↦ residualKernel.profStage1 v 528) 528 resNode528 = true := by
  decide +kernel

/-- The packed pairings at the node `529`. -/
def resNode529 : ℕ := precomputed% 26775 0xc1c82d8d2653e8b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 529)
    (fun v ↦ residualKernel.profStage1 v 529) 529)

/-- At `β = 529π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode529`. -/
theorem resNode529_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 529)
      (fun v ↦ residualKernel.profStage1 v 529) 529 resNode529 = true := by
  decide +kernel

/-- The packed pairings at the node `530`. -/
def resNode530 : ℕ := precomputed% 26775 0xf5ad16a564d6a1de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 530)
    (fun v ↦ residualKernel.profStage1 v 530) 530)

/-- At `β = 530π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode530`. -/
theorem resNode530_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 530)
      (fun v ↦ residualKernel.profStage1 v 530) 530 resNode530 = true := by
  decide +kernel

/-- The packed pairings at the node `531`. -/
def resNode531 : ℕ := precomputed% 26775 0x2ac1754cbff4181c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 531)
    (fun v ↦ residualKernel.profStage1 v 531) 531)

/-- At `β = 531π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode531`. -/
theorem resNode531_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 531)
      (fun v ↦ residualKernel.profStage1 v 531) 531 resNode531 = true := by
  decide +kernel

/-- The packed pairings at the node `532`. -/
def resNode532 : ℕ := precomputed% 26775 0xc3525f63741dfd80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 532)
    (fun v ↦ residualKernel.profStage1 v 532) 532)

/-- At `β = 532π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode532`. -/
theorem resNode532_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 532)
      (fun v ↦ residualKernel.profStage1 v 532) 532 resNode532 = true := by
  decide +kernel

/-- The packed pairings at the node `533`. -/
def resNode533 : ℕ := precomputed% 26775 0x14a13871f0890b1d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 533)
    (fun v ↦ residualKernel.profStage1 v 533) 533)

/-- At `β = 533π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode533`. -/
theorem resNode533_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 533)
      (fun v ↦ residualKernel.profStage1 v 533) 533 resNode533 = true := by
  decide +kernel

/-- The packed pairings at the node `534`. -/
def resNode534 : ℕ := precomputed% 26775 0x009b7cb631025160
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 534)
    (fun v ↦ residualKernel.profStage1 v 534) 534)

/-- At `β = 534π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode534`. -/
theorem resNode534_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 534)
      (fun v ↦ residualKernel.profStage1 v 534) 534 resNode534 = true := by
  decide +kernel

/-- The packed pairings at the node `535`. -/
def resNode535 : ℕ := precomputed% 26775 0x6c26b7d72209690f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 535)
    (fun v ↦ residualKernel.profStage1 v 535) 535)

/-- At `β = 535π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode535`. -/
theorem resNode535_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 535)
      (fun v ↦ residualKernel.profStage1 v 535) 535 resNode535 = true := by
  decide +kernel

/-- The packed pairings at the node `536`. -/
def resNode536 : ℕ := precomputed% 26775 0x8ed2564587d8ec6b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 536)
    (fun v ↦ residualKernel.profStage1 v 536) 536)

/-- At `β = 536π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode536`. -/
theorem resNode536_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 536)
      (fun v ↦ residualKernel.profStage1 v 536) 536 resNode536 = true := by
  decide +kernel

/-- The packed pairings at the node `537`. -/
def resNode537 : ℕ := precomputed% 26775 0xac50e4f2f14090da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 537)
    (fun v ↦ residualKernel.profStage1 v 537) 537)

/-- At `β = 537π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode537`. -/
theorem resNode537_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 537)
      (fun v ↦ residualKernel.profStage1 v 537) 537 resNode537 = true := by
  decide +kernel

/-- The packed pairings at the node `538`. -/
def resNode538 : ℕ := precomputed% 26775 0x267af19ef28fd9c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 538)
    (fun v ↦ residualKernel.profStage1 v 538) 538)

/-- At `β = 538π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode538`. -/
theorem resNode538_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 538)
      (fun v ↦ residualKernel.profStage1 v 538) 538 resNode538 = true := by
  decide +kernel

/-- The packed pairings at the node `539`. -/
def resNode539 : ℕ := precomputed% 26775 0xd824976f73f15f8b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 539)
    (fun v ↦ residualKernel.profStage1 v 539) 539)

/-- At `β = 539π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode539`. -/
theorem resNode539_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 539)
      (fun v ↦ residualKernel.profStage1 v 539) 539 resNode539 = true := by
  decide +kernel

/-- The packed pairings at the node `540`. -/
def resNode540 : ℕ := precomputed% 26775 0x9227dde16f42e1e9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 540)
    (fun v ↦ residualKernel.profStage1 v 540) 540)

/-- At `β = 540π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode540`. -/
theorem resNode540_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 540)
      (fun v ↦ residualKernel.profStage1 v 540) 540 resNode540 = true := by
  decide +kernel

/-- The packed pairings at the node `541`. -/
def resNode541 : ℕ := precomputed% 26775 0x7639f14e5236995d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 541)
    (fun v ↦ residualKernel.profStage1 v 541) 541)

/-- At `β = 541π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode541`. -/
theorem resNode541_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 541)
      (fun v ↦ residualKernel.profStage1 v 541) 541 resNode541 = true := by
  decide +kernel

/-- The packed pairings at the node `542`. -/
def resNode542 : ℕ := precomputed% 26775 0x6fa10352408dbbbd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 542)
    (fun v ↦ residualKernel.profStage1 v 542) 542)

/-- At `β = 542π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode542`. -/
theorem resNode542_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 542)
      (fun v ↦ residualKernel.profStage1 v 542) 542 resNode542 = true := by
  decide +kernel

/-- The packed pairings at the node `543`. -/
def resNode543 : ℕ := precomputed% 26775 0x057e2e0b6d1609b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 543)
    (fun v ↦ residualKernel.profStage1 v 543) 543)

/-- At `β = 543π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode543`. -/
theorem resNode543_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 543)
      (fun v ↦ residualKernel.profStage1 v 543) 543 resNode543 = true := by
  decide +kernel

/-- The packed pairings at the node `544`. -/
def resNode544 : ℕ := precomputed% 26775 0xd0870f47c9b2802f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 544)
    (fun v ↦ residualKernel.profStage1 v 544) 544)

/-- At `β = 544π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode544`. -/
theorem resNode544_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 544)
      (fun v ↦ residualKernel.profStage1 v 544) 544 resNode544 = true := by
  decide +kernel

/-- The packed pairings at the node `545`. -/
def resNode545 : ℕ := precomputed% 26775 0x6348fc0fd2e06a93
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 545)
    (fun v ↦ residualKernel.profStage1 v 545) 545)

/-- At `β = 545π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode545`. -/
theorem resNode545_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 545)
      (fun v ↦ residualKernel.profStage1 v 545) 545 resNode545 = true := by
  decide +kernel

/-- The packed pairings at the node `546`. -/
def resNode546 : ℕ := precomputed% 26775 0xdf0c4cebbe16a191
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 546)
    (fun v ↦ residualKernel.profStage1 v 546) 546)

/-- At `β = 546π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode546`. -/
theorem resNode546_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 546)
      (fun v ↦ residualKernel.profStage1 v 546) 546 resNode546 = true := by
  decide +kernel

/-- The packed pairings at the node `547`. -/
def resNode547 : ℕ := precomputed% 26775 0x612be00e649ef976
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 547)
    (fun v ↦ residualKernel.profStage1 v 547) 547)

/-- At `β = 547π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode547`. -/
theorem resNode547_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 547)
      (fun v ↦ residualKernel.profStage1 v 547) 547 resNode547 = true := by
  decide +kernel

/-- The packed pairings at the node `548`. -/
def resNode548 : ℕ := precomputed% 26775 0x6d7b9df07f02b349
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 548)
    (fun v ↦ residualKernel.profStage1 v 548) 548)

/-- At `β = 548π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode548`. -/
theorem resNode548_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 548)
      (fun v ↦ residualKernel.profStage1 v 548) 548 resNode548 = true := by
  decide +kernel

/-- The packed pairings at the node `549`. -/
def resNode549 : ℕ := precomputed% 26775 0x49e4da341d1c75d0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 549)
    (fun v ↦ residualKernel.profStage1 v 549) 549)

/-- At `β = 549π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode549`. -/
theorem resNode549_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 549)
      (fun v ↦ residualKernel.profStage1 v 549) 549 resNode549 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
