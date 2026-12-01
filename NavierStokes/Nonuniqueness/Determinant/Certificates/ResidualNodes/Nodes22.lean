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
# The residual pairings at the nodes 550 to 574

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `550`. -/
def resNode550 : ℕ := precomputed% 26775 0x6dd9969bfff57c78
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 550)
    (fun v ↦ residualKernel.profStage1 v 550) 550)

/-- At `β = 550π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode550`. -/
theorem resNode550_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 550)
      (fun v ↦ residualKernel.profStage1 v 550) 550 resNode550 = true := by
  decide +kernel

/-- The packed pairings at the node `551`. -/
def resNode551 : ℕ := precomputed% 26775 0xa24f28edcfc1c750
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 551)
    (fun v ↦ residualKernel.profStage1 v 551) 551)

/-- At `β = 551π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode551`. -/
theorem resNode551_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 551)
      (fun v ↦ residualKernel.profStage1 v 551) 551 resNode551 = true := by
  decide +kernel

/-- The packed pairings at the node `552`. -/
def resNode552 : ℕ := precomputed% 26775 0x137ea985d1ddef71
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 552)
    (fun v ↦ residualKernel.profStage1 v 552) 552)

/-- At `β = 552π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode552`. -/
theorem resNode552_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 552)
      (fun v ↦ residualKernel.profStage1 v 552) 552 resNode552 = true := by
  decide +kernel

/-- The packed pairings at the node `553`. -/
def resNode553 : ℕ := precomputed% 26775 0x7ebc6dafc7098afa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 553)
    (fun v ↦ residualKernel.profStage1 v 553) 553)

/-- At `β = 553π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode553`. -/
theorem resNode553_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 553)
      (fun v ↦ residualKernel.profStage1 v 553) 553 resNode553 = true := by
  decide +kernel

/-- The packed pairings at the node `554`. -/
def resNode554 : ℕ := precomputed% 26775 0xa1e079671add6bad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 554)
    (fun v ↦ residualKernel.profStage1 v 554) 554)

/-- At `β = 554π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode554`. -/
theorem resNode554_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 554)
      (fun v ↦ residualKernel.profStage1 v 554) 554 resNode554 = true := by
  decide +kernel

/-- The packed pairings at the node `555`. -/
def resNode555 : ℕ := precomputed% 26775 0x8aeeeb7763dbc6cb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 555)
    (fun v ↦ residualKernel.profStage1 v 555) 555)

/-- At `β = 555π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode555`. -/
theorem resNode555_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 555)
      (fun v ↦ residualKernel.profStage1 v 555) 555 resNode555 = true := by
  decide +kernel

/-- The packed pairings at the node `556`. -/
def resNode556 : ℕ := precomputed% 26775 0xed96e7e1d64f21eb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 556)
    (fun v ↦ residualKernel.profStage1 v 556) 556)

/-- At `β = 556π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode556`. -/
theorem resNode556_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 556)
      (fun v ↦ residualKernel.profStage1 v 556) 556 resNode556 = true := by
  decide +kernel

/-- The packed pairings at the node `557`. -/
def resNode557 : ℕ := precomputed% 26775 0x6ad611f0cca5c631
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 557)
    (fun v ↦ residualKernel.profStage1 v 557) 557)

/-- At `β = 557π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode557`. -/
theorem resNode557_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 557)
      (fun v ↦ residualKernel.profStage1 v 557) 557 resNode557 = true := by
  decide +kernel

/-- The packed pairings at the node `558`. -/
def resNode558 : ℕ := precomputed% 26775 0x709e98b2427235a9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 558)
    (fun v ↦ residualKernel.profStage1 v 558) 558)

/-- At `β = 558π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode558`. -/
theorem resNode558_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 558)
      (fun v ↦ residualKernel.profStage1 v 558) 558 resNode558 = true := by
  decide +kernel

/-- The packed pairings at the node `559`. -/
def resNode559 : ℕ := precomputed% 26775 0x8667d90bac309f9c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 559)
    (fun v ↦ residualKernel.profStage1 v 559) 559)

/-- At `β = 559π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode559`. -/
theorem resNode559_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 559)
      (fun v ↦ residualKernel.profStage1 v 559) 559 resNode559 = true := by
  decide +kernel

/-- The packed pairings at the node `560`. -/
def resNode560 : ℕ := precomputed% 26775 0x65872a111d2e075a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 560)
    (fun v ↦ residualKernel.profStage1 v 560) 560)

/-- At `β = 560π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode560`. -/
theorem resNode560_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 560)
      (fun v ↦ residualKernel.profStage1 v 560) 560 resNode560 = true := by
  decide +kernel

/-- The packed pairings at the node `561`. -/
def resNode561 : ℕ := precomputed% 26775 0x28928c42a063a90e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 561)
    (fun v ↦ residualKernel.profStage1 v 561) 561)

/-- At `β = 561π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode561`. -/
theorem resNode561_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 561)
      (fun v ↦ residualKernel.profStage1 v 561) 561 resNode561 = true := by
  decide +kernel

/-- The packed pairings at the node `562`. -/
def resNode562 : ℕ := precomputed% 26775 0xb7e88feff2f619af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 562)
    (fun v ↦ residualKernel.profStage1 v 562) 562)

/-- At `β = 562π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode562`. -/
theorem resNode562_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 562)
      (fun v ↦ residualKernel.profStage1 v 562) 562 resNode562 = true := by
  decide +kernel

/-- The packed pairings at the node `563`. -/
def resNode563 : ℕ := precomputed% 26775 0xe505ec7ee23d8158
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 563)
    (fun v ↦ residualKernel.profStage1 v 563) 563)

/-- At `β = 563π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode563`. -/
theorem resNode563_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 563)
      (fun v ↦ residualKernel.profStage1 v 563) 563 resNode563 = true := by
  decide +kernel

/-- The packed pairings at the node `564`. -/
def resNode564 : ℕ := precomputed% 26775 0x1b93e6c16cf77d35
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 564)
    (fun v ↦ residualKernel.profStage1 v 564) 564)

/-- At `β = 564π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode564`. -/
theorem resNode564_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 564)
      (fun v ↦ residualKernel.profStage1 v 564) 564 resNode564 = true := by
  decide +kernel

/-- The packed pairings at the node `565`. -/
def resNode565 : ℕ := precomputed% 26775 0x668ad058b5063861
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 565)
    (fun v ↦ residualKernel.profStage1 v 565) 565)

/-- At `β = 565π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode565`. -/
theorem resNode565_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 565)
      (fun v ↦ residualKernel.profStage1 v 565) 565 resNode565 = true := by
  decide +kernel

/-- The packed pairings at the node `566`. -/
def resNode566 : ℕ := precomputed% 26775 0xba79d0c4cd488711
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 566)
    (fun v ↦ residualKernel.profStage1 v 566) 566)

/-- At `β = 566π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode566`. -/
theorem resNode566_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 566)
      (fun v ↦ residualKernel.profStage1 v 566) 566 resNode566 = true := by
  decide +kernel

/-- The packed pairings at the node `567`. -/
def resNode567 : ℕ := precomputed% 26775 0xf41ced668db9e17e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 567)
    (fun v ↦ residualKernel.profStage1 v 567) 567)

/-- At `β = 567π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode567`. -/
theorem resNode567_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 567)
      (fun v ↦ residualKernel.profStage1 v 567) 567 resNode567 = true := by
  decide +kernel

/-- The packed pairings at the node `568`. -/
def resNode568 : ℕ := precomputed% 26775 0xc3cbc52b7ebcc1b6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 568)
    (fun v ↦ residualKernel.profStage1 v 568) 568)

/-- At `β = 568π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode568`. -/
theorem resNode568_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 568)
      (fun v ↦ residualKernel.profStage1 v 568) 568 resNode568 = true := by
  decide +kernel

/-- The packed pairings at the node `569`. -/
def resNode569 : ℕ := precomputed% 26775 0x6bc2ec63d3b32b85
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 569)
    (fun v ↦ residualKernel.profStage1 v 569) 569)

/-- At `β = 569π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode569`. -/
theorem resNode569_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 569)
      (fun v ↦ residualKernel.profStage1 v 569) 569 resNode569 = true := by
  decide +kernel

/-- The packed pairings at the node `570`. -/
def resNode570 : ℕ := precomputed% 26775 0x784897ad04955370
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 570)
    (fun v ↦ residualKernel.profStage1 v 570) 570)

/-- At `β = 570π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode570`. -/
theorem resNode570_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 570)
      (fun v ↦ residualKernel.profStage1 v 570) 570 resNode570 = true := by
  decide +kernel

/-- The packed pairings at the node `571`. -/
def resNode571 : ℕ := precomputed% 26775 0xf8d1ab2f9cf333e2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 571)
    (fun v ↦ residualKernel.profStage1 v 571) 571)

/-- At `β = 571π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode571`. -/
theorem resNode571_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 571)
      (fun v ↦ residualKernel.profStage1 v 571) 571 resNode571 = true := by
  decide +kernel

/-- The packed pairings at the node `572`. -/
def resNode572 : ℕ := precomputed% 26775 0xa79020be48e7665f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 572)
    (fun v ↦ residualKernel.profStage1 v 572) 572)

/-- At `β = 572π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode572`. -/
theorem resNode572_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 572)
      (fun v ↦ residualKernel.profStage1 v 572) 572 resNode572 = true := by
  decide +kernel

/-- The packed pairings at the node `573`. -/
def resNode573 : ℕ := precomputed% 26775 0x89a9b60dde5248a6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 573)
    (fun v ↦ residualKernel.profStage1 v 573) 573)

/-- At `β = 573π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode573`. -/
theorem resNode573_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 573)
      (fun v ↦ residualKernel.profStage1 v 573) 573 resNode573 = true := by
  decide +kernel

/-- The packed pairings at the node `574`. -/
def resNode574 : ℕ := precomputed% 26775 0x97ff338f5332b3b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 574)
    (fun v ↦ residualKernel.profStage1 v 574) 574)

/-- At `β = 574π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode574`. -/
theorem resNode574_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 574)
      (fun v ↦ residualKernel.profStage1 v 574) 574 resNode574 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
