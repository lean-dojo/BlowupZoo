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
# The residual pairings at the nodes 625 to 649

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `625`. -/
def resNode625 : ℕ := precomputed% 26775 0x021a7b4ad370249d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 625)
    (fun v ↦ residualKernel.profStage1 v 625) 625)

/-- At `β = 625π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode625`. -/
theorem resNode625_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 625)
      (fun v ↦ residualKernel.profStage1 v 625) 625 resNode625 = true := by
  decide +kernel

/-- The packed pairings at the node `626`. -/
def resNode626 : ℕ := precomputed% 26775 0xe721d68dce3385fe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 626)
    (fun v ↦ residualKernel.profStage1 v 626) 626)

/-- At `β = 626π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode626`. -/
theorem resNode626_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 626)
      (fun v ↦ residualKernel.profStage1 v 626) 626 resNode626 = true := by
  decide +kernel

/-- The packed pairings at the node `627`. -/
def resNode627 : ℕ := precomputed% 26775 0xe3f134d80195a4a1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 627)
    (fun v ↦ residualKernel.profStage1 v 627) 627)

/-- At `β = 627π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode627`. -/
theorem resNode627_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 627)
      (fun v ↦ residualKernel.profStage1 v 627) 627 resNode627 = true := by
  decide +kernel

/-- The packed pairings at the node `628`. -/
def resNode628 : ℕ := precomputed% 26775 0x7aafa98ef0c30008
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 628)
    (fun v ↦ residualKernel.profStage1 v 628) 628)

/-- At `β = 628π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode628`. -/
theorem resNode628_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 628)
      (fun v ↦ residualKernel.profStage1 v 628) 628 resNode628 = true := by
  decide +kernel

/-- The packed pairings at the node `629`. -/
def resNode629 : ℕ := precomputed% 26775 0xc8ef40853c401484
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 629)
    (fun v ↦ residualKernel.profStage1 v 629) 629)

/-- At `β = 629π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode629`. -/
theorem resNode629_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 629)
      (fun v ↦ residualKernel.profStage1 v 629) 629 resNode629 = true := by
  decide +kernel

/-- The packed pairings at the node `630`. -/
def resNode630 : ℕ := precomputed% 26775 0x4dd33781b82c5084
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 630)
    (fun v ↦ residualKernel.profStage1 v 630) 630)

/-- At `β = 630π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode630`. -/
theorem resNode630_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 630)
      (fun v ↦ residualKernel.profStage1 v 630) 630 resNode630 = true := by
  decide +kernel

/-- The packed pairings at the node `631`. -/
def resNode631 : ℕ := precomputed% 26775 0x332bfa26eb85dc25
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 631)
    (fun v ↦ residualKernel.profStage1 v 631) 631)

/-- At `β = 631π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode631`. -/
theorem resNode631_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 631)
      (fun v ↦ residualKernel.profStage1 v 631) 631 resNode631 = true := by
  decide +kernel

/-- The packed pairings at the node `632`. -/
def resNode632 : ℕ := precomputed% 26775 0x03e6535fb0b858cc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 632)
    (fun v ↦ residualKernel.profStage1 v 632) 632)

/-- At `β = 632π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode632`. -/
theorem resNode632_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 632)
      (fun v ↦ residualKernel.profStage1 v 632) 632 resNode632 = true := by
  decide +kernel

/-- The packed pairings at the node `633`. -/
def resNode633 : ℕ := precomputed% 26775 0xb295d18e8a03bdca
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 633)
    (fun v ↦ residualKernel.profStage1 v 633) 633)

/-- At `β = 633π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode633`. -/
theorem resNode633_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 633)
      (fun v ↦ residualKernel.profStage1 v 633) 633 resNode633 = true := by
  decide +kernel

/-- The packed pairings at the node `634`. -/
def resNode634 : ℕ := precomputed% 26775 0x462615edbf5f6c07
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 634)
    (fun v ↦ residualKernel.profStage1 v 634) 634)

/-- At `β = 634π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode634`. -/
theorem resNode634_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 634)
      (fun v ↦ residualKernel.profStage1 v 634) 634 resNode634 = true := by
  decide +kernel

/-- The packed pairings at the node `635`. -/
def resNode635 : ℕ := precomputed% 26775 0x3909d6c4f9480a32
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 635)
    (fun v ↦ residualKernel.profStage1 v 635) 635)

/-- At `β = 635π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode635`. -/
theorem resNode635_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 635)
      (fun v ↦ residualKernel.profStage1 v 635) 635 resNode635 = true := by
  decide +kernel

/-- The packed pairings at the node `636`. -/
def resNode636 : ℕ := precomputed% 26775 0xcee4e4c82cdd5872
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 636)
    (fun v ↦ residualKernel.profStage1 v 636) 636)

/-- At `β = 636π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode636`. -/
theorem resNode636_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 636)
      (fun v ↦ residualKernel.profStage1 v 636) 636 resNode636 = true := by
  decide +kernel

/-- The packed pairings at the node `637`. -/
def resNode637 : ℕ := precomputed% 26775 0x467c35f879d81170
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 637)
    (fun v ↦ residualKernel.profStage1 v 637) 637)

/-- At `β = 637π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode637`. -/
theorem resNode637_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 637)
      (fun v ↦ residualKernel.profStage1 v 637) 637 resNode637 = true := by
  decide +kernel

/-- The packed pairings at the node `638`. -/
def resNode638 : ℕ := precomputed% 26775 0x1394a9f5b5cb0ccc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 638)
    (fun v ↦ residualKernel.profStage1 v 638) 638)

/-- At `β = 638π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode638`. -/
theorem resNode638_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 638)
      (fun v ↦ residualKernel.profStage1 v 638) 638 resNode638 = true := by
  decide +kernel

/-- The packed pairings at the node `639`. -/
def resNode639 : ℕ := precomputed% 26775 0x32dd36e6670d0bf2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 639)
    (fun v ↦ residualKernel.profStage1 v 639) 639)

/-- At `β = 639π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode639`. -/
theorem resNode639_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 639)
      (fun v ↦ residualKernel.profStage1 v 639) 639 resNode639 = true := by
  decide +kernel

/-- The packed pairings at the node `640`. -/
def resNode640 : ℕ := precomputed% 26775 0xfefe6a8df0ce1bb0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 640)
    (fun v ↦ residualKernel.profStage1 v 640) 640)

/-- At `β = 640π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode640`. -/
theorem resNode640_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 640)
      (fun v ↦ residualKernel.profStage1 v 640) 640 resNode640 = true := by
  decide +kernel

/-- The packed pairings at the node `641`. -/
def resNode641 : ℕ := precomputed% 26775 0xe9f452676b7c7734
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 641)
    (fun v ↦ residualKernel.profStage1 v 641) 641)

/-- At `β = 641π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode641`. -/
theorem resNode641_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 641)
      (fun v ↦ residualKernel.profStage1 v 641) 641 resNode641 = true := by
  decide +kernel

/-- The packed pairings at the node `642`. -/
def resNode642 : ℕ := precomputed% 26775 0x0c1515aa8bd64717
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 642)
    (fun v ↦ residualKernel.profStage1 v 642) 642)

/-- At `β = 642π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode642`. -/
theorem resNode642_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 642)
      (fun v ↦ residualKernel.profStage1 v 642) 642 resNode642 = true := by
  decide +kernel

/-- The packed pairings at the node `643`. -/
def resNode643 : ℕ := precomputed% 26775 0xb76d85c2db48d9e8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 643)
    (fun v ↦ residualKernel.profStage1 v 643) 643)

/-- At `β = 643π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode643`. -/
theorem resNode643_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 643)
      (fun v ↦ residualKernel.profStage1 v 643) 643 resNode643 = true := by
  decide +kernel

/-- The packed pairings at the node `644`. -/
def resNode644 : ℕ := precomputed% 26775 0x5a74a42866516dc6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 644)
    (fun v ↦ residualKernel.profStage1 v 644) 644)

/-- At `β = 644π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode644`. -/
theorem resNode644_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 644)
      (fun v ↦ residualKernel.profStage1 v 644) 644 resNode644 = true := by
  decide +kernel

/-- The packed pairings at the node `645`. -/
def resNode645 : ℕ := precomputed% 26775 0x1d1bd8097b3f4d43
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 645)
    (fun v ↦ residualKernel.profStage1 v 645) 645)

/-- At `β = 645π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode645`. -/
theorem resNode645_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 645)
      (fun v ↦ residualKernel.profStage1 v 645) 645 resNode645 = true := by
  decide +kernel

/-- The packed pairings at the node `646`. -/
def resNode646 : ℕ := precomputed% 26775 0x9724156c7f51211e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 646)
    (fun v ↦ residualKernel.profStage1 v 646) 646)

/-- At `β = 646π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode646`. -/
theorem resNode646_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 646)
      (fun v ↦ residualKernel.profStage1 v 646) 646 resNode646 = true := by
  decide +kernel

/-- The packed pairings at the node `647`. -/
def resNode647 : ℕ := precomputed% 26775 0x33e509937dedf77d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 647)
    (fun v ↦ residualKernel.profStage1 v 647) 647)

/-- At `β = 647π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode647`. -/
theorem resNode647_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 647)
      (fun v ↦ residualKernel.profStage1 v 647) 647 resNode647 = true := by
  decide +kernel

/-- The packed pairings at the node `648`. -/
def resNode648 : ℕ := precomputed% 26775 0xeaa9224e157792a3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 648)
    (fun v ↦ residualKernel.profStage1 v 648) 648)

/-- At `β = 648π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode648`. -/
theorem resNode648_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 648)
      (fun v ↦ residualKernel.profStage1 v 648) 648 resNode648 = true := by
  decide +kernel

/-- The packed pairings at the node `649`. -/
def resNode649 : ℕ := precomputed% 26775 0x58569f00c7b0d0f5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 649)
    (fun v ↦ residualKernel.profStage1 v 649) 649)

/-- At `β = 649π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode649`. -/
theorem resNode649_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 649)
      (fun v ↦ residualKernel.profStage1 v 649) 649 resNode649 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
