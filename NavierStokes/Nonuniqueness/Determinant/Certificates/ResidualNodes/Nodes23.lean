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
# The residual pairings at the nodes 575 to 599

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `575`. -/
def resNode575 : ℕ := precomputed% 26775 0xac6f910994d73cac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 575)
    (fun v ↦ residualKernel.profStage1 v 575) 575)

/-- At `β = 575π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode575`. -/
theorem resNode575_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 575)
      (fun v ↦ residualKernel.profStage1 v 575) 575 resNode575 = true := by
  decide +kernel

/-- The packed pairings at the node `576`. -/
def resNode576 : ℕ := precomputed% 26775 0x99a18877e931f0d1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 576)
    (fun v ↦ residualKernel.profStage1 v 576) 576)

/-- At `β = 576π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode576`. -/
theorem resNode576_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 576)
      (fun v ↦ residualKernel.profStage1 v 576) 576 resNode576 = true := by
  decide +kernel

/-- The packed pairings at the node `577`. -/
def resNode577 : ℕ := precomputed% 26775 0x70411e73c23928e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 577)
    (fun v ↦ residualKernel.profStage1 v 577) 577)

/-- At `β = 577π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode577`. -/
theorem resNode577_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 577)
      (fun v ↦ residualKernel.profStage1 v 577) 577 resNode577 = true := by
  decide +kernel

/-- The packed pairings at the node `578`. -/
def resNode578 : ℕ := precomputed% 26775 0xfb8bac4fed56fe61
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 578)
    (fun v ↦ residualKernel.profStage1 v 578) 578)

/-- At `β = 578π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode578`. -/
theorem resNode578_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 578)
      (fun v ↦ residualKernel.profStage1 v 578) 578 resNode578 = true := by
  decide +kernel

/-- The packed pairings at the node `579`. -/
def resNode579 : ℕ := precomputed% 26775 0x4c5af0d8d278649c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 579)
    (fun v ↦ residualKernel.profStage1 v 579) 579)

/-- At `β = 579π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode579`. -/
theorem resNode579_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 579)
      (fun v ↦ residualKernel.profStage1 v 579) 579 resNode579 = true := by
  decide +kernel

/-- The packed pairings at the node `580`. -/
def resNode580 : ℕ := precomputed% 26775 0x260242831d03b41e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 580)
    (fun v ↦ residualKernel.profStage1 v 580) 580)

/-- At `β = 580π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode580`. -/
theorem resNode580_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 580)
      (fun v ↦ residualKernel.profStage1 v 580) 580 resNode580 = true := by
  decide +kernel

/-- The packed pairings at the node `581`. -/
def resNode581 : ℕ := precomputed% 26775 0xa837e228c35c62f4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 581)
    (fun v ↦ residualKernel.profStage1 v 581) 581)

/-- At `β = 581π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode581`. -/
theorem resNode581_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 581)
      (fun v ↦ residualKernel.profStage1 v 581) 581 resNode581 = true := by
  decide +kernel

/-- The packed pairings at the node `582`. -/
def resNode582 : ℕ := precomputed% 26775 0xaae6bf4fc0777efd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 582)
    (fun v ↦ residualKernel.profStage1 v 582) 582)

/-- At `β = 582π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode582`. -/
theorem resNode582_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 582)
      (fun v ↦ residualKernel.profStage1 v 582) 582 resNode582 = true := by
  decide +kernel

/-- The packed pairings at the node `583`. -/
def resNode583 : ℕ := precomputed% 26775 0xf1e883170901ff80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 583)
    (fun v ↦ residualKernel.profStage1 v 583) 583)

/-- At `β = 583π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode583`. -/
theorem resNode583_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 583)
      (fun v ↦ residualKernel.profStage1 v 583) 583 resNode583 = true := by
  decide +kernel

/-- The packed pairings at the node `584`. -/
def resNode584 : ℕ := precomputed% 26775 0x14a376a654a03a9a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 584)
    (fun v ↦ residualKernel.profStage1 v 584) 584)

/-- At `β = 584π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode584`. -/
theorem resNode584_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 584)
      (fun v ↦ residualKernel.profStage1 v 584) 584 resNode584 = true := by
  decide +kernel

/-- The packed pairings at the node `585`. -/
def resNode585 : ℕ := precomputed% 26775 0x61290ca6cffb2708
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 585)
    (fun v ↦ residualKernel.profStage1 v 585) 585)

/-- At `β = 585π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode585`. -/
theorem resNode585_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 585)
      (fun v ↦ residualKernel.profStage1 v 585) 585 resNode585 = true := by
  decide +kernel

/-- The packed pairings at the node `586`. -/
def resNode586 : ℕ := precomputed% 26775 0x1b9743ce6cf00f30
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 586)
    (fun v ↦ residualKernel.profStage1 v 586) 586)

/-- At `β = 586π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode586`. -/
theorem resNode586_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 586)
      (fun v ↦ residualKernel.profStage1 v 586) 586 resNode586 = true := by
  decide +kernel

/-- The packed pairings at the node `587`. -/
def resNode587 : ℕ := precomputed% 26775 0xc782273664a8d5a1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 587)
    (fun v ↦ residualKernel.profStage1 v 587) 587)

/-- At `β = 587π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode587`. -/
theorem resNode587_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 587)
      (fun v ↦ residualKernel.profStage1 v 587) 587 resNode587 = true := by
  decide +kernel

/-- The packed pairings at the node `588`. -/
def resNode588 : ℕ := precomputed% 26775 0x2bf3776f74ce3032
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 588)
    (fun v ↦ residualKernel.profStage1 v 588) 588)

/-- At `β = 588π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode588`. -/
theorem resNode588_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 588)
      (fun v ↦ residualKernel.profStage1 v 588) 588 resNode588 = true := by
  decide +kernel

/-- The packed pairings at the node `589`. -/
def resNode589 : ℕ := precomputed% 26775 0x116b1817259712db
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 589)
    (fun v ↦ residualKernel.profStage1 v 589) 589)

/-- At `β = 589π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode589`. -/
theorem resNode589_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 589)
      (fun v ↦ residualKernel.profStage1 v 589) 589 resNode589 = true := by
  decide +kernel

/-- The packed pairings at the node `590`. -/
def resNode590 : ℕ := precomputed% 26775 0xa40cd570baa0a2de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 590)
    (fun v ↦ residualKernel.profStage1 v 590) 590)

/-- At `β = 590π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode590`. -/
theorem resNode590_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 590)
      (fun v ↦ residualKernel.profStage1 v 590) 590 resNode590 = true := by
  decide +kernel

/-- The packed pairings at the node `591`. -/
def resNode591 : ℕ := precomputed% 26775 0xb538b0cc202e92b9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 591)
    (fun v ↦ residualKernel.profStage1 v 591) 591)

/-- At `β = 591π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode591`. -/
theorem resNode591_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 591)
      (fun v ↦ residualKernel.profStage1 v 591) 591 resNode591 = true := by
  decide +kernel

/-- The packed pairings at the node `592`. -/
def resNode592 : ℕ := precomputed% 26775 0xf64fbec4d02d6774
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 592)
    (fun v ↦ residualKernel.profStage1 v 592) 592)

/-- At `β = 592π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode592`. -/
theorem resNode592_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 592)
      (fun v ↦ residualKernel.profStage1 v 592) 592 resNode592 = true := by
  decide +kernel

/-- The packed pairings at the node `593`. -/
def resNode593 : ℕ := precomputed% 26775 0x45d182bb4acac4da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 593)
    (fun v ↦ residualKernel.profStage1 v 593) 593)

/-- At `β = 593π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode593`. -/
theorem resNode593_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 593)
      (fun v ↦ residualKernel.profStage1 v 593) 593 resNode593 = true := by
  decide +kernel

/-- The packed pairings at the node `594`. -/
def resNode594 : ℕ := precomputed% 26775 0xd53b04afb64866a6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 594)
    (fun v ↦ residualKernel.profStage1 v 594) 594)

/-- At `β = 594π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode594`. -/
theorem resNode594_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 594)
      (fun v ↦ residualKernel.profStage1 v 594) 594 resNode594 = true := by
  decide +kernel

/-- The packed pairings at the node `595`. -/
def resNode595 : ℕ := precomputed% 26775 0xb7196a14982e6954
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 595)
    (fun v ↦ residualKernel.profStage1 v 595) 595)

/-- At `β = 595π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode595`. -/
theorem resNode595_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 595)
      (fun v ↦ residualKernel.profStage1 v 595) 595 resNode595 = true := by
  decide +kernel

/-- The packed pairings at the node `596`. -/
def resNode596 : ℕ := precomputed% 26775 0xadb02ada7b543bb3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 596)
    (fun v ↦ residualKernel.profStage1 v 596) 596)

/-- At `β = 596π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode596`. -/
theorem resNode596_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 596)
      (fun v ↦ residualKernel.profStage1 v 596) 596 resNode596 = true := by
  decide +kernel

/-- The packed pairings at the node `597`. -/
def resNode597 : ℕ := precomputed% 26775 0x1d30cbd54cffba6a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 597)
    (fun v ↦ residualKernel.profStage1 v 597) 597)

/-- At `β = 597π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode597`. -/
theorem resNode597_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 597)
      (fun v ↦ residualKernel.profStage1 v 597) 597 resNode597 = true := by
  decide +kernel

/-- The packed pairings at the node `598`. -/
def resNode598 : ℕ := precomputed% 26775 0x07dc1ef71cb3db21
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 598)
    (fun v ↦ residualKernel.profStage1 v 598) 598)

/-- At `β = 598π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode598`. -/
theorem resNode598_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 598)
      (fun v ↦ residualKernel.profStage1 v 598) 598 resNode598 = true := by
  decide +kernel

/-- The packed pairings at the node `599`. -/
def resNode599 : ℕ := precomputed% 26775 0x24479d1e0e0aef7c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 599)
    (fun v ↦ residualKernel.profStage1 v 599) 599)

/-- At `β = 599π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode599`. -/
theorem resNode599_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 599)
      (fun v ↦ residualKernel.profStage1 v 599) 599 resNode599 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
