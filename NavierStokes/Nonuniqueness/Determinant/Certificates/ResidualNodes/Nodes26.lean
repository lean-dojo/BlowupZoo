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
# The residual pairings at the nodes 650 to 674

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `650`. -/
def resNode650 : ℕ := precomputed% 26775 0x27b0e343f18a7ebe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 650)
    (fun v ↦ residualKernel.profStage1 v 650) 650)

/-- At `β = 650π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode650`. -/
theorem resNode650_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 650)
      (fun v ↦ residualKernel.profStage1 v 650) 650 resNode650 = true := by
  decide +kernel

/-- The packed pairings at the node `651`. -/
def resNode651 : ℕ := precomputed% 26775 0x0ffd818275bac747
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 651)
    (fun v ↦ residualKernel.profStage1 v 651) 651)

/-- At `β = 651π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode651`. -/
theorem resNode651_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 651)
      (fun v ↦ residualKernel.profStage1 v 651) 651 resNode651 = true := by
  decide +kernel

/-- The packed pairings at the node `652`. -/
def resNode652 : ℕ := precomputed% 26775 0x3bd1c50332774991
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 652)
    (fun v ↦ residualKernel.profStage1 v 652) 652)

/-- At `β = 652π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode652`. -/
theorem resNode652_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 652)
      (fun v ↦ residualKernel.profStage1 v 652) 652 resNode652 = true := by
  decide +kernel

/-- The packed pairings at the node `653`. -/
def resNode653 : ℕ := precomputed% 26775 0x8af8a005f04bfd5c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 653)
    (fun v ↦ residualKernel.profStage1 v 653) 653)

/-- At `β = 653π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode653`. -/
theorem resNode653_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 653)
      (fun v ↦ residualKernel.profStage1 v 653) 653 resNode653 = true := by
  decide +kernel

/-- The packed pairings at the node `654`. -/
def resNode654 : ℕ := precomputed% 26775 0x6cee55289a934d58
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 654)
    (fun v ↦ residualKernel.profStage1 v 654) 654)

/-- At `β = 654π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode654`. -/
theorem resNode654_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 654)
      (fun v ↦ residualKernel.profStage1 v 654) 654 resNode654 = true := by
  decide +kernel

/-- The packed pairings at the node `655`. -/
def resNode655 : ℕ := precomputed% 26775 0x867db95cb1cb4ab0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 655)
    (fun v ↦ residualKernel.profStage1 v 655) 655)

/-- At `β = 655π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode655`. -/
theorem resNode655_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 655)
      (fun v ↦ residualKernel.profStage1 v 655) 655 resNode655 = true := by
  decide +kernel

/-- The packed pairings at the node `656`. -/
def resNode656 : ℕ := precomputed% 26775 0x516b24ee4dced94a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 656)
    (fun v ↦ residualKernel.profStage1 v 656) 656)

/-- At `β = 656π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode656`. -/
theorem resNode656_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 656)
      (fun v ↦ residualKernel.profStage1 v 656) 656 resNode656 = true := by
  decide +kernel

/-- The packed pairings at the node `657`. -/
def resNode657 : ℕ := precomputed% 26775 0x688c9fce17e9af36
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 657)
    (fun v ↦ residualKernel.profStage1 v 657) 657)

/-- At `β = 657π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode657`. -/
theorem resNode657_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 657)
      (fun v ↦ residualKernel.profStage1 v 657) 657 resNode657 = true := by
  decide +kernel

/-- The packed pairings at the node `658`. -/
def resNode658 : ℕ := precomputed% 26775 0xab7d9e142ce6769a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 658)
    (fun v ↦ residualKernel.profStage1 v 658) 658)

/-- At `β = 658π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode658`. -/
theorem resNode658_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 658)
      (fun v ↦ residualKernel.profStage1 v 658) 658 resNode658 = true := by
  decide +kernel

/-- The packed pairings at the node `659`. -/
def resNode659 : ℕ := precomputed% 26775 0xdb37b0ba799e0a17
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 659)
    (fun v ↦ residualKernel.profStage1 v 659) 659)

/-- At `β = 659π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode659`. -/
theorem resNode659_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 659)
      (fun v ↦ residualKernel.profStage1 v 659) 659 resNode659 = true := by
  decide +kernel

/-- The packed pairings at the node `660`. -/
def resNode660 : ℕ := precomputed% 26775 0xaa1ddebd8a7129a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 660)
    (fun v ↦ residualKernel.profStage1 v 660) 660)

/-- At `β = 660π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode660`. -/
theorem resNode660_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 660)
      (fun v ↦ residualKernel.profStage1 v 660) 660 resNode660 = true := by
  decide +kernel

/-- The packed pairings at the node `661`. -/
def resNode661 : ℕ := precomputed% 26775 0x9e5358f637ca6e28
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 661)
    (fun v ↦ residualKernel.profStage1 v 661) 661)

/-- At `β = 661π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode661`. -/
theorem resNode661_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 661)
      (fun v ↦ residualKernel.profStage1 v 661) 661 resNode661 = true := by
  decide +kernel

/-- The packed pairings at the node `662`. -/
def resNode662 : ℕ := precomputed% 26775 0xbac0ebd5ce6e53ec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 662)
    (fun v ↦ residualKernel.profStage1 v 662) 662)

/-- At `β = 662π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode662`. -/
theorem resNode662_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 662)
      (fun v ↦ residualKernel.profStage1 v 662) 662 resNode662 = true := by
  decide +kernel

/-- The packed pairings at the node `663`. -/
def resNode663 : ℕ := precomputed% 26775 0x2492c992bcfbff21
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 663)
    (fun v ↦ residualKernel.profStage1 v 663) 663)

/-- At `β = 663π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode663`. -/
theorem resNode663_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 663)
      (fun v ↦ residualKernel.profStage1 v 663) 663 resNode663 = true := by
  decide +kernel

/-- The packed pairings at the node `664`. -/
def resNode664 : ℕ := precomputed% 26775 0xb5542ebd4088ee34
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 664)
    (fun v ↦ residualKernel.profStage1 v 664) 664)

/-- At `β = 664π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode664`. -/
theorem resNode664_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 664)
      (fun v ↦ residualKernel.profStage1 v 664) 664 resNode664 = true := by
  decide +kernel

/-- The packed pairings at the node `665`. -/
def resNode665 : ℕ := precomputed% 26775 0xf71882830f45030b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 665)
    (fun v ↦ residualKernel.profStage1 v 665) 665)

/-- At `β = 665π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode665`. -/
theorem resNode665_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 665)
      (fun v ↦ residualKernel.profStage1 v 665) 665 resNode665 = true := by
  decide +kernel

/-- The packed pairings at the node `666`. -/
def resNode666 : ℕ := precomputed% 26775 0xd15976c2a360e89f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 666)
    (fun v ↦ residualKernel.profStage1 v 666) 666)

/-- At `β = 666π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode666`. -/
theorem resNode666_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 666)
      (fun v ↦ residualKernel.profStage1 v 666) 666 resNode666 = true := by
  decide +kernel

/-- The packed pairings at the node `667`. -/
def resNode667 : ℕ := precomputed% 26775 0xd9a86c687f58fe76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 667)
    (fun v ↦ residualKernel.profStage1 v 667) 667)

/-- At `β = 667π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode667`. -/
theorem resNode667_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 667)
      (fun v ↦ residualKernel.profStage1 v 667) 667 resNode667 = true := by
  decide +kernel

/-- The packed pairings at the node `668`. -/
def resNode668 : ℕ := precomputed% 26775 0x32f0289cf2d7a088
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 668)
    (fun v ↦ residualKernel.profStage1 v 668) 668)

/-- At `β = 668π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode668`. -/
theorem resNode668_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 668)
      (fun v ↦ residualKernel.profStage1 v 668) 668 resNode668 = true := by
  decide +kernel

/-- The packed pairings at the node `669`. -/
def resNode669 : ℕ := precomputed% 26775 0x692bd780cfa62dc3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 669)
    (fun v ↦ residualKernel.profStage1 v 669) 669)

/-- At `β = 669π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode669`. -/
theorem resNode669_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 669)
      (fun v ↦ residualKernel.profStage1 v 669) 669 resNode669 = true := by
  decide +kernel

/-- The packed pairings at the node `670`. -/
def resNode670 : ℕ := precomputed% 26775 0x9dc7930134fbe707
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 670)
    (fun v ↦ residualKernel.profStage1 v 670) 670)

/-- At `β = 670π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode670`. -/
theorem resNode670_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 670)
      (fun v ↦ residualKernel.profStage1 v 670) 670 resNode670 = true := by
  decide +kernel

/-- The packed pairings at the node `671`. -/
def resNode671 : ℕ := precomputed% 26775 0xd95de4451e4c0924
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 671)
    (fun v ↦ residualKernel.profStage1 v 671) 671)

/-- At `β = 671π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode671`. -/
theorem resNode671_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 671)
      (fun v ↦ residualKernel.profStage1 v 671) 671 resNode671 = true := by
  decide +kernel

/-- The packed pairings at the node `672`. -/
def resNode672 : ℕ := precomputed% 26775 0x1468ff4b43a421b4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 672)
    (fun v ↦ residualKernel.profStage1 v 672) 672)

/-- At `β = 672π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode672`. -/
theorem resNode672_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 672)
      (fun v ↦ residualKernel.profStage1 v 672) 672 resNode672 = true := by
  decide +kernel

/-- The packed pairings at the node `673`. -/
def resNode673 : ℕ := precomputed% 26775 0x8451df491a78a653
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 673)
    (fun v ↦ residualKernel.profStage1 v 673) 673)

/-- At `β = 673π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode673`. -/
theorem resNode673_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 673)
      (fun v ↦ residualKernel.profStage1 v 673) 673 resNode673 = true := by
  decide +kernel

/-- The packed pairings at the node `674`. -/
def resNode674 : ℕ := precomputed% 26775 0xc28d10ee52e6d123
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 674)
    (fun v ↦ residualKernel.profStage1 v 674) 674)

/-- At `β = 674π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode674`. -/
theorem resNode674_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 674)
      (fun v ↦ residualKernel.profStage1 v 674) 674 resNode674 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
