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
# The residual pairings at the nodes 700 to 724

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `700`. -/
def resNode700 : ℕ := precomputed% 26775 0xe2d3f7f10efc0bde
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 700)
    (fun v ↦ residualKernel.profStage1 v 700) 700)

/-- At `β = 700π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode700`. -/
theorem resNode700_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 700)
      (fun v ↦ residualKernel.profStage1 v 700) 700 resNode700 = true := by
  decide +kernel

/-- The packed pairings at the node `701`. -/
def resNode701 : ℕ := precomputed% 26775 0xb726a82897521aeb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 701)
    (fun v ↦ residualKernel.profStage1 v 701) 701)

/-- At `β = 701π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode701`. -/
theorem resNode701_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 701)
      (fun v ↦ residualKernel.profStage1 v 701) 701 resNode701 = true := by
  decide +kernel

/-- The packed pairings at the node `702`. -/
def resNode702 : ℕ := precomputed% 26775 0x5554aff5bd543b8e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 702)
    (fun v ↦ residualKernel.profStage1 v 702) 702)

/-- At `β = 702π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode702`. -/
theorem resNode702_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 702)
      (fun v ↦ residualKernel.profStage1 v 702) 702 resNode702 = true := by
  decide +kernel

/-- The packed pairings at the node `703`. -/
def resNode703 : ℕ := precomputed% 26775 0x8e2c652a9ad3f782
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 703)
    (fun v ↦ residualKernel.profStage1 v 703) 703)

/-- At `β = 703π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode703`. -/
theorem resNode703_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 703)
      (fun v ↦ residualKernel.profStage1 v 703) 703 resNode703 = true := by
  decide +kernel

/-- The packed pairings at the node `704`. -/
def resNode704 : ℕ := precomputed% 26775 0x100cfe7bca41121c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 704)
    (fun v ↦ residualKernel.profStage1 v 704) 704)

/-- At `β = 704π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode704`. -/
theorem resNode704_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 704)
      (fun v ↦ residualKernel.profStage1 v 704) 704 resNode704 = true := by
  decide +kernel

/-- The packed pairings at the node `705`. -/
def resNode705 : ℕ := precomputed% 26775 0xa2557a043c883b12
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 705)
    (fun v ↦ residualKernel.profStage1 v 705) 705)

/-- At `β = 705π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode705`. -/
theorem resNode705_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 705)
      (fun v ↦ residualKernel.profStage1 v 705) 705 resNode705 = true := by
  decide +kernel

/-- The packed pairings at the node `706`. -/
def resNode706 : ℕ := precomputed% 26775 0xf00c6b50af6df660
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 706)
    (fun v ↦ residualKernel.profStage1 v 706) 706)

/-- At `β = 706π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode706`. -/
theorem resNode706_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 706)
      (fun v ↦ residualKernel.profStage1 v 706) 706 resNode706 = true := by
  decide +kernel

/-- The packed pairings at the node `707`. -/
def resNode707 : ℕ := precomputed% 26775 0x17c500576f6db991
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 707)
    (fun v ↦ residualKernel.profStage1 v 707) 707)

/-- At `β = 707π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode707`. -/
theorem resNode707_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 707)
      (fun v ↦ residualKernel.profStage1 v 707) 707 resNode707 = true := by
  decide +kernel

/-- The packed pairings at the node `708`. -/
def resNode708 : ℕ := precomputed% 26775 0x81e70804af64a3a6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 708)
    (fun v ↦ residualKernel.profStage1 v 708) 708)

/-- At `β = 708π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode708`. -/
theorem resNode708_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 708)
      (fun v ↦ residualKernel.profStage1 v 708) 708 resNode708 = true := by
  decide +kernel

/-- The packed pairings at the node `709`. -/
def resNode709 : ℕ := precomputed% 26775 0xb57a3c9a923a0597
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 709)
    (fun v ↦ residualKernel.profStage1 v 709) 709)

/-- At `β = 709π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode709`. -/
theorem resNode709_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 709)
      (fun v ↦ residualKernel.profStage1 v 709) 709 resNode709 = true := by
  decide +kernel

/-- The packed pairings at the node `710`. -/
def resNode710 : ℕ := precomputed% 26775 0x5b1846fe48655e48
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 710)
    (fun v ↦ residualKernel.profStage1 v 710) 710)

/-- At `β = 710π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode710`. -/
theorem resNode710_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 710)
      (fun v ↦ residualKernel.profStage1 v 710) 710 resNode710 = true := by
  decide +kernel

/-- The packed pairings at the node `711`. -/
def resNode711 : ℕ := precomputed% 26775 0x99315df3cd06004e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 711)
    (fun v ↦ residualKernel.profStage1 v 711) 711)

/-- At `β = 711π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode711`. -/
theorem resNode711_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 711)
      (fun v ↦ residualKernel.profStage1 v 711) 711 resNode711 = true := by
  decide +kernel

/-- The packed pairings at the node `712`. -/
def resNode712 : ℕ := precomputed% 26775 0xe14b5c8f1ed18048
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 712)
    (fun v ↦ residualKernel.profStage1 v 712) 712)

/-- At `β = 712π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode712`. -/
theorem resNode712_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 712)
      (fun v ↦ residualKernel.profStage1 v 712) 712 resNode712 = true := by
  decide +kernel

/-- The packed pairings at the node `713`. -/
def resNode713 : ℕ := precomputed% 26775 0xcede3ae024bdf182
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 713)
    (fun v ↦ residualKernel.profStage1 v 713) 713)

/-- At `β = 713π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode713`. -/
theorem resNode713_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 713)
      (fun v ↦ residualKernel.profStage1 v 713) 713 resNode713 = true := by
  decide +kernel

/-- The packed pairings at the node `714`. -/
def resNode714 : ℕ := precomputed% 26775 0x0dd1f00e4a572ad0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 714)
    (fun v ↦ residualKernel.profStage1 v 714) 714)

/-- At `β = 714π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode714`. -/
theorem resNode714_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 714)
      (fun v ↦ residualKernel.profStage1 v 714) 714 resNode714 = true := by
  decide +kernel

/-- The packed pairings at the node `715`. -/
def resNode715 : ℕ := precomputed% 26775 0x84668972081f79ba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 715)
    (fun v ↦ residualKernel.profStage1 v 715) 715)

/-- At `β = 715π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode715`. -/
theorem resNode715_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 715)
      (fun v ↦ residualKernel.profStage1 v 715) 715 resNode715 = true := by
  decide +kernel

/-- The packed pairings at the node `716`. -/
def resNode716 : ℕ := precomputed% 26775 0x60f4ec220e53f903
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 716)
    (fun v ↦ residualKernel.profStage1 v 716) 716)

/-- At `β = 716π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode716`. -/
theorem resNode716_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 716)
      (fun v ↦ residualKernel.profStage1 v 716) 716 resNode716 = true := by
  decide +kernel

/-- The packed pairings at the node `717`. -/
def resNode717 : ℕ := precomputed% 26775 0x9e28b88029b5ae1b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 717)
    (fun v ↦ residualKernel.profStage1 v 717) 717)

/-- At `β = 717π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode717`. -/
theorem resNode717_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 717)
      (fun v ↦ residualKernel.profStage1 v 717) 717 resNode717 = true := by
  decide +kernel

/-- The packed pairings at the node `718`. -/
def resNode718 : ℕ := precomputed% 26775 0xc15360f08bd302be
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 718)
    (fun v ↦ residualKernel.profStage1 v 718) 718)

/-- At `β = 718π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode718`. -/
theorem resNode718_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 718)
      (fun v ↦ residualKernel.profStage1 v 718) 718 resNode718 = true := by
  decide +kernel

/-- The packed pairings at the node `719`. -/
def resNode719 : ℕ := precomputed% 26775 0xdbc0a18761384803
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 719)
    (fun v ↦ residualKernel.profStage1 v 719) 719)

/-- At `β = 719π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode719`. -/
theorem resNode719_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 719)
      (fun v ↦ residualKernel.profStage1 v 719) 719 resNode719 = true := by
  decide +kernel

/-- The packed pairings at the node `720`. -/
def resNode720 : ℕ := precomputed% 26775 0x9abf42059366da8a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 720)
    (fun v ↦ residualKernel.profStage1 v 720) 720)

/-- At `β = 720π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode720`. -/
theorem resNode720_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 720)
      (fun v ↦ residualKernel.profStage1 v 720) 720 resNode720 = true := by
  decide +kernel

/-- The packed pairings at the node `721`. -/
def resNode721 : ℕ := precomputed% 26775 0xdeec61e27553216b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 721)
    (fun v ↦ residualKernel.profStage1 v 721) 721)

/-- At `β = 721π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode721`. -/
theorem resNode721_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 721)
      (fun v ↦ residualKernel.profStage1 v 721) 721 resNode721 = true := by
  decide +kernel

/-- The packed pairings at the node `722`. -/
def resNode722 : ℕ := precomputed% 26775 0xaf168793e52ef3b7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 722)
    (fun v ↦ residualKernel.profStage1 v 722) 722)

/-- At `β = 722π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode722`. -/
theorem resNode722_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 722)
      (fun v ↦ residualKernel.profStage1 v 722) 722 resNode722 = true := by
  decide +kernel

/-- The packed pairings at the node `723`. -/
def resNode723 : ℕ := precomputed% 26775 0x05552fcae8821f9b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 723)
    (fun v ↦ residualKernel.profStage1 v 723) 723)

/-- At `β = 723π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode723`. -/
theorem resNode723_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 723)
      (fun v ↦ residualKernel.profStage1 v 723) 723 resNode723 = true := by
  decide +kernel

/-- The packed pairings at the node `724`. -/
def resNode724 : ℕ := precomputed% 26775 0xea409506c98161c8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 724)
    (fun v ↦ residualKernel.profStage1 v 724) 724)

/-- At `β = 724π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode724`. -/
theorem resNode724_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 724)
      (fun v ↦ residualKernel.profStage1 v 724) 724 resNode724 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
