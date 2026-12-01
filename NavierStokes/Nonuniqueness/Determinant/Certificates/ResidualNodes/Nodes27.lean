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
# The residual pairings at the nodes 675 to 699

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `675`. -/
def resNode675 : ℕ := precomputed% 26775 0x70d90caf5fb9b9e3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 675)
    (fun v ↦ residualKernel.profStage1 v 675) 675)

/-- At `β = 675π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode675`. -/
theorem resNode675_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 675)
      (fun v ↦ residualKernel.profStage1 v 675) 675 resNode675 = true := by
  decide +kernel

/-- The packed pairings at the node `676`. -/
def resNode676 : ℕ := precomputed% 26775 0xe9a2edcdadce85dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 676)
    (fun v ↦ residualKernel.profStage1 v 676) 676)

/-- At `β = 676π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode676`. -/
theorem resNode676_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 676)
      (fun v ↦ residualKernel.profStage1 v 676) 676 resNode676 = true := by
  decide +kernel

/-- The packed pairings at the node `677`. -/
def resNode677 : ℕ := precomputed% 26775 0x62287a7927d102ee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 677)
    (fun v ↦ residualKernel.profStage1 v 677) 677)

/-- At `β = 677π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode677`. -/
theorem resNode677_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 677)
      (fun v ↦ residualKernel.profStage1 v 677) 677 resNode677 = true := by
  decide +kernel

/-- The packed pairings at the node `678`. -/
def resNode678 : ℕ := precomputed% 26775 0x67617b44cd24d70f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 678)
    (fun v ↦ residualKernel.profStage1 v 678) 678)

/-- At `β = 678π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode678`. -/
theorem resNode678_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 678)
      (fun v ↦ residualKernel.profStage1 v 678) 678 resNode678 = true := by
  decide +kernel

/-- The packed pairings at the node `679`. -/
def resNode679 : ℕ := precomputed% 26775 0x0a80e54ba42b0bf4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 679)
    (fun v ↦ residualKernel.profStage1 v 679) 679)

/-- At `β = 679π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode679`. -/
theorem resNode679_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 679)
      (fun v ↦ residualKernel.profStage1 v 679) 679 resNode679 = true := by
  decide +kernel

/-- The packed pairings at the node `680`. -/
def resNode680 : ℕ := precomputed% 26775 0x7092ba971eea3e1e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 680)
    (fun v ↦ residualKernel.profStage1 v 680) 680)

/-- At `β = 680π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode680`. -/
theorem resNode680_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 680)
      (fun v ↦ residualKernel.profStage1 v 680) 680 resNode680 = true := by
  decide +kernel

/-- The packed pairings at the node `681`. -/
def resNode681 : ℕ := precomputed% 26775 0x5069340094d10e9a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 681)
    (fun v ↦ residualKernel.profStage1 v 681) 681)

/-- At `β = 681π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode681`. -/
theorem resNode681_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 681)
      (fun v ↦ residualKernel.profStage1 v 681) 681 resNode681 = true := by
  decide +kernel

/-- The packed pairings at the node `682`. -/
def resNode682 : ℕ := precomputed% 26775 0x320150350dba8e1b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 682)
    (fun v ↦ residualKernel.profStage1 v 682) 682)

/-- At `β = 682π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode682`. -/
theorem resNode682_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 682)
      (fun v ↦ residualKernel.profStage1 v 682) 682 resNode682 = true := by
  decide +kernel

/-- The packed pairings at the node `683`. -/
def resNode683 : ℕ := precomputed% 26775 0x3a7e2d49b28df352
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 683)
    (fun v ↦ residualKernel.profStage1 v 683) 683)

/-- At `β = 683π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode683`. -/
theorem resNode683_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 683)
      (fun v ↦ residualKernel.profStage1 v 683) 683 resNode683 = true := by
  decide +kernel

/-- The packed pairings at the node `684`. -/
def resNode684 : ℕ := precomputed% 26775 0x59b6344d34106e26
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 684)
    (fun v ↦ residualKernel.profStage1 v 684) 684)

/-- At `β = 684π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode684`. -/
theorem resNode684_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 684)
      (fun v ↦ residualKernel.profStage1 v 684) 684 resNode684 = true := by
  decide +kernel

/-- The packed pairings at the node `685`. -/
def resNode685 : ℕ := precomputed% 26775 0xc340330796ecba20
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 685)
    (fun v ↦ residualKernel.profStage1 v 685) 685)

/-- At `β = 685π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode685`. -/
theorem resNode685_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 685)
      (fun v ↦ residualKernel.profStage1 v 685) 685 resNode685 = true := by
  decide +kernel

/-- The packed pairings at the node `686`. -/
def resNode686 : ℕ := precomputed% 26775 0xfa9637879685ac5c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 686)
    (fun v ↦ residualKernel.profStage1 v 686) 686)

/-- At `β = 686π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode686`. -/
theorem resNode686_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 686)
      (fun v ↦ residualKernel.profStage1 v 686) 686 resNode686 = true := by
  decide +kernel

/-- The packed pairings at the node `687`. -/
def resNode687 : ℕ := precomputed% 26775 0x7f68df3d2b98fc1c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 687)
    (fun v ↦ residualKernel.profStage1 v 687) 687)

/-- At `β = 687π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode687`. -/
theorem resNode687_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 687)
      (fun v ↦ residualKernel.profStage1 v 687) 687 resNode687 = true := by
  decide +kernel

/-- The packed pairings at the node `688`. -/
def resNode688 : ℕ := precomputed% 26775 0xd461b855768ee43b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 688)
    (fun v ↦ residualKernel.profStage1 v 688) 688)

/-- At `β = 688π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode688`. -/
theorem resNode688_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 688)
      (fun v ↦ residualKernel.profStage1 v 688) 688 resNode688 = true := by
  decide +kernel

/-- The packed pairings at the node `689`. -/
def resNode689 : ℕ := precomputed% 26775 0x2bece0c8c0da8a8f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 689)
    (fun v ↦ residualKernel.profStage1 v 689) 689)

/-- At `β = 689π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode689`. -/
theorem resNode689_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 689)
      (fun v ↦ residualKernel.profStage1 v 689) 689 resNode689 = true := by
  decide +kernel

/-- The packed pairings at the node `690`. -/
def resNode690 : ℕ := precomputed% 26775 0x0fd83972fb188638
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 690)
    (fun v ↦ residualKernel.profStage1 v 690) 690)

/-- At `β = 690π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode690`. -/
theorem resNode690_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 690)
      (fun v ↦ residualKernel.profStage1 v 690) 690 resNode690 = true := by
  decide +kernel

/-- The packed pairings at the node `691`. -/
def resNode691 : ℕ := precomputed% 26775 0x0e9dd7ffafc72ab2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 691)
    (fun v ↦ residualKernel.profStage1 v 691) 691)

/-- At `β = 691π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode691`. -/
theorem resNode691_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 691)
      (fun v ↦ residualKernel.profStage1 v 691) 691 resNode691 = true := by
  decide +kernel

/-- The packed pairings at the node `692`. -/
def resNode692 : ℕ := precomputed% 26775 0xfa2259192b3587c3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 692)
    (fun v ↦ residualKernel.profStage1 v 692) 692)

/-- At `β = 692π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode692`. -/
theorem resNode692_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 692)
      (fun v ↦ residualKernel.profStage1 v 692) 692 resNode692 = true := by
  decide +kernel

/-- The packed pairings at the node `693`. -/
def resNode693 : ℕ := precomputed% 26775 0xc50a48d4bfd30cce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 693)
    (fun v ↦ residualKernel.profStage1 v 693) 693)

/-- At `β = 693π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode693`. -/
theorem resNode693_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 693)
      (fun v ↦ residualKernel.profStage1 v 693) 693 resNode693 = true := by
  decide +kernel

/-- The packed pairings at the node `694`. -/
def resNode694 : ℕ := precomputed% 26775 0x9ec977cc39328859
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 694)
    (fun v ↦ residualKernel.profStage1 v 694) 694)

/-- At `β = 694π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode694`. -/
theorem resNode694_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 694)
      (fun v ↦ residualKernel.profStage1 v 694) 694 resNode694 = true := by
  decide +kernel

/-- The packed pairings at the node `695`. -/
def resNode695 : ℕ := precomputed% 26775 0x7923410ba8f2d2d6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 695)
    (fun v ↦ residualKernel.profStage1 v 695) 695)

/-- At `β = 695π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode695`. -/
theorem resNode695_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 695)
      (fun v ↦ residualKernel.profStage1 v 695) 695 resNode695 = true := by
  decide +kernel

/-- The packed pairings at the node `696`. -/
def resNode696 : ℕ := precomputed% 26775 0x9db2066351ec654e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 696)
    (fun v ↦ residualKernel.profStage1 v 696) 696)

/-- At `β = 696π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode696`. -/
theorem resNode696_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 696)
      (fun v ↦ residualKernel.profStage1 v 696) 696 resNode696 = true := by
  decide +kernel

/-- The packed pairings at the node `697`. -/
def resNode697 : ℕ := precomputed% 26775 0x8feceae952e13b3a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 697)
    (fun v ↦ residualKernel.profStage1 v 697) 697)

/-- At `β = 697π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode697`. -/
theorem resNode697_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 697)
      (fun v ↦ residualKernel.profStage1 v 697) 697 resNode697 = true := by
  decide +kernel

/-- The packed pairings at the node `698`. -/
def resNode698 : ℕ := precomputed% 26775 0xc826442334c931d3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 698)
    (fun v ↦ residualKernel.profStage1 v 698) 698)

/-- At `β = 698π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode698`. -/
theorem resNode698_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 698)
      (fun v ↦ residualKernel.profStage1 v 698) 698 resNode698 = true := by
  decide +kernel

/-- The packed pairings at the node `699`. -/
def resNode699 : ℕ := precomputed% 26775 0x8b1857d511d8c77c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 699)
    (fun v ↦ residualKernel.profStage1 v 699) 699)

/-- At `β = 699π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode699`. -/
theorem resNode699_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 699)
      (fun v ↦ residualKernel.profStage1 v 699) 699 resNode699 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
