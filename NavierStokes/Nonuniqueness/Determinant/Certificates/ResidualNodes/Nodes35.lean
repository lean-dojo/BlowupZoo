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
# The residual pairings at the nodes 875 to 899

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `875`. -/
def resNode875 : ℕ := precomputed% 26775 0xb6d6492d3210f3bd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 875)
    (fun v ↦ residualKernel.profStage1 v 875) 875)

/-- At `β = 875π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode875`. -/
theorem resNode875_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 875)
      (fun v ↦ residualKernel.profStage1 v 875) 875 resNode875 = true := by
  decide +kernel

/-- The packed pairings at the node `876`. -/
def resNode876 : ℕ := precomputed% 26775 0xc5c0779563a8fa73
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 876)
    (fun v ↦ residualKernel.profStage1 v 876) 876)

/-- At `β = 876π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode876`. -/
theorem resNode876_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 876)
      (fun v ↦ residualKernel.profStage1 v 876) 876 resNode876 = true := by
  decide +kernel

/-- The packed pairings at the node `877`. -/
def resNode877 : ℕ := precomputed% 26775 0xd166cfa9d90e42e0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 877)
    (fun v ↦ residualKernel.profStage1 v 877) 877)

/-- At `β = 877π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode877`. -/
theorem resNode877_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 877)
      (fun v ↦ residualKernel.profStage1 v 877) 877 resNode877 = true := by
  decide +kernel

/-- The packed pairings at the node `878`. -/
def resNode878 : ℕ := precomputed% 26775 0x24ef7d30cc303a5d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 878)
    (fun v ↦ residualKernel.profStage1 v 878) 878)

/-- At `β = 878π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode878`. -/
theorem resNode878_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 878)
      (fun v ↦ residualKernel.profStage1 v 878) 878 resNode878 = true := by
  decide +kernel

/-- The packed pairings at the node `879`. -/
def resNode879 : ℕ := precomputed% 26775 0xb13ded4902173fc2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 879)
    (fun v ↦ residualKernel.profStage1 v 879) 879)

/-- At `β = 879π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode879`. -/
theorem resNode879_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 879)
      (fun v ↦ residualKernel.profStage1 v 879) 879 resNode879 = true := by
  decide +kernel

/-- The packed pairings at the node `880`. -/
def resNode880 : ℕ := precomputed% 26775 0xbc7267b6e302197a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 880)
    (fun v ↦ residualKernel.profStage1 v 880) 880)

/-- At `β = 880π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode880`. -/
theorem resNode880_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 880)
      (fun v ↦ residualKernel.profStage1 v 880) 880 resNode880 = true := by
  decide +kernel

/-- The packed pairings at the node `881`. -/
def resNode881 : ℕ := precomputed% 26775 0x1bf4c97c9f020e15
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 881)
    (fun v ↦ residualKernel.profStage1 v 881) 881)

/-- At `β = 881π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode881`. -/
theorem resNode881_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 881)
      (fun v ↦ residualKernel.profStage1 v 881) 881 resNode881 = true := by
  decide +kernel

/-- The packed pairings at the node `882`. -/
def resNode882 : ℕ := precomputed% 26775 0xdbb804bf363d8a94
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 882)
    (fun v ↦ residualKernel.profStage1 v 882) 882)

/-- At `β = 882π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode882`. -/
theorem resNode882_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 882)
      (fun v ↦ residualKernel.profStage1 v 882) 882 resNode882 = true := by
  decide +kernel

/-- The packed pairings at the node `883`. -/
def resNode883 : ℕ := precomputed% 26775 0xfb7558f3256a08ec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 883)
    (fun v ↦ residualKernel.profStage1 v 883) 883)

/-- At `β = 883π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode883`. -/
theorem resNode883_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 883)
      (fun v ↦ residualKernel.profStage1 v 883) 883 resNode883 = true := by
  decide +kernel

/-- The packed pairings at the node `884`. -/
def resNode884 : ℕ := precomputed% 26775 0x34ff11f7d14aedbc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 884)
    (fun v ↦ residualKernel.profStage1 v 884) 884)

/-- At `β = 884π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode884`. -/
theorem resNode884_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 884)
      (fun v ↦ residualKernel.profStage1 v 884) 884 resNode884 = true := by
  decide +kernel

/-- The packed pairings at the node `885`. -/
def resNode885 : ℕ := precomputed% 26775 0xd91712bba7ff3504
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 885)
    (fun v ↦ residualKernel.profStage1 v 885) 885)

/-- At `β = 885π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode885`. -/
theorem resNode885_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 885)
      (fun v ↦ residualKernel.profStage1 v 885) 885 resNode885 = true := by
  decide +kernel

/-- The packed pairings at the node `886`. -/
def resNode886 : ℕ := precomputed% 26775 0xc1893f20b22e7df4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 886)
    (fun v ↦ residualKernel.profStage1 v 886) 886)

/-- At `β = 886π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode886`. -/
theorem resNode886_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 886)
      (fun v ↦ residualKernel.profStage1 v 886) 886 resNode886 = true := by
  decide +kernel

/-- The packed pairings at the node `887`. -/
def resNode887 : ℕ := precomputed% 26775 0x0343ef92a28a5c1c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 887)
    (fun v ↦ residualKernel.profStage1 v 887) 887)

/-- At `β = 887π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode887`. -/
theorem resNode887_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 887)
      (fun v ↦ residualKernel.profStage1 v 887) 887 resNode887 = true := by
  decide +kernel

/-- The packed pairings at the node `888`. -/
def resNode888 : ℕ := precomputed% 26775 0x2fc8e4770f7ec622
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 888)
    (fun v ↦ residualKernel.profStage1 v 888) 888)

/-- At `β = 888π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode888`. -/
theorem resNode888_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 888)
      (fun v ↦ residualKernel.profStage1 v 888) 888 resNode888 = true := by
  decide +kernel

/-- The packed pairings at the node `889`. -/
def resNode889 : ℕ := precomputed% 26775 0x0146a6f2b3d22195
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 889)
    (fun v ↦ residualKernel.profStage1 v 889) 889)

/-- At `β = 889π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode889`. -/
theorem resNode889_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 889)
      (fun v ↦ residualKernel.profStage1 v 889) 889 resNode889 = true := by
  decide +kernel

/-- The packed pairings at the node `890`. -/
def resNode890 : ℕ := precomputed% 26775 0x529b2e5958e844ff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 890)
    (fun v ↦ residualKernel.profStage1 v 890) 890)

/-- At `β = 890π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode890`. -/
theorem resNode890_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 890)
      (fun v ↦ residualKernel.profStage1 v 890) 890 resNode890 = true := by
  decide +kernel

/-- The packed pairings at the node `891`. -/
def resNode891 : ℕ := precomputed% 26775 0xf8c04f8416d63a2f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 891)
    (fun v ↦ residualKernel.profStage1 v 891) 891)

/-- At `β = 891π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode891`. -/
theorem resNode891_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 891)
      (fun v ↦ residualKernel.profStage1 v 891) 891 resNode891 = true := by
  decide +kernel

/-- The packed pairings at the node `892`. -/
def resNode892 : ℕ := precomputed% 26775 0x83528c84e086ad09
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 892)
    (fun v ↦ residualKernel.profStage1 v 892) 892)

/-- At `β = 892π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode892`. -/
theorem resNode892_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 892)
      (fun v ↦ residualKernel.profStage1 v 892) 892 resNode892 = true := by
  decide +kernel

/-- The packed pairings at the node `893`. -/
def resNode893 : ℕ := precomputed% 26775 0xa31c729de54a61a8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 893)
    (fun v ↦ residualKernel.profStage1 v 893) 893)

/-- At `β = 893π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode893`. -/
theorem resNode893_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 893)
      (fun v ↦ residualKernel.profStage1 v 893) 893 resNode893 = true := by
  decide +kernel

/-- The packed pairings at the node `894`. -/
def resNode894 : ℕ := precomputed% 26775 0xbe9e5d87947bde56
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 894)
    (fun v ↦ residualKernel.profStage1 v 894) 894)

/-- At `β = 894π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode894`. -/
theorem resNode894_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 894)
      (fun v ↦ residualKernel.profStage1 v 894) 894 resNode894 = true := by
  decide +kernel

/-- The packed pairings at the node `895`. -/
def resNode895 : ℕ := precomputed% 26775 0xd6dc3e93ab2afda9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 895)
    (fun v ↦ residualKernel.profStage1 v 895) 895)

/-- At `β = 895π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode895`. -/
theorem resNode895_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 895)
      (fun v ↦ residualKernel.profStage1 v 895) 895 resNode895 = true := by
  decide +kernel

/-- The packed pairings at the node `896`. -/
def resNode896 : ℕ := precomputed% 26775 0x1418ddfa67a0d9f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 896)
    (fun v ↦ residualKernel.profStage1 v 896) 896)

/-- At `β = 896π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode896`. -/
theorem resNode896_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 896)
      (fun v ↦ residualKernel.profStage1 v 896) 896 resNode896 = true := by
  decide +kernel

/-- The packed pairings at the node `897`. -/
def resNode897 : ℕ := precomputed% 26775 0x315e1dd8b4aa62b9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 897)
    (fun v ↦ residualKernel.profStage1 v 897) 897)

/-- At `β = 897π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode897`. -/
theorem resNode897_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 897)
      (fun v ↦ residualKernel.profStage1 v 897) 897 resNode897 = true := by
  decide +kernel

/-- The packed pairings at the node `898`. -/
def resNode898 : ℕ := precomputed% 26775 0x10097a793c571fa2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 898)
    (fun v ↦ residualKernel.profStage1 v 898) 898)

/-- At `β = 898π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode898`. -/
theorem resNode898_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 898)
      (fun v ↦ residualKernel.profStage1 v 898) 898 resNode898 = true := by
  decide +kernel

/-- The packed pairings at the node `899`. -/
def resNode899 : ℕ := precomputed% 26775 0xd69eca4671de56f0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 899)
    (fun v ↦ residualKernel.profStage1 v 899) 899)

/-- At `β = 899π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode899`. -/
theorem resNode899_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 899)
      (fun v ↦ residualKernel.profStage1 v 899) 899 resNode899 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
