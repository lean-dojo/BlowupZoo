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
# The residual pairings at the nodes 900 to 924

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `900`. -/
def resNode900 : ℕ := precomputed% 26775 0x36c73da99ba0f30d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 900)
    (fun v ↦ residualKernel.profStage1 v 900) 900)

/-- At `β = 900π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode900`. -/
theorem resNode900_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 900)
      (fun v ↦ residualKernel.profStage1 v 900) 900 resNode900 = true := by
  decide +kernel

/-- The packed pairings at the node `901`. -/
def resNode901 : ℕ := precomputed% 26775 0x114982d35f6b2fe2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 901)
    (fun v ↦ residualKernel.profStage1 v 901) 901)

/-- At `β = 901π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode901`. -/
theorem resNode901_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 901)
      (fun v ↦ residualKernel.profStage1 v 901) 901 resNode901 = true := by
  decide +kernel

/-- The packed pairings at the node `902`. -/
def resNode902 : ℕ := precomputed% 26775 0x73be461633a5a11a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 902)
    (fun v ↦ residualKernel.profStage1 v 902) 902)

/-- At `β = 902π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode902`. -/
theorem resNode902_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 902)
      (fun v ↦ residualKernel.profStage1 v 902) 902 resNode902 = true := by
  decide +kernel

/-- The packed pairings at the node `903`. -/
def resNode903 : ℕ := precomputed% 26775 0xe24d7b741183d22b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 903)
    (fun v ↦ residualKernel.profStage1 v 903) 903)

/-- At `β = 903π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode903`. -/
theorem resNode903_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 903)
      (fun v ↦ residualKernel.profStage1 v 903) 903 resNode903 = true := by
  decide +kernel

/-- The packed pairings at the node `904`. -/
def resNode904 : ℕ := precomputed% 26775 0xfd0b34540586b82c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 904)
    (fun v ↦ residualKernel.profStage1 v 904) 904)

/-- At `β = 904π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode904`. -/
theorem resNode904_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 904)
      (fun v ↦ residualKernel.profStage1 v 904) 904 resNode904 = true := by
  decide +kernel

/-- The packed pairings at the node `905`. -/
def resNode905 : ℕ := precomputed% 26775 0x337e5e7590c61418
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 905)
    (fun v ↦ residualKernel.profStage1 v 905) 905)

/-- At `β = 905π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode905`. -/
theorem resNode905_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 905)
      (fun v ↦ residualKernel.profStage1 v 905) 905 resNode905 = true := by
  decide +kernel

/-- The packed pairings at the node `906`. -/
def resNode906 : ℕ := precomputed% 26775 0x39b15423c0ec7464
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 906)
    (fun v ↦ residualKernel.profStage1 v 906) 906)

/-- At `β = 906π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode906`. -/
theorem resNode906_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 906)
      (fun v ↦ residualKernel.profStage1 v 906) 906 resNode906 = true := by
  decide +kernel

/-- The packed pairings at the node `907`. -/
def resNode907 : ℕ := precomputed% 26775 0x383da3b30dbd8ca1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 907)
    (fun v ↦ residualKernel.profStage1 v 907) 907)

/-- At `β = 907π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode907`. -/
theorem resNode907_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 907)
      (fun v ↦ residualKernel.profStage1 v 907) 907 resNode907 = true := by
  decide +kernel

/-- The packed pairings at the node `908`. -/
def resNode908 : ℕ := precomputed% 26775 0xaf2c7101b19a7720
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 908)
    (fun v ↦ residualKernel.profStage1 v 908) 908)

/-- At `β = 908π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode908`. -/
theorem resNode908_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 908)
      (fun v ↦ residualKernel.profStage1 v 908) 908 resNode908 = true := by
  decide +kernel

/-- The packed pairings at the node `909`. -/
def resNode909 : ℕ := precomputed% 26775 0x3a22ec739258ce9b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 909)
    (fun v ↦ residualKernel.profStage1 v 909) 909)

/-- At `β = 909π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode909`. -/
theorem resNode909_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 909)
      (fun v ↦ residualKernel.profStage1 v 909) 909 resNode909 = true := by
  decide +kernel

/-- The packed pairings at the node `910`. -/
def resNode910 : ℕ := precomputed% 26775 0xae86e957d19ff296
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 910)
    (fun v ↦ residualKernel.profStage1 v 910) 910)

/-- At `β = 910π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode910`. -/
theorem resNode910_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 910)
      (fun v ↦ residualKernel.profStage1 v 910) 910 resNode910 = true := by
  decide +kernel

/-- The packed pairings at the node `911`. -/
def resNode911 : ℕ := precomputed% 26775 0x9ebbc6d7013b0c76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 911)
    (fun v ↦ residualKernel.profStage1 v 911) 911)

/-- At `β = 911π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode911`. -/
theorem resNode911_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 911)
      (fun v ↦ residualKernel.profStage1 v 911) 911 resNode911 = true := by
  decide +kernel

/-- The packed pairings at the node `912`. -/
def resNode912 : ℕ := precomputed% 26775 0xde488a0400c03087
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 912)
    (fun v ↦ residualKernel.profStage1 v 912) 912)

/-- At `β = 912π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode912`. -/
theorem resNode912_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 912)
      (fun v ↦ residualKernel.profStage1 v 912) 912 resNode912 = true := by
  decide +kernel

/-- The packed pairings at the node `913`. -/
def resNode913 : ℕ := precomputed% 26775 0x212eb6426990bbad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 913)
    (fun v ↦ residualKernel.profStage1 v 913) 913)

/-- At `β = 913π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode913`. -/
theorem resNode913_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 913)
      (fun v ↦ residualKernel.profStage1 v 913) 913 resNode913 = true := by
  decide +kernel

/-- The packed pairings at the node `914`. -/
def resNode914 : ℕ := precomputed% 26775 0x36baef140eaaf034
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 914)
    (fun v ↦ residualKernel.profStage1 v 914) 914)

/-- At `β = 914π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode914`. -/
theorem resNode914_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 914)
      (fun v ↦ residualKernel.profStage1 v 914) 914 resNode914 = true := by
  decide +kernel

/-- The packed pairings at the node `915`. -/
def resNode915 : ℕ := precomputed% 26775 0xd302858d00557600
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 915)
    (fun v ↦ residualKernel.profStage1 v 915) 915)

/-- At `β = 915π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode915`. -/
theorem resNode915_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 915)
      (fun v ↦ residualKernel.profStage1 v 915) 915 resNode915 = true := by
  decide +kernel

/-- The packed pairings at the node `916`. -/
def resNode916 : ℕ := precomputed% 26775 0x4ff69ba6f32ab768
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 916)
    (fun v ↦ residualKernel.profStage1 v 916) 916)

/-- At `β = 916π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode916`. -/
theorem resNode916_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 916)
      (fun v ↦ residualKernel.profStage1 v 916) 916 resNode916 = true := by
  decide +kernel

/-- The packed pairings at the node `917`. -/
def resNode917 : ℕ := precomputed% 26775 0x6286cc123c28d59b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 917)
    (fun v ↦ residualKernel.profStage1 v 917) 917)

/-- At `β = 917π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode917`. -/
theorem resNode917_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 917)
      (fun v ↦ residualKernel.profStage1 v 917) 917 resNode917 = true := by
  decide +kernel

/-- The packed pairings at the node `918`. -/
def resNode918 : ℕ := precomputed% 26775 0x423d6b759b4a094a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 918)
    (fun v ↦ residualKernel.profStage1 v 918) 918)

/-- At `β = 918π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode918`. -/
theorem resNode918_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 918)
      (fun v ↦ residualKernel.profStage1 v 918) 918 resNode918 = true := by
  decide +kernel

/-- The packed pairings at the node `919`. -/
def resNode919 : ℕ := precomputed% 26775 0x949f47cc74cf8306
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 919)
    (fun v ↦ residualKernel.profStage1 v 919) 919)

/-- At `β = 919π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode919`. -/
theorem resNode919_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 919)
      (fun v ↦ residualKernel.profStage1 v 919) 919 resNode919 = true := by
  decide +kernel

/-- The packed pairings at the node `920`. -/
def resNode920 : ℕ := precomputed% 26775 0xf304930972e7fe9f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 920)
    (fun v ↦ residualKernel.profStage1 v 920) 920)

/-- At `β = 920π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode920`. -/
theorem resNode920_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 920)
      (fun v ↦ residualKernel.profStage1 v 920) 920 resNode920 = true := by
  decide +kernel

/-- The packed pairings at the node `921`. -/
def resNode921 : ℕ := precomputed% 26775 0x270e118251583c80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 921)
    (fun v ↦ residualKernel.profStage1 v 921) 921)

/-- At `β = 921π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode921`. -/
theorem resNode921_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 921)
      (fun v ↦ residualKernel.profStage1 v 921) 921 resNode921 = true := by
  decide +kernel

/-- The packed pairings at the node `922`. -/
def resNode922 : ℕ := precomputed% 26775 0x860d0310a5621805
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 922)
    (fun v ↦ residualKernel.profStage1 v 922) 922)

/-- At `β = 922π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode922`. -/
theorem resNode922_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 922)
      (fun v ↦ residualKernel.profStage1 v 922) 922 resNode922 = true := by
  decide +kernel

/-- The packed pairings at the node `923`. -/
def resNode923 : ℕ := precomputed% 26775 0x04b320fe86edc914
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 923)
    (fun v ↦ residualKernel.profStage1 v 923) 923)

/-- At `β = 923π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode923`. -/
theorem resNode923_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 923)
      (fun v ↦ residualKernel.profStage1 v 923) 923 resNode923 = true := by
  decide +kernel

/-- The packed pairings at the node `924`. -/
def resNode924 : ℕ := precomputed% 26775 0x479a0c0013d09aee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 924)
    (fun v ↦ residualKernel.profStage1 v 924) 924)

/-- At `β = 924π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode924`. -/
theorem resNode924_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 924)
      (fun v ↦ residualKernel.profStage1 v 924) 924 resNode924 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
