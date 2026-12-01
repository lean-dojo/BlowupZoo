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
# The residual pairings at the nodes 75 to 99

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `75`. -/
def resNode75 : ℕ := precomputed% 26775 0xb9241b2726623214
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 75)
    (fun v ↦ residualKernel.profStage1 v 75) 75)

/-- At `β = 75π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode75`. -/
theorem resNode75_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 75)
      (fun v ↦ residualKernel.profStage1 v 75) 75 resNode75 = true := by
  decide +kernel

/-- The packed pairings at the node `76`. -/
def resNode76 : ℕ := precomputed% 26775 0x26e751e5844813cd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 76)
    (fun v ↦ residualKernel.profStage1 v 76) 76)

/-- At `β = 76π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode76`. -/
theorem resNode76_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 76)
      (fun v ↦ residualKernel.profStage1 v 76) 76 resNode76 = true := by
  decide +kernel

/-- The packed pairings at the node `77`. -/
def resNode77 : ℕ := precomputed% 26775 0x5714529864e60edd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 77)
    (fun v ↦ residualKernel.profStage1 v 77) 77)

/-- At `β = 77π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode77`. -/
theorem resNode77_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 77)
      (fun v ↦ residualKernel.profStage1 v 77) 77 resNode77 = true := by
  decide +kernel

/-- The packed pairings at the node `78`. -/
def resNode78 : ℕ := precomputed% 26775 0x215f5ae55da892dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 78)
    (fun v ↦ residualKernel.profStage1 v 78) 78)

/-- At `β = 78π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode78`. -/
theorem resNode78_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 78)
      (fun v ↦ residualKernel.profStage1 v 78) 78 resNode78 = true := by
  decide +kernel

/-- The packed pairings at the node `79`. -/
def resNode79 : ℕ := precomputed% 26775 0xd494b8003be7ffd0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 79)
    (fun v ↦ residualKernel.profStage1 v 79) 79)

/-- At `β = 79π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode79`. -/
theorem resNode79_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 79)
      (fun v ↦ residualKernel.profStage1 v 79) 79 resNode79 = true := by
  decide +kernel

/-- The packed pairings at the node `80`. -/
def resNode80 : ℕ := precomputed% 26775 0xa197c869a9bcd6b3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 80)
    (fun v ↦ residualKernel.profStage1 v 80) 80)

/-- At `β = 80π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode80`. -/
theorem resNode80_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 80)
      (fun v ↦ residualKernel.profStage1 v 80) 80 resNode80 = true := by
  decide +kernel

/-- The packed pairings at the node `81`. -/
def resNode81 : ℕ := precomputed% 26775 0xf787ca55551e9ea0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 81)
    (fun v ↦ residualKernel.profStage1 v 81) 81)

/-- At `β = 81π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode81`. -/
theorem resNode81_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 81)
      (fun v ↦ residualKernel.profStage1 v 81) 81 resNode81 = true := by
  decide +kernel

/-- The packed pairings at the node `82`. -/
def resNode82 : ℕ := precomputed% 26775 0x7bd27cb2b25a67a4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 82)
    (fun v ↦ residualKernel.profStage1 v 82) 82)

/-- At `β = 82π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode82`. -/
theorem resNode82_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 82)
      (fun v ↦ residualKernel.profStage1 v 82) 82 resNode82 = true := by
  decide +kernel

/-- The packed pairings at the node `83`. -/
def resNode83 : ℕ := precomputed% 26775 0x0b76dbaa322cff62
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 83)
    (fun v ↦ residualKernel.profStage1 v 83) 83)

/-- At `β = 83π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode83`. -/
theorem resNode83_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 83)
      (fun v ↦ residualKernel.profStage1 v 83) 83 resNode83 = true := by
  decide +kernel

/-- The packed pairings at the node `84`. -/
def resNode84 : ℕ := precomputed% 26775 0x462b2a24d7e4d893
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 84)
    (fun v ↦ residualKernel.profStage1 v 84) 84)

/-- At `β = 84π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode84`. -/
theorem resNode84_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 84)
      (fun v ↦ residualKernel.profStage1 v 84) 84 resNode84 = true := by
  decide +kernel

/-- The packed pairings at the node `85`. -/
def resNode85 : ℕ := precomputed% 26775 0x48fe8e7c1f0df97d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 85)
    (fun v ↦ residualKernel.profStage1 v 85) 85)

/-- At `β = 85π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode85`. -/
theorem resNode85_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 85)
      (fun v ↦ residualKernel.profStage1 v 85) 85 resNode85 = true := by
  decide +kernel

/-- The packed pairings at the node `86`. -/
def resNode86 : ℕ := precomputed% 26775 0xa877bb3c2eefd555
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 86)
    (fun v ↦ residualKernel.profStage1 v 86) 86)

/-- At `β = 86π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode86`. -/
theorem resNode86_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 86)
      (fun v ↦ residualKernel.profStage1 v 86) 86 resNode86 = true := by
  decide +kernel

/-- The packed pairings at the node `87`. -/
def resNode87 : ℕ := precomputed% 26775 0x6bae3df35ca97822
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 87)
    (fun v ↦ residualKernel.profStage1 v 87) 87)

/-- At `β = 87π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode87`. -/
theorem resNode87_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 87)
      (fun v ↦ residualKernel.profStage1 v 87) 87 resNode87 = true := by
  decide +kernel

/-- The packed pairings at the node `88`. -/
def resNode88 : ℕ := precomputed% 26775 0xe7837819a84b58ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 88)
    (fun v ↦ residualKernel.profStage1 v 88) 88)

/-- At `β = 88π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode88`. -/
theorem resNode88_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 88)
      (fun v ↦ residualKernel.profStage1 v 88) 88 resNode88 = true := by
  decide +kernel

/-- The packed pairings at the node `89`. -/
def resNode89 : ℕ := precomputed% 26775 0x4874395ef5404069
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 89)
    (fun v ↦ residualKernel.profStage1 v 89) 89)

/-- At `β = 89π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode89`. -/
theorem resNode89_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 89)
      (fun v ↦ residualKernel.profStage1 v 89) 89 resNode89 = true := by
  decide +kernel

/-- The packed pairings at the node `90`. -/
def resNode90 : ℕ := precomputed% 26775 0xaa874737b30b9407
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 90)
    (fun v ↦ residualKernel.profStage1 v 90) 90)

/-- At `β = 90π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode90`. -/
theorem resNode90_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 90)
      (fun v ↦ residualKernel.profStage1 v 90) 90 resNode90 = true := by
  decide +kernel

/-- The packed pairings at the node `91`. -/
def resNode91 : ℕ := precomputed% 26775 0x1d0e4940522f8810
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 91)
    (fun v ↦ residualKernel.profStage1 v 91) 91)

/-- At `β = 91π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode91`. -/
theorem resNode91_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 91)
      (fun v ↦ residualKernel.profStage1 v 91) 91 resNode91 = true := by
  decide +kernel

/-- The packed pairings at the node `92`. -/
def resNode92 : ℕ := precomputed% 26775 0xc119803e81f30ade
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 92)
    (fun v ↦ residualKernel.profStage1 v 92) 92)

/-- At `β = 92π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode92`. -/
theorem resNode92_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 92)
      (fun v ↦ residualKernel.profStage1 v 92) 92 resNode92 = true := by
  decide +kernel

/-- The packed pairings at the node `93`. -/
def resNode93 : ℕ := precomputed% 26775 0x10b078217d969a0d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 93)
    (fun v ↦ residualKernel.profStage1 v 93) 93)

/-- At `β = 93π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode93`. -/
theorem resNode93_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 93)
      (fun v ↦ residualKernel.profStage1 v 93) 93 resNode93 = true := by
  decide +kernel

/-- The packed pairings at the node `94`. -/
def resNode94 : ℕ := precomputed% 26775 0x15782f87dd781a48
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 94)
    (fun v ↦ residualKernel.profStage1 v 94) 94)

/-- At `β = 94π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode94`. -/
theorem resNode94_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 94)
      (fun v ↦ residualKernel.profStage1 v 94) 94 resNode94 = true := by
  decide +kernel

/-- The packed pairings at the node `95`. -/
def resNode95 : ℕ := precomputed% 26775 0x8f02000519ca2a61
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 95)
    (fun v ↦ residualKernel.profStage1 v 95) 95)

/-- At `β = 95π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode95`. -/
theorem resNode95_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 95)
      (fun v ↦ residualKernel.profStage1 v 95) 95 resNode95 = true := by
  decide +kernel

/-- The packed pairings at the node `96`. -/
def resNode96 : ℕ := precomputed% 26775 0x9d163237bb4edc90
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 96)
    (fun v ↦ residualKernel.profStage1 v 96) 96)

/-- At `β = 96π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode96`. -/
theorem resNode96_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 96)
      (fun v ↦ residualKernel.profStage1 v 96) 96 resNode96 = true := by
  decide +kernel

/-- The packed pairings at the node `97`. -/
def resNode97 : ℕ := precomputed% 26775 0x3c60c360f8efeced
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 97)
    (fun v ↦ residualKernel.profStage1 v 97) 97)

/-- At `β = 97π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode97`. -/
theorem resNode97_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 97)
      (fun v ↦ residualKernel.profStage1 v 97) 97 resNode97 = true := by
  decide +kernel

/-- The packed pairings at the node `98`. -/
def resNode98 : ℕ := precomputed% 26775 0xd33df77d7ac43d52
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 98)
    (fun v ↦ residualKernel.profStage1 v 98) 98)

/-- At `β = 98π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode98`. -/
theorem resNode98_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 98)
      (fun v ↦ residualKernel.profStage1 v 98) 98 resNode98 = true := by
  decide +kernel

/-- The packed pairings at the node `99`. -/
def resNode99 : ℕ := precomputed% 26775 0x18b0d7c7d779a415
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 99)
    (fun v ↦ residualKernel.profStage1 v 99) 99)

/-- At `β = 99π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode99`. -/
theorem resNode99_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 99)
      (fun v ↦ residualKernel.profStage1 v 99) 99 resNode99 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
