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
# The residual pairings at the nodes 25 to 49

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `25`. -/
def resNode25 : ℕ := precomputed% 26775 0xc57cf3281d4198b9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 25)
    (fun v ↦ residualKernel.profStage1 v 25) 25)

/-- At `β = 25π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode25`. -/
theorem resNode25_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 25)
      (fun v ↦ residualKernel.profStage1 v 25) 25 resNode25 = true := by
  decide +kernel

/-- The packed pairings at the node `26`. -/
def resNode26 : ℕ := precomputed% 26775 0x93e373dccc6b93ae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 26)
    (fun v ↦ residualKernel.profStage1 v 26) 26)

/-- At `β = 26π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode26`. -/
theorem resNode26_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 26)
      (fun v ↦ residualKernel.profStage1 v 26) 26 resNode26 = true := by
  decide +kernel

/-- The packed pairings at the node `27`. -/
def resNode27 : ℕ := precomputed% 26775 0x38543e719f9c741a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 27)
    (fun v ↦ residualKernel.profStage1 v 27) 27)

/-- At `β = 27π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode27`. -/
theorem resNode27_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 27)
      (fun v ↦ residualKernel.profStage1 v 27) 27 resNode27 = true := by
  decide +kernel

/-- The packed pairings at the node `28`. -/
def resNode28 : ℕ := precomputed% 26775 0x49271eb2bf63f783
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 28)
    (fun v ↦ residualKernel.profStage1 v 28) 28)

/-- At `β = 28π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode28`. -/
theorem resNode28_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 28)
      (fun v ↦ residualKernel.profStage1 v 28) 28 resNode28 = true := by
  decide +kernel

/-- The packed pairings at the node `29`. -/
def resNode29 : ℕ := precomputed% 26775 0x33d9c75256a29758
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 29)
    (fun v ↦ residualKernel.profStage1 v 29) 29)

/-- At `β = 29π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode29`. -/
theorem resNode29_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 29)
      (fun v ↦ residualKernel.profStage1 v 29) 29 resNode29 = true := by
  decide +kernel

/-- The packed pairings at the node `30`. -/
def resNode30 : ℕ := precomputed% 26775 0x4c2ad466f44ef937
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 30)
    (fun v ↦ residualKernel.profStage1 v 30) 30)

/-- At `β = 30π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode30`. -/
theorem resNode30_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 30)
      (fun v ↦ residualKernel.profStage1 v 30) 30 resNode30 = true := by
  decide +kernel

/-- The packed pairings at the node `31`. -/
def resNode31 : ℕ := precomputed% 26775 0x8926c9d7075f24a6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 31)
    (fun v ↦ residualKernel.profStage1 v 31) 31)

/-- At `β = 31π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode31`. -/
theorem resNode31_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 31)
      (fun v ↦ residualKernel.profStage1 v 31) 31 resNode31 = true := by
  decide +kernel

/-- The packed pairings at the node `32`. -/
def resNode32 : ℕ := precomputed% 26775 0x8854bcc58d10dac8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 32)
    (fun v ↦ residualKernel.profStage1 v 32) 32)

/-- At `β = 32π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode32`. -/
theorem resNode32_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 32)
      (fun v ↦ residualKernel.profStage1 v 32) 32 resNode32 = true := by
  decide +kernel

/-- The packed pairings at the node `33`. -/
def resNode33 : ℕ := precomputed% 26775 0x94c473e06f5d8dec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 33)
    (fun v ↦ residualKernel.profStage1 v 33) 33)

/-- At `β = 33π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode33`. -/
theorem resNode33_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 33)
      (fun v ↦ residualKernel.profStage1 v 33) 33 resNode33 = true := by
  decide +kernel

/-- The packed pairings at the node `34`. -/
def resNode34 : ℕ := precomputed% 26775 0xfc45f435a3cf33ed
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 34)
    (fun v ↦ residualKernel.profStage1 v 34) 34)

/-- At `β = 34π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode34`. -/
theorem resNode34_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 34)
      (fun v ↦ residualKernel.profStage1 v 34) 34 resNode34 = true := by
  decide +kernel

/-- The packed pairings at the node `35`. -/
def resNode35 : ℕ := precomputed% 26775 0x7484b34cd5afaabd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 35)
    (fun v ↦ residualKernel.profStage1 v 35) 35)

/-- At `β = 35π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode35`. -/
theorem resNode35_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 35)
      (fun v ↦ residualKernel.profStage1 v 35) 35 resNode35 = true := by
  decide +kernel

/-- The packed pairings at the node `36`. -/
def resNode36 : ℕ := precomputed% 26775 0xccf0016bb8e1899d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 36)
    (fun v ↦ residualKernel.profStage1 v 36) 36)

/-- At `β = 36π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode36`. -/
theorem resNode36_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 36)
      (fun v ↦ residualKernel.profStage1 v 36) 36 resNode36 = true := by
  decide +kernel

/-- The packed pairings at the node `37`. -/
def resNode37 : ℕ := precomputed% 26775 0xf638c5083d28f93b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 37)
    (fun v ↦ residualKernel.profStage1 v 37) 37)

/-- At `β = 37π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode37`. -/
theorem resNode37_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 37)
      (fun v ↦ residualKernel.profStage1 v 37) 37 resNode37 = true := by
  decide +kernel

/-- The packed pairings at the node `38`. -/
def resNode38 : ℕ := precomputed% 26775 0x19d0a1d734223a62
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 38)
    (fun v ↦ residualKernel.profStage1 v 38) 38)

/-- At `β = 38π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode38`. -/
theorem resNode38_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 38)
      (fun v ↦ residualKernel.profStage1 v 38) 38 resNode38 = true := by
  decide +kernel

/-- The packed pairings at the node `39`. -/
def resNode39 : ℕ := precomputed% 26775 0xdc79d62c97f9edc2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 39)
    (fun v ↦ residualKernel.profStage1 v 39) 39)

/-- At `β = 39π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode39`. -/
theorem resNode39_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 39)
      (fun v ↦ residualKernel.profStage1 v 39) 39 resNode39 = true := by
  decide +kernel

/-- The packed pairings at the node `40`. -/
def resNode40 : ℕ := precomputed% 26775 0x61d42dfad572514f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 40)
    (fun v ↦ residualKernel.profStage1 v 40) 40)

/-- At `β = 40π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode40`. -/
theorem resNode40_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 40)
      (fun v ↦ residualKernel.profStage1 v 40) 40 resNode40 = true := by
  decide +kernel

/-- The packed pairings at the node `41`. -/
def resNode41 : ℕ := precomputed% 26775 0x2d836d683056124c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 41)
    (fun v ↦ residualKernel.profStage1 v 41) 41)

/-- At `β = 41π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode41`. -/
theorem resNode41_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 41)
      (fun v ↦ residualKernel.profStage1 v 41) 41 resNode41 = true := by
  decide +kernel

/-- The packed pairings at the node `42`. -/
def resNode42 : ℕ := precomputed% 26775 0xdfdd3a045f0a6815
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 42)
    (fun v ↦ residualKernel.profStage1 v 42) 42)

/-- At `β = 42π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode42`. -/
theorem resNode42_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 42)
      (fun v ↦ residualKernel.profStage1 v 42) 42 resNode42 = true := by
  decide +kernel

/-- The packed pairings at the node `43`. -/
def resNode43 : ℕ := precomputed% 26775 0xc68329ede816e017
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 43)
    (fun v ↦ residualKernel.profStage1 v 43) 43)

/-- At `β = 43π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode43`. -/
theorem resNode43_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 43)
      (fun v ↦ residualKernel.profStage1 v 43) 43 resNode43 = true := by
  decide +kernel

/-- The packed pairings at the node `44`. -/
def resNode44 : ℕ := precomputed% 26775 0x2fce3beeb9bae6ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 44)
    (fun v ↦ residualKernel.profStage1 v 44) 44)

/-- At `β = 44π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode44`. -/
theorem resNode44_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 44)
      (fun v ↦ residualKernel.profStage1 v 44) 44 resNode44 = true := by
  decide +kernel

/-- The packed pairings at the node `45`. -/
def resNode45 : ℕ := precomputed% 26775 0x10d923329be1d27e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 45)
    (fun v ↦ residualKernel.profStage1 v 45) 45)

/-- At `β = 45π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode45`. -/
theorem resNode45_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 45)
      (fun v ↦ residualKernel.profStage1 v 45) 45 resNode45 = true := by
  decide +kernel

/-- The packed pairings at the node `46`. -/
def resNode46 : ℕ := precomputed% 26775 0xf94e257252098cfc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 46)
    (fun v ↦ residualKernel.profStage1 v 46) 46)

/-- At `β = 46π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode46`. -/
theorem resNode46_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 46)
      (fun v ↦ residualKernel.profStage1 v 46) 46 resNode46 = true := by
  decide +kernel

/-- The packed pairings at the node `47`. -/
def resNode47 : ℕ := precomputed% 26775 0xe6ea06b8d12f256e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 47)
    (fun v ↦ residualKernel.profStage1 v 47) 47)

/-- At `β = 47π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode47`. -/
theorem resNode47_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 47)
      (fun v ↦ residualKernel.profStage1 v 47) 47 resNode47 = true := by
  decide +kernel

/-- The packed pairings at the node `48`. -/
def resNode48 : ℕ := precomputed% 26775 0x9cfce8b019f69c7c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 48)
    (fun v ↦ residualKernel.profStage1 v 48) 48)

/-- At `β = 48π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode48`. -/
theorem resNode48_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 48)
      (fun v ↦ residualKernel.profStage1 v 48) 48 resNode48 = true := by
  decide +kernel

/-- The packed pairings at the node `49`. -/
def resNode49 : ℕ := precomputed% 26775 0x7724c98364728403
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 49)
    (fun v ↦ residualKernel.profStage1 v 49) 49)

/-- At `β = 49π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode49`. -/
theorem resNode49_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 49)
      (fun v ↦ residualKernel.profStage1 v 49) 49 resNode49 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
