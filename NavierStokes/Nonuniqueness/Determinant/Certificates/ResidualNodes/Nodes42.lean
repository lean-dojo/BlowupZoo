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
# The residual pairings at the nodes 1050 to 1074

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1050`. -/
def resNode1050 : ℕ := precomputed% 26775 0x7f678203c03aa772
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1050)
    (fun v ↦ residualKernel.profStage1 v 1050) 1050)

/-- At `β = 1050π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1050`. -/
theorem resNode1050_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1050)
      (fun v ↦ residualKernel.profStage1 v 1050) 1050 resNode1050 = true := by
  decide +kernel

/-- The packed pairings at the node `1051`. -/
def resNode1051 : ℕ := precomputed% 26775 0xbffc35ffc70cc419
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1051)
    (fun v ↦ residualKernel.profStage1 v 1051) 1051)

/-- At `β = 1051π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1051`. -/
theorem resNode1051_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1051)
      (fun v ↦ residualKernel.profStage1 v 1051) 1051 resNode1051 = true := by
  decide +kernel

/-- The packed pairings at the node `1052`. -/
def resNode1052 : ℕ := precomputed% 26775 0x25d0f766d6684e40
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1052)
    (fun v ↦ residualKernel.profStage1 v 1052) 1052)

/-- At `β = 1052π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1052`. -/
theorem resNode1052_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1052)
      (fun v ↦ residualKernel.profStage1 v 1052) 1052 resNode1052 = true := by
  decide +kernel

/-- The packed pairings at the node `1053`. -/
def resNode1053 : ℕ := precomputed% 26775 0x694e190295797751
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1053)
    (fun v ↦ residualKernel.profStage1 v 1053) 1053)

/-- At `β = 1053π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1053`. -/
theorem resNode1053_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1053)
      (fun v ↦ residualKernel.profStage1 v 1053) 1053 resNode1053 = true := by
  decide +kernel

/-- The packed pairings at the node `1054`. -/
def resNode1054 : ℕ := precomputed% 26775 0xbabf6de8c4a85ef0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1054)
    (fun v ↦ residualKernel.profStage1 v 1054) 1054)

/-- At `β = 1054π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1054`. -/
theorem resNode1054_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1054)
      (fun v ↦ residualKernel.profStage1 v 1054) 1054 resNode1054 = true := by
  decide +kernel

/-- The packed pairings at the node `1055`. -/
def resNode1055 : ℕ := precomputed% 26775 0xaa96c5fbe84eddb3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1055)
    (fun v ↦ residualKernel.profStage1 v 1055) 1055)

/-- At `β = 1055π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1055`. -/
theorem resNode1055_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1055)
      (fun v ↦ residualKernel.profStage1 v 1055) 1055 resNode1055 = true := by
  decide +kernel

/-- The packed pairings at the node `1056`. -/
def resNode1056 : ℕ := precomputed% 26775 0xd6f199fa524f7497
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1056)
    (fun v ↦ residualKernel.profStage1 v 1056) 1056)

/-- At `β = 1056π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1056`. -/
theorem resNode1056_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1056)
      (fun v ↦ residualKernel.profStage1 v 1056) 1056 resNode1056 = true := by
  decide +kernel

/-- The packed pairings at the node `1057`. -/
def resNode1057 : ℕ := precomputed% 26775 0xf1a33b353be69735
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1057)
    (fun v ↦ residualKernel.profStage1 v 1057) 1057)

/-- At `β = 1057π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1057`. -/
theorem resNode1057_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1057)
      (fun v ↦ residualKernel.profStage1 v 1057) 1057 resNode1057 = true := by
  decide +kernel

/-- The packed pairings at the node `1058`. -/
def resNode1058 : ℕ := precomputed% 26775 0x99292c0c35d7f4ec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1058)
    (fun v ↦ residualKernel.profStage1 v 1058) 1058)

/-- At `β = 1058π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1058`. -/
theorem resNode1058_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1058)
      (fun v ↦ residualKernel.profStage1 v 1058) 1058 resNode1058 = true := by
  decide +kernel

/-- The packed pairings at the node `1059`. -/
def resNode1059 : ℕ := precomputed% 26775 0xba7335c8f04d8394
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1059)
    (fun v ↦ residualKernel.profStage1 v 1059) 1059)

/-- At `β = 1059π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1059`. -/
theorem resNode1059_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1059)
      (fun v ↦ residualKernel.profStage1 v 1059) 1059 resNode1059 = true := by
  decide +kernel

/-- The packed pairings at the node `1060`. -/
def resNode1060 : ℕ := precomputed% 26775 0x38ab4f149236ad01
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1060)
    (fun v ↦ residualKernel.profStage1 v 1060) 1060)

/-- At `β = 1060π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1060`. -/
theorem resNode1060_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1060)
      (fun v ↦ residualKernel.profStage1 v 1060) 1060 resNode1060 = true := by
  decide +kernel

/-- The packed pairings at the node `1061`. -/
def resNode1061 : ℕ := precomputed% 26775 0xe9f0697fac8e67ab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1061)
    (fun v ↦ residualKernel.profStage1 v 1061) 1061)

/-- At `β = 1061π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1061`. -/
theorem resNode1061_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1061)
      (fun v ↦ residualKernel.profStage1 v 1061) 1061 resNode1061 = true := by
  decide +kernel

/-- The packed pairings at the node `1062`. -/
def resNode1062 : ℕ := precomputed% 26775 0x4d10bfc609fb787e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1062)
    (fun v ↦ residualKernel.profStage1 v 1062) 1062)

/-- At `β = 1062π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1062`. -/
theorem resNode1062_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1062)
      (fun v ↦ residualKernel.profStage1 v 1062) 1062 resNode1062 = true := by
  decide +kernel

/-- The packed pairings at the node `1063`. -/
def resNode1063 : ℕ := precomputed% 26775 0x4cf844571bc8a3c1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1063)
    (fun v ↦ residualKernel.profStage1 v 1063) 1063)

/-- At `β = 1063π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1063`. -/
theorem resNode1063_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1063)
      (fun v ↦ residualKernel.profStage1 v 1063) 1063 resNode1063 = true := by
  decide +kernel

/-- The packed pairings at the node `1064`. -/
def resNode1064 : ℕ := precomputed% 26775 0x0b525f63f0e00590
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1064)
    (fun v ↦ residualKernel.profStage1 v 1064) 1064)

/-- At `β = 1064π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1064`. -/
theorem resNode1064_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1064)
      (fun v ↦ residualKernel.profStage1 v 1064) 1064 resNode1064 = true := by
  decide +kernel

/-- The packed pairings at the node `1065`. -/
def resNode1065 : ℕ := precomputed% 26775 0x31c41b27fdc03013
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1065)
    (fun v ↦ residualKernel.profStage1 v 1065) 1065)

/-- At `β = 1065π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1065`. -/
theorem resNode1065_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1065)
      (fun v ↦ residualKernel.profStage1 v 1065) 1065 resNode1065 = true := by
  decide +kernel

/-- The packed pairings at the node `1066`. -/
def resNode1066 : ℕ := precomputed% 26775 0xe11f053c00a678f9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1066)
    (fun v ↦ residualKernel.profStage1 v 1066) 1066)

/-- At `β = 1066π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1066`. -/
theorem resNode1066_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1066)
      (fun v ↦ residualKernel.profStage1 v 1066) 1066 resNode1066 = true := by
  decide +kernel

/-- The packed pairings at the node `1067`. -/
def resNode1067 : ℕ := precomputed% 26775 0xbe429c5125397c3e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1067)
    (fun v ↦ residualKernel.profStage1 v 1067) 1067)

/-- At `β = 1067π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1067`. -/
theorem resNode1067_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1067)
      (fun v ↦ residualKernel.profStage1 v 1067) 1067 resNode1067 = true := by
  decide +kernel

/-- The packed pairings at the node `1068`. -/
def resNode1068 : ℕ := precomputed% 26775 0xb1cbdac06fec86dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1068)
    (fun v ↦ residualKernel.profStage1 v 1068) 1068)

/-- At `β = 1068π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1068`. -/
theorem resNode1068_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1068)
      (fun v ↦ residualKernel.profStage1 v 1068) 1068 resNode1068 = true := by
  decide +kernel

/-- The packed pairings at the node `1069`. -/
def resNode1069 : ℕ := precomputed% 26775 0xdb3efa66f5d6d820
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1069)
    (fun v ↦ residualKernel.profStage1 v 1069) 1069)

/-- At `β = 1069π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1069`. -/
theorem resNode1069_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1069)
      (fun v ↦ residualKernel.profStage1 v 1069) 1069 resNode1069 = true := by
  decide +kernel

/-- The packed pairings at the node `1070`. -/
def resNode1070 : ℕ := precomputed% 26775 0x1b619897c220f91e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1070)
    (fun v ↦ residualKernel.profStage1 v 1070) 1070)

/-- At `β = 1070π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1070`. -/
theorem resNode1070_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1070)
      (fun v ↦ residualKernel.profStage1 v 1070) 1070 resNode1070 = true := by
  decide +kernel

/-- The packed pairings at the node `1071`. -/
def resNode1071 : ℕ := precomputed% 26775 0x8d1d30b40d966db7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1071)
    (fun v ↦ residualKernel.profStage1 v 1071) 1071)

/-- At `β = 1071π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1071`. -/
theorem resNode1071_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1071)
      (fun v ↦ residualKernel.profStage1 v 1071) 1071 resNode1071 = true := by
  decide +kernel

/-- The packed pairings at the node `1072`. -/
def resNode1072 : ℕ := precomputed% 26775 0x87c2015999553e99
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1072)
    (fun v ↦ residualKernel.profStage1 v 1072) 1072)

/-- At `β = 1072π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1072`. -/
theorem resNode1072_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1072)
      (fun v ↦ residualKernel.profStage1 v 1072) 1072 resNode1072 = true := by
  decide +kernel

/-- The packed pairings at the node `1073`. -/
def resNode1073 : ℕ := precomputed% 26775 0xe45a0636ca60af2b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1073)
    (fun v ↦ residualKernel.profStage1 v 1073) 1073)

/-- At `β = 1073π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1073`. -/
theorem resNode1073_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1073)
      (fun v ↦ residualKernel.profStage1 v 1073) 1073 resNode1073 = true := by
  decide +kernel

/-- The packed pairings at the node `1074`. -/
def resNode1074 : ℕ := precomputed% 26775 0xc8ccf87c4414a0dc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1074)
    (fun v ↦ residualKernel.profStage1 v 1074) 1074)

/-- At `β = 1074π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1074`. -/
theorem resNode1074_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1074)
      (fun v ↦ residualKernel.profStage1 v 1074) 1074 resNode1074 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
