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
# The residual pairings at the nodes 1100 to 1124

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1100`. -/
def resNode1100 : ℕ := precomputed% 26775 0x6ccf99ae3e920d6e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1100)
    (fun v ↦ residualKernel.profStage1 v 1100) 1100)

/-- At `β = 1100π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1100`. -/
theorem resNode1100_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1100)
      (fun v ↦ residualKernel.profStage1 v 1100) 1100 resNode1100 = true := by
  decide +kernel

/-- The packed pairings at the node `1101`. -/
def resNode1101 : ℕ := precomputed% 26775 0x80d4b04d5c06de10
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1101)
    (fun v ↦ residualKernel.profStage1 v 1101) 1101)

/-- At `β = 1101π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1101`. -/
theorem resNode1101_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1101)
      (fun v ↦ residualKernel.profStage1 v 1101) 1101 resNode1101 = true := by
  decide +kernel

/-- The packed pairings at the node `1102`. -/
def resNode1102 : ℕ := precomputed% 26775 0x1b8abf04f0b26aa1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1102)
    (fun v ↦ residualKernel.profStage1 v 1102) 1102)

/-- At `β = 1102π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1102`. -/
theorem resNode1102_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1102)
      (fun v ↦ residualKernel.profStage1 v 1102) 1102 resNode1102 = true := by
  decide +kernel

/-- The packed pairings at the node `1103`. -/
def resNode1103 : ℕ := precomputed% 26775 0x2f999745a6af9fa3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1103)
    (fun v ↦ residualKernel.profStage1 v 1103) 1103)

/-- At `β = 1103π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1103`. -/
theorem resNode1103_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1103)
      (fun v ↦ residualKernel.profStage1 v 1103) 1103 resNode1103 = true := by
  decide +kernel

/-- The packed pairings at the node `1104`. -/
def resNode1104 : ℕ := precomputed% 26775 0xfb64bd45c19a3f4b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1104)
    (fun v ↦ residualKernel.profStage1 v 1104) 1104)

/-- At `β = 1104π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1104`. -/
theorem resNode1104_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1104)
      (fun v ↦ residualKernel.profStage1 v 1104) 1104 resNode1104 = true := by
  decide +kernel

/-- The packed pairings at the node `1105`. -/
def resNode1105 : ℕ := precomputed% 26775 0xa44117888da5a6c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1105)
    (fun v ↦ residualKernel.profStage1 v 1105) 1105)

/-- At `β = 1105π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1105`. -/
theorem resNode1105_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1105)
      (fun v ↦ residualKernel.profStage1 v 1105) 1105 resNode1105 = true := by
  decide +kernel

/-- The packed pairings at the node `1106`. -/
def resNode1106 : ℕ := precomputed% 26775 0x6cfb4bfb31695e59
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1106)
    (fun v ↦ residualKernel.profStage1 v 1106) 1106)

/-- At `β = 1106π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1106`. -/
theorem resNode1106_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1106)
      (fun v ↦ residualKernel.profStage1 v 1106) 1106 resNode1106 = true := by
  decide +kernel

/-- The packed pairings at the node `1107`. -/
def resNode1107 : ℕ := precomputed% 26775 0x264632028e7fd4df
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1107)
    (fun v ↦ residualKernel.profStage1 v 1107) 1107)

/-- At `β = 1107π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1107`. -/
theorem resNode1107_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1107)
      (fun v ↦ residualKernel.profStage1 v 1107) 1107 resNode1107 = true := by
  decide +kernel

/-- The packed pairings at the node `1108`. -/
def resNode1108 : ℕ := precomputed% 26775 0x84f6536c8aa33419
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1108)
    (fun v ↦ residualKernel.profStage1 v 1108) 1108)

/-- At `β = 1108π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1108`. -/
theorem resNode1108_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1108)
      (fun v ↦ residualKernel.profStage1 v 1108) 1108 resNode1108 = true := by
  decide +kernel

/-- The packed pairings at the node `1109`. -/
def resNode1109 : ℕ := precomputed% 26775 0xc93dd7ebd5128dc4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1109)
    (fun v ↦ residualKernel.profStage1 v 1109) 1109)

/-- At `β = 1109π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1109`. -/
theorem resNode1109_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1109)
      (fun v ↦ residualKernel.profStage1 v 1109) 1109 resNode1109 = true := by
  decide +kernel

/-- The packed pairings at the node `1110`. -/
def resNode1110 : ℕ := precomputed% 26775 0x081f067a4cbe8870
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1110)
    (fun v ↦ residualKernel.profStage1 v 1110) 1110)

/-- At `β = 1110π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1110`. -/
theorem resNode1110_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1110)
      (fun v ↦ residualKernel.profStage1 v 1110) 1110 resNode1110 = true := by
  decide +kernel

/-- The packed pairings at the node `1111`. -/
def resNode1111 : ℕ := precomputed% 26775 0xfe3541e13f6c8183
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1111)
    (fun v ↦ residualKernel.profStage1 v 1111) 1111)

/-- At `β = 1111π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1111`. -/
theorem resNode1111_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1111)
      (fun v ↦ residualKernel.profStage1 v 1111) 1111 resNode1111 = true := by
  decide +kernel

/-- The packed pairings at the node `1112`. -/
def resNode1112 : ℕ := precomputed% 26775 0x74635d8415ac6d59
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1112)
    (fun v ↦ residualKernel.profStage1 v 1112) 1112)

/-- At `β = 1112π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1112`. -/
theorem resNode1112_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1112)
      (fun v ↦ residualKernel.profStage1 v 1112) 1112 resNode1112 = true := by
  decide +kernel

/-- The packed pairings at the node `1113`. -/
def resNode1113 : ℕ := precomputed% 26775 0x53a8fe5a248374ec
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1113)
    (fun v ↦ residualKernel.profStage1 v 1113) 1113)

/-- At `β = 1113π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1113`. -/
theorem resNode1113_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1113)
      (fun v ↦ residualKernel.profStage1 v 1113) 1113 resNode1113 = true := by
  decide +kernel

/-- The packed pairings at the node `1114`. -/
def resNode1114 : ℕ := precomputed% 26775 0x9bc21e1e2c558f1f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1114)
    (fun v ↦ residualKernel.profStage1 v 1114) 1114)

/-- At `β = 1114π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1114`. -/
theorem resNode1114_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1114)
      (fun v ↦ residualKernel.profStage1 v 1114) 1114 resNode1114 = true := by
  decide +kernel

/-- The packed pairings at the node `1115`. -/
def resNode1115 : ℕ := precomputed% 26775 0xf7eea4369d653b01
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1115)
    (fun v ↦ residualKernel.profStage1 v 1115) 1115)

/-- At `β = 1115π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1115`. -/
theorem resNode1115_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1115)
      (fun v ↦ residualKernel.profStage1 v 1115) 1115 resNode1115 = true := by
  decide +kernel

/-- The packed pairings at the node `1116`. -/
def resNode1116 : ℕ := precomputed% 26775 0x7e172c51c538320e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1116)
    (fun v ↦ residualKernel.profStage1 v 1116) 1116)

/-- At `β = 1116π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1116`. -/
theorem resNode1116_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1116)
      (fun v ↦ residualKernel.profStage1 v 1116) 1116 resNode1116 = true := by
  decide +kernel

/-- The packed pairings at the node `1117`. -/
def resNode1117 : ℕ := precomputed% 26775 0x1c2e27469fd79e09
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1117)
    (fun v ↦ residualKernel.profStage1 v 1117) 1117)

/-- At `β = 1117π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1117`. -/
theorem resNode1117_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1117)
      (fun v ↦ residualKernel.profStage1 v 1117) 1117 resNode1117 = true := by
  decide +kernel

/-- The packed pairings at the node `1118`. -/
def resNode1118 : ℕ := precomputed% 26775 0x7fcf013f2e692d41
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1118)
    (fun v ↦ residualKernel.profStage1 v 1118) 1118)

/-- At `β = 1118π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1118`. -/
theorem resNode1118_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1118)
      (fun v ↦ residualKernel.profStage1 v 1118) 1118 resNode1118 = true := by
  decide +kernel

/-- The packed pairings at the node `1119`. -/
def resNode1119 : ℕ := precomputed% 26775 0xffcbaa6f82a09099
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1119)
    (fun v ↦ residualKernel.profStage1 v 1119) 1119)

/-- At `β = 1119π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1119`. -/
theorem resNode1119_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1119)
      (fun v ↦ residualKernel.profStage1 v 1119) 1119 resNode1119 = true := by
  decide +kernel

/-- The packed pairings at the node `1120`. -/
def resNode1120 : ℕ := precomputed% 26775 0x3e7b68de8b92528a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1120)
    (fun v ↦ residualKernel.profStage1 v 1120) 1120)

/-- At `β = 1120π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1120`. -/
theorem resNode1120_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1120)
      (fun v ↦ residualKernel.profStage1 v 1120) 1120 resNode1120 = true := by
  decide +kernel

/-- The packed pairings at the node `1121`. -/
def resNode1121 : ℕ := precomputed% 26775 0x9fd99e68c2130ef3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1121)
    (fun v ↦ residualKernel.profStage1 v 1121) 1121)

/-- At `β = 1121π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1121`. -/
theorem resNode1121_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1121)
      (fun v ↦ residualKernel.profStage1 v 1121) 1121 resNode1121 = true := by
  decide +kernel

/-- The packed pairings at the node `1122`. -/
def resNode1122 : ℕ := precomputed% 26775 0xbf7ea424b95402ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1122)
    (fun v ↦ residualKernel.profStage1 v 1122) 1122)

/-- At `β = 1122π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1122`. -/
theorem resNode1122_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1122)
      (fun v ↦ residualKernel.profStage1 v 1122) 1122 resNode1122 = true := by
  decide +kernel

/-- The packed pairings at the node `1123`. -/
def resNode1123 : ℕ := precomputed% 26775 0x2f0380c4b122ea0e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1123)
    (fun v ↦ residualKernel.profStage1 v 1123) 1123)

/-- At `β = 1123π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1123`. -/
theorem resNode1123_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1123)
      (fun v ↦ residualKernel.profStage1 v 1123) 1123 resNode1123 = true := by
  decide +kernel

/-- The packed pairings at the node `1124`. -/
def resNode1124 : ℕ := precomputed% 26775 0x3e1428fb896bf1b8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1124)
    (fun v ↦ residualKernel.profStage1 v 1124) 1124)

/-- At `β = 1124π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1124`. -/
theorem resNode1124_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1124)
      (fun v ↦ residualKernel.profStage1 v 1124) 1124 resNode1124 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
