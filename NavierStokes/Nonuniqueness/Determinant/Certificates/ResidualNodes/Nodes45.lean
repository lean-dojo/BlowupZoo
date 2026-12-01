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
# The residual pairings at the nodes 1125 to 1149

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1125`. -/
def resNode1125 : ℕ := precomputed% 26775 0x8745d71f84f80ceb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1125)
    (fun v ↦ residualKernel.profStage1 v 1125) 1125)

/-- At `β = 1125π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1125`. -/
theorem resNode1125_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1125)
      (fun v ↦ residualKernel.profStage1 v 1125) 1125 resNode1125 = true := by
  decide +kernel

/-- The packed pairings at the node `1126`. -/
def resNode1126 : ℕ := precomputed% 26775 0x3c72614f34d87e05
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1126)
    (fun v ↦ residualKernel.profStage1 v 1126) 1126)

/-- At `β = 1126π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1126`. -/
theorem resNode1126_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1126)
      (fun v ↦ residualKernel.profStage1 v 1126) 1126 resNode1126 = true := by
  decide +kernel

/-- The packed pairings at the node `1127`. -/
def resNode1127 : ℕ := precomputed% 26775 0x8f223fe3574128e2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1127)
    (fun v ↦ residualKernel.profStage1 v 1127) 1127)

/-- At `β = 1127π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1127`. -/
theorem resNode1127_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1127)
      (fun v ↦ residualKernel.profStage1 v 1127) 1127 resNode1127 = true := by
  decide +kernel

/-- The packed pairings at the node `1128`. -/
def resNode1128 : ℕ := precomputed% 26775 0xd635aa561b077cdb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1128)
    (fun v ↦ residualKernel.profStage1 v 1128) 1128)

/-- At `β = 1128π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1128`. -/
theorem resNode1128_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1128)
      (fun v ↦ residualKernel.profStage1 v 1128) 1128 resNode1128 = true := by
  decide +kernel

/-- The packed pairings at the node `1129`. -/
def resNode1129 : ℕ := precomputed% 26775 0xf4d31224880dfecf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1129)
    (fun v ↦ residualKernel.profStage1 v 1129) 1129)

/-- At `β = 1129π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1129`. -/
theorem resNode1129_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1129)
      (fun v ↦ residualKernel.profStage1 v 1129) 1129 resNode1129 = true := by
  decide +kernel

/-- The packed pairings at the node `1130`. -/
def resNode1130 : ℕ := precomputed% 26775 0x9a4c350e9477a56e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1130)
    (fun v ↦ residualKernel.profStage1 v 1130) 1130)

/-- At `β = 1130π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1130`. -/
theorem resNode1130_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1130)
      (fun v ↦ residualKernel.profStage1 v 1130) 1130 resNode1130 = true := by
  decide +kernel

/-- The packed pairings at the node `1131`. -/
def resNode1131 : ℕ := precomputed% 26775 0x80f5372d611fb736
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1131)
    (fun v ↦ residualKernel.profStage1 v 1131) 1131)

/-- At `β = 1131π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1131`. -/
theorem resNode1131_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1131)
      (fun v ↦ residualKernel.profStage1 v 1131) 1131 resNode1131 = true := by
  decide +kernel

/-- The packed pairings at the node `1132`. -/
def resNode1132 : ℕ := precomputed% 26775 0x5d254b090e20f250
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1132)
    (fun v ↦ residualKernel.profStage1 v 1132) 1132)

/-- At `β = 1132π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1132`. -/
theorem resNode1132_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1132)
      (fun v ↦ residualKernel.profStage1 v 1132) 1132 resNode1132 = true := by
  decide +kernel

/-- The packed pairings at the node `1133`. -/
def resNode1133 : ℕ := precomputed% 26775 0x2b4768ebf151804b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1133)
    (fun v ↦ residualKernel.profStage1 v 1133) 1133)

/-- At `β = 1133π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1133`. -/
theorem resNode1133_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1133)
      (fun v ↦ residualKernel.profStage1 v 1133) 1133 resNode1133 = true := by
  decide +kernel

/-- The packed pairings at the node `1134`. -/
def resNode1134 : ℕ := precomputed% 26775 0x3ff6e4fbe0f5e317
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1134)
    (fun v ↦ residualKernel.profStage1 v 1134) 1134)

/-- At `β = 1134π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1134`. -/
theorem resNode1134_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1134)
      (fun v ↦ residualKernel.profStage1 v 1134) 1134 resNode1134 = true := by
  decide +kernel

/-- The packed pairings at the node `1135`. -/
def resNode1135 : ℕ := precomputed% 26775 0x45d4aed6f55a9cf0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1135)
    (fun v ↦ residualKernel.profStage1 v 1135) 1135)

/-- At `β = 1135π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1135`. -/
theorem resNode1135_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1135)
      (fun v ↦ residualKernel.profStage1 v 1135) 1135 resNode1135 = true := by
  decide +kernel

/-- The packed pairings at the node `1136`. -/
def resNode1136 : ℕ := precomputed% 26775 0xe775aea8da3a50cf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1136)
    (fun v ↦ residualKernel.profStage1 v 1136) 1136)

/-- At `β = 1136π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1136`. -/
theorem resNode1136_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1136)
      (fun v ↦ residualKernel.profStage1 v 1136) 1136 resNode1136 = true := by
  decide +kernel

/-- The packed pairings at the node `1137`. -/
def resNode1137 : ℕ := precomputed% 26775 0x0a5234a7c120e9f4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1137)
    (fun v ↦ residualKernel.profStage1 v 1137) 1137)

/-- At `β = 1137π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1137`. -/
theorem resNode1137_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1137)
      (fun v ↦ residualKernel.profStage1 v 1137) 1137 resNode1137 = true := by
  decide +kernel

/-- The packed pairings at the node `1138`. -/
def resNode1138 : ℕ := precomputed% 26775 0x3a65c4127565af1c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1138)
    (fun v ↦ residualKernel.profStage1 v 1138) 1138)

/-- At `β = 1138π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1138`. -/
theorem resNode1138_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1138)
      (fun v ↦ residualKernel.profStage1 v 1138) 1138 resNode1138 = true := by
  decide +kernel

/-- The packed pairings at the node `1139`. -/
def resNode1139 : ℕ := precomputed% 26775 0x3f71ed6229277774
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1139)
    (fun v ↦ residualKernel.profStage1 v 1139) 1139)

/-- At `β = 1139π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1139`. -/
theorem resNode1139_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1139)
      (fun v ↦ residualKernel.profStage1 v 1139) 1139 resNode1139 = true := by
  decide +kernel

/-- The packed pairings at the node `1140`. -/
def resNode1140 : ℕ := precomputed% 26775 0x6abdfde83eb04a70
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1140)
    (fun v ↦ residualKernel.profStage1 v 1140) 1140)

/-- At `β = 1140π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1140`. -/
theorem resNode1140_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1140)
      (fun v ↦ residualKernel.profStage1 v 1140) 1140 resNode1140 = true := by
  decide +kernel

/-- The packed pairings at the node `1141`. -/
def resNode1141 : ℕ := precomputed% 26775 0xef374e9dc760a8e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1141)
    (fun v ↦ residualKernel.profStage1 v 1141) 1141)

/-- At `β = 1141π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1141`. -/
theorem resNode1141_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1141)
      (fun v ↦ residualKernel.profStage1 v 1141) 1141 resNode1141 = true := by
  decide +kernel

/-- The packed pairings at the node `1142`. -/
def resNode1142 : ℕ := precomputed% 26775 0x9c26955302eedccb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1142)
    (fun v ↦ residualKernel.profStage1 v 1142) 1142)

/-- At `β = 1142π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1142`. -/
theorem resNode1142_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1142)
      (fun v ↦ residualKernel.profStage1 v 1142) 1142 resNode1142 = true := by
  decide +kernel

/-- The packed pairings at the node `1143`. -/
def resNode1143 : ℕ := precomputed% 26775 0x3a664d228b51cdf9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1143)
    (fun v ↦ residualKernel.profStage1 v 1143) 1143)

/-- At `β = 1143π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1143`. -/
theorem resNode1143_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1143)
      (fun v ↦ residualKernel.profStage1 v 1143) 1143 resNode1143 = true := by
  decide +kernel

/-- The packed pairings at the node `1144`. -/
def resNode1144 : ℕ := precomputed% 26775 0x472850485ce5fef6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1144)
    (fun v ↦ residualKernel.profStage1 v 1144) 1144)

/-- At `β = 1144π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1144`. -/
theorem resNode1144_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1144)
      (fun v ↦ residualKernel.profStage1 v 1144) 1144 resNode1144 = true := by
  decide +kernel

/-- The packed pairings at the node `1145`. -/
def resNode1145 : ℕ := precomputed% 26775 0xc587b21a80ba393b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1145)
    (fun v ↦ residualKernel.profStage1 v 1145) 1145)

/-- At `β = 1145π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1145`. -/
theorem resNode1145_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1145)
      (fun v ↦ residualKernel.profStage1 v 1145) 1145 resNode1145 = true := by
  decide +kernel

/-- The packed pairings at the node `1146`. -/
def resNode1146 : ℕ := precomputed% 26775 0xe4af140276dcc737
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1146)
    (fun v ↦ residualKernel.profStage1 v 1146) 1146)

/-- At `β = 1146π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1146`. -/
theorem resNode1146_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1146)
      (fun v ↦ residualKernel.profStage1 v 1146) 1146 resNode1146 = true := by
  decide +kernel

/-- The packed pairings at the node `1147`. -/
def resNode1147 : ℕ := precomputed% 26775 0x984a8fb6782219de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1147)
    (fun v ↦ residualKernel.profStage1 v 1147) 1147)

/-- At `β = 1147π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1147`. -/
theorem resNode1147_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1147)
      (fun v ↦ residualKernel.profStage1 v 1147) 1147 resNode1147 = true := by
  decide +kernel

/-- The packed pairings at the node `1148`. -/
def resNode1148 : ℕ := precomputed% 26775 0xc8065f7f0b6e430c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1148)
    (fun v ↦ residualKernel.profStage1 v 1148) 1148)

/-- At `β = 1148π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1148`. -/
theorem resNode1148_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1148)
      (fun v ↦ residualKernel.profStage1 v 1148) 1148 resNode1148 = true := by
  decide +kernel

/-- The packed pairings at the node `1149`. -/
def resNode1149 : ℕ := precomputed% 26775 0x8b5deeeb3f04fe0c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1149)
    (fun v ↦ residualKernel.profStage1 v 1149) 1149)

/-- At `β = 1149π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1149`. -/
theorem resNode1149_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1149)
      (fun v ↦ residualKernel.profStage1 v 1149) 1149 resNode1149 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
