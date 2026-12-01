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
# The residual pairings at the nodes 1150 to 1174

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1150`. -/
def resNode1150 : ℕ := precomputed% 26775 0xdba476d8bf45a675
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1150)
    (fun v ↦ residualKernel.profStage1 v 1150) 1150)

/-- At `β = 1150π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1150`. -/
theorem resNode1150_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1150)
      (fun v ↦ residualKernel.profStage1 v 1150) 1150 resNode1150 = true := by
  decide +kernel

/-- The packed pairings at the node `1151`. -/
def resNode1151 : ℕ := precomputed% 26775 0x80682dd6497decff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1151)
    (fun v ↦ residualKernel.profStage1 v 1151) 1151)

/-- At `β = 1151π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1151`. -/
theorem resNode1151_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1151)
      (fun v ↦ residualKernel.profStage1 v 1151) 1151 resNode1151 = true := by
  decide +kernel

/-- The packed pairings at the node `1152`. -/
def resNode1152 : ℕ := precomputed% 26775 0xab416ac7d63eb4da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1152)
    (fun v ↦ residualKernel.profStage1 v 1152) 1152)

/-- At `β = 1152π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1152`. -/
theorem resNode1152_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1152)
      (fun v ↦ residualKernel.profStage1 v 1152) 1152 resNode1152 = true := by
  decide +kernel

/-- The packed pairings at the node `1153`. -/
def resNode1153 : ℕ := precomputed% 26775 0x3a62c97963ccad4f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1153)
    (fun v ↦ residualKernel.profStage1 v 1153) 1153)

/-- At `β = 1153π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1153`. -/
theorem resNode1153_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1153)
      (fun v ↦ residualKernel.profStage1 v 1153) 1153 resNode1153 = true := by
  decide +kernel

/-- The packed pairings at the node `1154`. -/
def resNode1154 : ℕ := precomputed% 26775 0xa825bc5763bf7346
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1154)
    (fun v ↦ residualKernel.profStage1 v 1154) 1154)

/-- At `β = 1154π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1154`. -/
theorem resNode1154_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1154)
      (fun v ↦ residualKernel.profStage1 v 1154) 1154 resNode1154 = true := by
  decide +kernel

/-- The packed pairings at the node `1155`. -/
def resNode1155 : ℕ := precomputed% 26775 0x6dea42ac64ee6901
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1155)
    (fun v ↦ residualKernel.profStage1 v 1155) 1155)

/-- At `β = 1155π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1155`. -/
theorem resNode1155_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1155)
      (fun v ↦ residualKernel.profStage1 v 1155) 1155 resNode1155 = true := by
  decide +kernel

/-- The packed pairings at the node `1156`. -/
def resNode1156 : ℕ := precomputed% 26775 0x6872bc61a0ac31d4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1156)
    (fun v ↦ residualKernel.profStage1 v 1156) 1156)

/-- At `β = 1156π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1156`. -/
theorem resNode1156_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1156)
      (fun v ↦ residualKernel.profStage1 v 1156) 1156 resNode1156 = true := by
  decide +kernel

/-- The packed pairings at the node `1157`. -/
def resNode1157 : ℕ := precomputed% 26775 0xd11c362f2cf9ebfa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1157)
    (fun v ↦ residualKernel.profStage1 v 1157) 1157)

/-- At `β = 1157π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1157`. -/
theorem resNode1157_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1157)
      (fun v ↦ residualKernel.profStage1 v 1157) 1157 resNode1157 = true := by
  decide +kernel

/-- The packed pairings at the node `1158`. -/
def resNode1158 : ℕ := precomputed% 26775 0x4012f123a6ee59f4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1158)
    (fun v ↦ residualKernel.profStage1 v 1158) 1158)

/-- At `β = 1158π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1158`. -/
theorem resNode1158_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1158)
      (fun v ↦ residualKernel.profStage1 v 1158) 1158 resNode1158 = true := by
  decide +kernel

/-- The packed pairings at the node `1159`. -/
def resNode1159 : ℕ := precomputed% 26775 0x4ba4f7a72e60332a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1159)
    (fun v ↦ residualKernel.profStage1 v 1159) 1159)

/-- At `β = 1159π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1159`. -/
theorem resNode1159_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1159)
      (fun v ↦ residualKernel.profStage1 v 1159) 1159 resNode1159 = true := by
  decide +kernel

/-- The packed pairings at the node `1160`. -/
def resNode1160 : ℕ := precomputed% 26775 0xd2755c263ce396b3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1160)
    (fun v ↦ residualKernel.profStage1 v 1160) 1160)

/-- At `β = 1160π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1160`. -/
theorem resNode1160_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1160)
      (fun v ↦ residualKernel.profStage1 v 1160) 1160 resNode1160 = true := by
  decide +kernel

/-- The packed pairings at the node `1161`. -/
def resNode1161 : ℕ := precomputed% 26775 0xb89767b71abe33ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1161)
    (fun v ↦ residualKernel.profStage1 v 1161) 1161)

/-- At `β = 1161π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1161`. -/
theorem resNode1161_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1161)
      (fun v ↦ residualKernel.profStage1 v 1161) 1161 resNode1161 = true := by
  decide +kernel

/-- The packed pairings at the node `1162`. -/
def resNode1162 : ℕ := precomputed% 26775 0xee0cfe514895df27
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1162)
    (fun v ↦ residualKernel.profStage1 v 1162) 1162)

/-- At `β = 1162π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1162`. -/
theorem resNode1162_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1162)
      (fun v ↦ residualKernel.profStage1 v 1162) 1162 resNode1162 = true := by
  decide +kernel

/-- The packed pairings at the node `1163`. -/
def resNode1163 : ℕ := precomputed% 26775 0x3686a4b07bba892e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1163)
    (fun v ↦ residualKernel.profStage1 v 1163) 1163)

/-- At `β = 1163π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1163`. -/
theorem resNode1163_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1163)
      (fun v ↦ residualKernel.profStage1 v 1163) 1163 resNode1163 = true := by
  decide +kernel

/-- The packed pairings at the node `1164`. -/
def resNode1164 : ℕ := precomputed% 26775 0x4409597db372130c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1164)
    (fun v ↦ residualKernel.profStage1 v 1164) 1164)

/-- At `β = 1164π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1164`. -/
theorem resNode1164_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1164)
      (fun v ↦ residualKernel.profStage1 v 1164) 1164 resNode1164 = true := by
  decide +kernel

/-- The packed pairings at the node `1165`. -/
def resNode1165 : ℕ := precomputed% 26775 0x71f68e66324c4cc5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1165)
    (fun v ↦ residualKernel.profStage1 v 1165) 1165)

/-- At `β = 1165π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1165`. -/
theorem resNode1165_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1165)
      (fun v ↦ residualKernel.profStage1 v 1165) 1165 resNode1165 = true := by
  decide +kernel

/-- The packed pairings at the node `1166`. -/
def resNode1166 : ℕ := precomputed% 26775 0xbe0b047730acacee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1166)
    (fun v ↦ residualKernel.profStage1 v 1166) 1166)

/-- At `β = 1166π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1166`. -/
theorem resNode1166_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1166)
      (fun v ↦ residualKernel.profStage1 v 1166) 1166 resNode1166 = true := by
  decide +kernel

/-- The packed pairings at the node `1167`. -/
def resNode1167 : ℕ := precomputed% 26775 0x7cfd05f1cb7a42e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1167)
    (fun v ↦ residualKernel.profStage1 v 1167) 1167)

/-- At `β = 1167π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1167`. -/
theorem resNode1167_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1167)
      (fun v ↦ residualKernel.profStage1 v 1167) 1167 resNode1167 = true := by
  decide +kernel

/-- The packed pairings at the node `1168`. -/
def resNode1168 : ℕ := precomputed% 26775 0x678179c9b5ce7d18
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1168)
    (fun v ↦ residualKernel.profStage1 v 1168) 1168)

/-- At `β = 1168π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1168`. -/
theorem resNode1168_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1168)
      (fun v ↦ residualKernel.profStage1 v 1168) 1168 resNode1168 = true := by
  decide +kernel

/-- The packed pairings at the node `1169`. -/
def resNode1169 : ℕ := precomputed% 26775 0xb082e35934e427bf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1169)
    (fun v ↦ residualKernel.profStage1 v 1169) 1169)

/-- At `β = 1169π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1169`. -/
theorem resNode1169_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1169)
      (fun v ↦ residualKernel.profStage1 v 1169) 1169 resNode1169 = true := by
  decide +kernel

/-- The packed pairings at the node `1170`. -/
def resNode1170 : ℕ := precomputed% 26775 0x0ab8e64cb3bbf8a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1170)
    (fun v ↦ residualKernel.profStage1 v 1170) 1170)

/-- At `β = 1170π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1170`. -/
theorem resNode1170_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1170)
      (fun v ↦ residualKernel.profStage1 v 1170) 1170 resNode1170 = true := by
  decide +kernel

/-- The packed pairings at the node `1171`. -/
def resNode1171 : ℕ := precomputed% 26775 0x7b6e4b5372f24bd7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1171)
    (fun v ↦ residualKernel.profStage1 v 1171) 1171)

/-- At `β = 1171π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1171`. -/
theorem resNode1171_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1171)
      (fun v ↦ residualKernel.profStage1 v 1171) 1171 resNode1171 = true := by
  decide +kernel

/-- The packed pairings at the node `1172`. -/
def resNode1172 : ℕ := precomputed% 26775 0x2056ef9cafdfe821
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1172)
    (fun v ↦ residualKernel.profStage1 v 1172) 1172)

/-- At `β = 1172π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1172`. -/
theorem resNode1172_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1172)
      (fun v ↦ residualKernel.profStage1 v 1172) 1172 resNode1172 = true := by
  decide +kernel

/-- The packed pairings at the node `1173`. -/
def resNode1173 : ℕ := precomputed% 26775 0x780565074c047d18
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1173)
    (fun v ↦ residualKernel.profStage1 v 1173) 1173)

/-- At `β = 1173π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1173`. -/
theorem resNode1173_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1173)
      (fun v ↦ residualKernel.profStage1 v 1173) 1173 resNode1173 = true := by
  decide +kernel

/-- The packed pairings at the node `1174`. -/
def resNode1174 : ℕ := precomputed% 26775 0xb7f8574023989d0c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1174)
    (fun v ↦ residualKernel.profStage1 v 1174) 1174)

/-- At `β = 1174π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1174`. -/
theorem resNode1174_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1174)
      (fun v ↦ residualKernel.profStage1 v 1174) 1174 resNode1174 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
