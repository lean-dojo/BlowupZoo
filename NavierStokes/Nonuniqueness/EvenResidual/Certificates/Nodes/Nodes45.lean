/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 1125 to 1149

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `1125`. -/
def evNode1125 : ℕ := precomputed% 2280 0x1d40577cb94437f3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1125)
    (fun v ↦ evenKernel.profStage1 v 1125) 1125)

/-- At `β = 1125π/3612`, the stored values `evNode1125` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1125_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1125)
      (fun v ↦ evenKernel.profStage1 v 1125) 1125 evNode1125 = true := by
  decide +kernel

/-- The packed values at the node `1126`. -/
def evNode1126 : ℕ := precomputed% 2280 0x71ba45ed8da92664
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1126)
    (fun v ↦ evenKernel.profStage1 v 1126) 1126)

/-- At `β = 1126π/3612`, the stored values `evNode1126` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1126_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1126)
      (fun v ↦ evenKernel.profStage1 v 1126) 1126 evNode1126 = true := by
  decide +kernel

/-- The packed values at the node `1127`. -/
def evNode1127 : ℕ := precomputed% 2280 0x7531568356ec4ce2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1127)
    (fun v ↦ evenKernel.profStage1 v 1127) 1127)

/-- At `β = 1127π/3612`, the stored values `evNode1127` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1127_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1127)
      (fun v ↦ evenKernel.profStage1 v 1127) 1127 evNode1127 = true := by
  decide +kernel

/-- The packed values at the node `1128`. -/
def evNode1128 : ℕ := precomputed% 2280 0xef64fc1b9bfd5fc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1128)
    (fun v ↦ evenKernel.profStage1 v 1128) 1128)

/-- At `β = 1128π/3612`, the stored values `evNode1128` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1128_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1128)
      (fun v ↦ evenKernel.profStage1 v 1128) 1128 evNode1128 = true := by
  decide +kernel

/-- The packed values at the node `1129`. -/
def evNode1129 : ℕ := precomputed% 2280 0x014816278fed4d94
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1129)
    (fun v ↦ evenKernel.profStage1 v 1129) 1129)

/-- At `β = 1129π/3612`, the stored values `evNode1129` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1129_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1129)
      (fun v ↦ evenKernel.profStage1 v 1129) 1129 evNode1129 = true := by
  decide +kernel

/-- The packed values at the node `1130`. -/
def evNode1130 : ℕ := precomputed% 2280 0xbbfafcb21ee45f38
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1130)
    (fun v ↦ evenKernel.profStage1 v 1130) 1130)

/-- At `β = 1130π/3612`, the stored values `evNode1130` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1130_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1130)
      (fun v ↦ evenKernel.profStage1 v 1130) 1130 evNode1130 = true := by
  decide +kernel

/-- The packed values at the node `1131`. -/
def evNode1131 : ℕ := precomputed% 2280 0xd660fa8ca529b253
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1131)
    (fun v ↦ evenKernel.profStage1 v 1131) 1131)

/-- At `β = 1131π/3612`, the stored values `evNode1131` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1131_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1131)
      (fun v ↦ evenKernel.profStage1 v 1131) 1131 evNode1131 = true := by
  decide +kernel

/-- The packed values at the node `1132`. -/
def evNode1132 : ℕ := precomputed% 2280 0x71f778b9677fa225
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1132)
    (fun v ↦ evenKernel.profStage1 v 1132) 1132)

/-- At `β = 1132π/3612`, the stored values `evNode1132` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1132_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1132)
      (fun v ↦ evenKernel.profStage1 v 1132) 1132 evNode1132 = true := by
  decide +kernel

/-- The packed values at the node `1133`. -/
def evNode1133 : ℕ := precomputed% 2280 0x97761823e204dc27
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1133)
    (fun v ↦ evenKernel.profStage1 v 1133) 1133)

/-- At `β = 1133π/3612`, the stored values `evNode1133` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1133_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1133)
      (fun v ↦ evenKernel.profStage1 v 1133) 1133 evNode1133 = true := by
  decide +kernel

/-- The packed values at the node `1134`. -/
def evNode1134 : ℕ := precomputed% 2280 0x937808898e206853
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1134)
    (fun v ↦ evenKernel.profStage1 v 1134) 1134)

/-- At `β = 1134π/3612`, the stored values `evNode1134` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1134_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1134)
      (fun v ↦ evenKernel.profStage1 v 1134) 1134 evNode1134 = true := by
  decide +kernel

/-- The packed values at the node `1135`. -/
def evNode1135 : ℕ := precomputed% 2280 0x68e58c24c1112174
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1135)
    (fun v ↦ evenKernel.profStage1 v 1135) 1135)

/-- At `β = 1135π/3612`, the stored values `evNode1135` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1135_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1135)
      (fun v ↦ evenKernel.profStage1 v 1135) 1135 evNode1135 = true := by
  decide +kernel

/-- The packed values at the node `1136`. -/
def evNode1136 : ℕ := precomputed% 2280 0x043e1ef113a2514e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1136)
    (fun v ↦ evenKernel.profStage1 v 1136) 1136)

/-- At `β = 1136π/3612`, the stored values `evNode1136` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1136_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1136)
      (fun v ↦ evenKernel.profStage1 v 1136) 1136 evNode1136 = true := by
  decide +kernel

/-- The packed values at the node `1137`. -/
def evNode1137 : ℕ := precomputed% 2280 0x29434b524ea8ba76
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1137)
    (fun v ↦ evenKernel.profStage1 v 1137) 1137)

/-- At `β = 1137π/3612`, the stored values `evNode1137` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1137_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1137)
      (fun v ↦ evenKernel.profStage1 v 1137) 1137 evNode1137 = true := by
  decide +kernel

/-- The packed values at the node `1138`. -/
def evNode1138 : ℕ := precomputed% 2280 0x843b436a4691fbce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1138)
    (fun v ↦ evenKernel.profStage1 v 1138) 1138)

/-- At `β = 1138π/3612`, the stored values `evNode1138` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1138_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1138)
      (fun v ↦ evenKernel.profStage1 v 1138) 1138 evNode1138 = true := by
  decide +kernel

/-- The packed values at the node `1139`. -/
def evNode1139 : ℕ := precomputed% 2280 0x33c580dd55f10a97
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1139)
    (fun v ↦ evenKernel.profStage1 v 1139) 1139)

/-- At `β = 1139π/3612`, the stored values `evNode1139` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1139_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1139)
      (fun v ↦ evenKernel.profStage1 v 1139) 1139 evNode1139 = true := by
  decide +kernel

/-- The packed values at the node `1140`. -/
def evNode1140 : ℕ := precomputed% 2280 0x5b2d68eed3a274b0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1140)
    (fun v ↦ evenKernel.profStage1 v 1140) 1140)

/-- At `β = 1140π/3612`, the stored values `evNode1140` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1140_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1140)
      (fun v ↦ evenKernel.profStage1 v 1140) 1140 evNode1140 = true := by
  decide +kernel

/-- The packed values at the node `1141`. -/
def evNode1141 : ℕ := precomputed% 2280 0x3339db02971a3e89
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1141)
    (fun v ↦ evenKernel.profStage1 v 1141) 1141)

/-- At `β = 1141π/3612`, the stored values `evNode1141` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1141_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1141)
      (fun v ↦ evenKernel.profStage1 v 1141) 1141 evNode1141 = true := by
  decide +kernel

/-- The packed values at the node `1142`. -/
def evNode1142 : ℕ := precomputed% 2280 0x168fbac54cc3bc06
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1142)
    (fun v ↦ evenKernel.profStage1 v 1142) 1142)

/-- At `β = 1142π/3612`, the stored values `evNode1142` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1142_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1142)
      (fun v ↦ evenKernel.profStage1 v 1142) 1142 evNode1142 = true := by
  decide +kernel

/-- The packed values at the node `1143`. -/
def evNode1143 : ℕ := precomputed% 2280 0xa8a6a14a4695ad46
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1143)
    (fun v ↦ evenKernel.profStage1 v 1143) 1143)

/-- At `β = 1143π/3612`, the stored values `evNode1143` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1143_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1143)
      (fun v ↦ evenKernel.profStage1 v 1143) 1143 evNode1143 = true := by
  decide +kernel

/-- The packed values at the node `1144`. -/
def evNode1144 : ℕ := precomputed% 2280 0xd5ca4d9c553f47d9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1144)
    (fun v ↦ evenKernel.profStage1 v 1144) 1144)

/-- At `β = 1144π/3612`, the stored values `evNode1144` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1144_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1144)
      (fun v ↦ evenKernel.profStage1 v 1144) 1144 evNode1144 = true := by
  decide +kernel

/-- The packed values at the node `1145`. -/
def evNode1145 : ℕ := precomputed% 2280 0x74dc7df23ff996e6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1145)
    (fun v ↦ evenKernel.profStage1 v 1145) 1145)

/-- At `β = 1145π/3612`, the stored values `evNode1145` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1145_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1145)
      (fun v ↦ evenKernel.profStage1 v 1145) 1145 evNode1145 = true := by
  decide +kernel

/-- The packed values at the node `1146`. -/
def evNode1146 : ℕ := precomputed% 2280 0xad5aeba4bc72194a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1146)
    (fun v ↦ evenKernel.profStage1 v 1146) 1146)

/-- At `β = 1146π/3612`, the stored values `evNode1146` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1146_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1146)
      (fun v ↦ evenKernel.profStage1 v 1146) 1146 evNode1146 = true := by
  decide +kernel

/-- The packed values at the node `1147`. -/
def evNode1147 : ℕ := precomputed% 2280 0x64dc13de414cee4e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1147)
    (fun v ↦ evenKernel.profStage1 v 1147) 1147)

/-- At `β = 1147π/3612`, the stored values `evNode1147` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1147_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1147)
      (fun v ↦ evenKernel.profStage1 v 1147) 1147 evNode1147 = true := by
  decide +kernel

/-- The packed values at the node `1148`. -/
def evNode1148 : ℕ := precomputed% 2280 0xc2a8c70918bd6ed5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1148)
    (fun v ↦ evenKernel.profStage1 v 1148) 1148)

/-- At `β = 1148π/3612`, the stored values `evNode1148` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1148_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1148)
      (fun v ↦ evenKernel.profStage1 v 1148) 1148 evNode1148 = true := by
  decide +kernel

/-- The packed values at the node `1149`. -/
def evNode1149 : ℕ := precomputed% 2280 0x3a4b6fad79cb6e57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1149)
    (fun v ↦ evenKernel.profStage1 v 1149) 1149)

/-- At `β = 1149π/3612`, the stored values `evNode1149` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1149_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1149)
      (fun v ↦ evenKernel.profStage1 v 1149) 1149 evNode1149 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
