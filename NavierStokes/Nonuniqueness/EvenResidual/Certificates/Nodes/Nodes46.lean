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
# The even residual pairings at the nodes 1150 to 1174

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

/-- The packed values at the node `1150`. -/
def evNode1150 : ℕ := precomputed% 2280 0x528419aa6739bdbf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1150)
    (fun v ↦ evenKernel.profStage1 v 1150) 1150)

/-- At `β = 1150π/3612`, the stored values `evNode1150` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1150_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1150)
      (fun v ↦ evenKernel.profStage1 v 1150) 1150 evNode1150 = true := by
  decide +kernel

/-- The packed values at the node `1151`. -/
def evNode1151 : ℕ := precomputed% 2280 0xd486dfa509edc9d4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1151)
    (fun v ↦ evenKernel.profStage1 v 1151) 1151)

/-- At `β = 1151π/3612`, the stored values `evNode1151` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1151_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1151)
      (fun v ↦ evenKernel.profStage1 v 1151) 1151 evNode1151 = true := by
  decide +kernel

/-- The packed values at the node `1152`. -/
def evNode1152 : ℕ := precomputed% 2280 0x088edc48bee15241
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1152)
    (fun v ↦ evenKernel.profStage1 v 1152) 1152)

/-- At `β = 1152π/3612`, the stored values `evNode1152` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1152_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1152)
      (fun v ↦ evenKernel.profStage1 v 1152) 1152 evNode1152 = true := by
  decide +kernel

/-- The packed values at the node `1153`. -/
def evNode1153 : ℕ := precomputed% 2280 0xa6784abf04d54275
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1153)
    (fun v ↦ evenKernel.profStage1 v 1153) 1153)

/-- At `β = 1153π/3612`, the stored values `evNode1153` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1153_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1153)
      (fun v ↦ evenKernel.profStage1 v 1153) 1153 evNode1153 = true := by
  decide +kernel

/-- The packed values at the node `1154`. -/
def evNode1154 : ℕ := precomputed% 2280 0xdf22427cbaf58a8e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1154)
    (fun v ↦ evenKernel.profStage1 v 1154) 1154)

/-- At `β = 1154π/3612`, the stored values `evNode1154` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1154_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1154)
      (fun v ↦ evenKernel.profStage1 v 1154) 1154 evNode1154 = true := by
  decide +kernel

/-- The packed values at the node `1155`. -/
def evNode1155 : ℕ := precomputed% 2280 0x5b5566c504185e09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1155)
    (fun v ↦ evenKernel.profStage1 v 1155) 1155)

/-- At `β = 1155π/3612`, the stored values `evNode1155` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1155_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1155)
      (fun v ↦ evenKernel.profStage1 v 1155) 1155 evNode1155 = true := by
  decide +kernel

/-- The packed values at the node `1156`. -/
def evNode1156 : ℕ := precomputed% 2280 0x9c0de440c8e23786
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1156)
    (fun v ↦ evenKernel.profStage1 v 1156) 1156)

/-- At `β = 1156π/3612`, the stored values `evNode1156` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1156_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1156)
      (fun v ↦ evenKernel.profStage1 v 1156) 1156 evNode1156 = true := by
  decide +kernel

/-- The packed values at the node `1157`. -/
def evNode1157 : ℕ := precomputed% 2280 0x383c6d7a37380f2a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1157)
    (fun v ↦ evenKernel.profStage1 v 1157) 1157)

/-- At `β = 1157π/3612`, the stored values `evNode1157` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1157_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1157)
      (fun v ↦ evenKernel.profStage1 v 1157) 1157 evNode1157 = true := by
  decide +kernel

/-- The packed values at the node `1158`. -/
def evNode1158 : ℕ := precomputed% 2280 0x389d81e3422651ba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1158)
    (fun v ↦ evenKernel.profStage1 v 1158) 1158)

/-- At `β = 1158π/3612`, the stored values `evNode1158` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1158_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1158)
      (fun v ↦ evenKernel.profStage1 v 1158) 1158 evNode1158 = true := by
  decide +kernel

/-- The packed values at the node `1159`. -/
def evNode1159 : ℕ := precomputed% 2280 0x1f7941518708054d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1159)
    (fun v ↦ evenKernel.profStage1 v 1159) 1159)

/-- At `β = 1159π/3612`, the stored values `evNode1159` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1159_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1159)
      (fun v ↦ evenKernel.profStage1 v 1159) 1159 evNode1159 = true := by
  decide +kernel

/-- The packed values at the node `1160`. -/
def evNode1160 : ℕ := precomputed% 2280 0xf886bd0e3d36aba6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1160)
    (fun v ↦ evenKernel.profStage1 v 1160) 1160)

/-- At `β = 1160π/3612`, the stored values `evNode1160` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1160_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1160)
      (fun v ↦ evenKernel.profStage1 v 1160) 1160 evNode1160 = true := by
  decide +kernel

/-- The packed values at the node `1161`. -/
def evNode1161 : ℕ := precomputed% 2280 0xc7c2329145bfa7f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1161)
    (fun v ↦ evenKernel.profStage1 v 1161) 1161)

/-- At `β = 1161π/3612`, the stored values `evNode1161` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1161_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1161)
      (fun v ↦ evenKernel.profStage1 v 1161) 1161 evNode1161 = true := by
  decide +kernel

/-- The packed values at the node `1162`. -/
def evNode1162 : ℕ := precomputed% 2280 0xef08ca8b56d9af57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1162)
    (fun v ↦ evenKernel.profStage1 v 1162) 1162)

/-- At `β = 1162π/3612`, the stored values `evNode1162` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1162_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1162)
      (fun v ↦ evenKernel.profStage1 v 1162) 1162 evNode1162 = true := by
  decide +kernel

/-- The packed values at the node `1163`. -/
def evNode1163 : ℕ := precomputed% 2280 0xa30b81709cca3c91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1163)
    (fun v ↦ evenKernel.profStage1 v 1163) 1163)

/-- At `β = 1163π/3612`, the stored values `evNode1163` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1163_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1163)
      (fun v ↦ evenKernel.profStage1 v 1163) 1163 evNode1163 = true := by
  decide +kernel

/-- The packed values at the node `1164`. -/
def evNode1164 : ℕ := precomputed% 2280 0x6315b3deeaf42488
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1164)
    (fun v ↦ evenKernel.profStage1 v 1164) 1164)

/-- At `β = 1164π/3612`, the stored values `evNode1164` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1164_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1164)
      (fun v ↦ evenKernel.profStage1 v 1164) 1164 evNode1164 = true := by
  decide +kernel

/-- The packed values at the node `1165`. -/
def evNode1165 : ℕ := precomputed% 2280 0x3f0170751be63959
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1165)
    (fun v ↦ evenKernel.profStage1 v 1165) 1165)

/-- At `β = 1165π/3612`, the stored values `evNode1165` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1165_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1165)
      (fun v ↦ evenKernel.profStage1 v 1165) 1165 evNode1165 = true := by
  decide +kernel

/-- The packed values at the node `1166`. -/
def evNode1166 : ℕ := precomputed% 2280 0x719b6d64642ed81c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1166)
    (fun v ↦ evenKernel.profStage1 v 1166) 1166)

/-- At `β = 1166π/3612`, the stored values `evNode1166` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1166_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1166)
      (fun v ↦ evenKernel.profStage1 v 1166) 1166 evNode1166 = true := by
  decide +kernel

/-- The packed values at the node `1167`. -/
def evNode1167 : ℕ := precomputed% 2280 0x9f959b80877e8874
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1167)
    (fun v ↦ evenKernel.profStage1 v 1167) 1167)

/-- At `β = 1167π/3612`, the stored values `evNode1167` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1167_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1167)
      (fun v ↦ evenKernel.profStage1 v 1167) 1167 evNode1167 = true := by
  decide +kernel

/-- The packed values at the node `1168`. -/
def evNode1168 : ℕ := precomputed% 2280 0x128ed1617c946d66
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1168)
    (fun v ↦ evenKernel.profStage1 v 1168) 1168)

/-- At `β = 1168π/3612`, the stored values `evNode1168` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1168_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1168)
      (fun v ↦ evenKernel.profStage1 v 1168) 1168 evNode1168 = true := by
  decide +kernel

/-- The packed values at the node `1169`. -/
def evNode1169 : ℕ := precomputed% 2280 0x9645a41e18e8a984
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1169)
    (fun v ↦ evenKernel.profStage1 v 1169) 1169)

/-- At `β = 1169π/3612`, the stored values `evNode1169` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1169_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1169)
      (fun v ↦ evenKernel.profStage1 v 1169) 1169 evNode1169 = true := by
  decide +kernel

/-- The packed values at the node `1170`. -/
def evNode1170 : ℕ := precomputed% 2280 0x618125e11048abb7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1170)
    (fun v ↦ evenKernel.profStage1 v 1170) 1170)

/-- At `β = 1170π/3612`, the stored values `evNode1170` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1170_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1170)
      (fun v ↦ evenKernel.profStage1 v 1170) 1170 evNode1170 = true := by
  decide +kernel

/-- The packed values at the node `1171`. -/
def evNode1171 : ℕ := precomputed% 2280 0x5ba976fc55da8065
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1171)
    (fun v ↦ evenKernel.profStage1 v 1171) 1171)

/-- At `β = 1171π/3612`, the stored values `evNode1171` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1171_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1171)
      (fun v ↦ evenKernel.profStage1 v 1171) 1171 evNode1171 = true := by
  decide +kernel

/-- The packed values at the node `1172`. -/
def evNode1172 : ℕ := precomputed% 2280 0xda39239ddb54ea37
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1172)
    (fun v ↦ evenKernel.profStage1 v 1172) 1172)

/-- At `β = 1172π/3612`, the stored values `evNode1172` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1172_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1172)
      (fun v ↦ evenKernel.profStage1 v 1172) 1172 evNode1172 = true := by
  decide +kernel

/-- The packed values at the node `1173`. -/
def evNode1173 : ℕ := precomputed% 2280 0x00052dd7bb1dfa73
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1173)
    (fun v ↦ evenKernel.profStage1 v 1173) 1173)

/-- At `β = 1173π/3612`, the stored values `evNode1173` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1173_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1173)
      (fun v ↦ evenKernel.profStage1 v 1173) 1173 evNode1173 = true := by
  decide +kernel

/-- The packed values at the node `1174`. -/
def evNode1174 : ℕ := precomputed% 2280 0xeb67629d59f57a54
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1174)
    (fun v ↦ evenKernel.profStage1 v 1174) 1174)

/-- At `β = 1174π/3612`, the stored values `evNode1174` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1174_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1174)
      (fun v ↦ evenKernel.profStage1 v 1174) 1174 evNode1174 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
