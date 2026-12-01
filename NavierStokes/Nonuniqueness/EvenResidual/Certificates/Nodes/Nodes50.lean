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
# The even residual pairings at the nodes 1250 to 1274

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

/-- The packed values at the node `1250`. -/
def evNode1250 : ℕ := precomputed% 2280 0x28f2d7828178c0ac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1250)
    (fun v ↦ evenKernel.profStage1 v 1250) 1250)

/-- At `β = 1250π/3612`, the stored values `evNode1250` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1250_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1250)
      (fun v ↦ evenKernel.profStage1 v 1250) 1250 evNode1250 = true := by
  decide +kernel

/-- The packed values at the node `1251`. -/
def evNode1251 : ℕ := precomputed% 2280 0xc340a8dcb0d62a0a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1251)
    (fun v ↦ evenKernel.profStage1 v 1251) 1251)

/-- At `β = 1251π/3612`, the stored values `evNode1251` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1251_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1251)
      (fun v ↦ evenKernel.profStage1 v 1251) 1251 evNode1251 = true := by
  decide +kernel

/-- The packed values at the node `1252`. -/
def evNode1252 : ℕ := precomputed% 2280 0xee57120e721b60ef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1252)
    (fun v ↦ evenKernel.profStage1 v 1252) 1252)

/-- At `β = 1252π/3612`, the stored values `evNode1252` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1252_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1252)
      (fun v ↦ evenKernel.profStage1 v 1252) 1252 evNode1252 = true := by
  decide +kernel

/-- The packed values at the node `1253`. -/
def evNode1253 : ℕ := precomputed% 2280 0xa873ac2c88bd84e3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1253)
    (fun v ↦ evenKernel.profStage1 v 1253) 1253)

/-- At `β = 1253π/3612`, the stored values `evNode1253` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1253_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1253)
      (fun v ↦ evenKernel.profStage1 v 1253) 1253 evNode1253 = true := by
  decide +kernel

/-- The packed values at the node `1254`. -/
def evNode1254 : ℕ := precomputed% 2280 0xb28be4205b6f382c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1254)
    (fun v ↦ evenKernel.profStage1 v 1254) 1254)

/-- At `β = 1254π/3612`, the stored values `evNode1254` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1254_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1254)
      (fun v ↦ evenKernel.profStage1 v 1254) 1254 evNode1254 = true := by
  decide +kernel

/-- The packed values at the node `1255`. -/
def evNode1255 : ℕ := precomputed% 2280 0x4f908f7d96f446c8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1255)
    (fun v ↦ evenKernel.profStage1 v 1255) 1255)

/-- At `β = 1255π/3612`, the stored values `evNode1255` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1255_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1255)
      (fun v ↦ evenKernel.profStage1 v 1255) 1255 evNode1255 = true := by
  decide +kernel

/-- The packed values at the node `1256`. -/
def evNode1256 : ℕ := precomputed% 2280 0x9d7ff7691e3845a4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1256)
    (fun v ↦ evenKernel.profStage1 v 1256) 1256)

/-- At `β = 1256π/3612`, the stored values `evNode1256` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1256_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1256)
      (fun v ↦ evenKernel.profStage1 v 1256) 1256 evNode1256 = true := by
  decide +kernel

/-- The packed values at the node `1257`. -/
def evNode1257 : ℕ := precomputed% 2280 0xa42ff6a75345921a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1257)
    (fun v ↦ evenKernel.profStage1 v 1257) 1257)

/-- At `β = 1257π/3612`, the stored values `evNode1257` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1257_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1257)
      (fun v ↦ evenKernel.profStage1 v 1257) 1257 evNode1257 = true := by
  decide +kernel

/-- The packed values at the node `1258`. -/
def evNode1258 : ℕ := precomputed% 2280 0xaf446fc5aaf454bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1258)
    (fun v ↦ evenKernel.profStage1 v 1258) 1258)

/-- At `β = 1258π/3612`, the stored values `evNode1258` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1258_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1258)
      (fun v ↦ evenKernel.profStage1 v 1258) 1258 evNode1258 = true := by
  decide +kernel

/-- The packed values at the node `1259`. -/
def evNode1259 : ℕ := precomputed% 2280 0x5de8e2bb0918ce5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1259)
    (fun v ↦ evenKernel.profStage1 v 1259) 1259)

/-- At `β = 1259π/3612`, the stored values `evNode1259` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1259_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1259)
      (fun v ↦ evenKernel.profStage1 v 1259) 1259 evNode1259 = true := by
  decide +kernel

/-- The packed values at the node `1260`. -/
def evNode1260 : ℕ := precomputed% 2280 0x4e65ab36cef5e31f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1260)
    (fun v ↦ evenKernel.profStage1 v 1260) 1260)

/-- At `β = 1260π/3612`, the stored values `evNode1260` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1260_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1260)
      (fun v ↦ evenKernel.profStage1 v 1260) 1260 evNode1260 = true := by
  decide +kernel

/-- The packed values at the node `1261`. -/
def evNode1261 : ℕ := precomputed% 2280 0xa05eaa47c41edad7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1261)
    (fun v ↦ evenKernel.profStage1 v 1261) 1261)

/-- At `β = 1261π/3612`, the stored values `evNode1261` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1261_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1261)
      (fun v ↦ evenKernel.profStage1 v 1261) 1261 evNode1261 = true := by
  decide +kernel

/-- The packed values at the node `1262`. -/
def evNode1262 : ℕ := precomputed% 2280 0xe429926b601d9525
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1262)
    (fun v ↦ evenKernel.profStage1 v 1262) 1262)

/-- At `β = 1262π/3612`, the stored values `evNode1262` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1262_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1262)
      (fun v ↦ evenKernel.profStage1 v 1262) 1262 evNode1262 = true := by
  decide +kernel

/-- The packed values at the node `1263`. -/
def evNode1263 : ℕ := precomputed% 2280 0x89f437c0f8db35dc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1263)
    (fun v ↦ evenKernel.profStage1 v 1263) 1263)

/-- At `β = 1263π/3612`, the stored values `evNode1263` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1263_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1263)
      (fun v ↦ evenKernel.profStage1 v 1263) 1263 evNode1263 = true := by
  decide +kernel

/-- The packed values at the node `1264`. -/
def evNode1264 : ℕ := precomputed% 2280 0xe1ad5088704d87fa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1264)
    (fun v ↦ evenKernel.profStage1 v 1264) 1264)

/-- At `β = 1264π/3612`, the stored values `evNode1264` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1264_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1264)
      (fun v ↦ evenKernel.profStage1 v 1264) 1264 evNode1264 = true := by
  decide +kernel

/-- The packed values at the node `1265`. -/
def evNode1265 : ℕ := precomputed% 2280 0x4019b84b5e11f086
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1265)
    (fun v ↦ evenKernel.profStage1 v 1265) 1265)

/-- At `β = 1265π/3612`, the stored values `evNode1265` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1265_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1265)
      (fun v ↦ evenKernel.profStage1 v 1265) 1265 evNode1265 = true := by
  decide +kernel

/-- The packed values at the node `1266`. -/
def evNode1266 : ℕ := precomputed% 2280 0x05d0735862f91918
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1266)
    (fun v ↦ evenKernel.profStage1 v 1266) 1266)

/-- At `β = 1266π/3612`, the stored values `evNode1266` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1266_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1266)
      (fun v ↦ evenKernel.profStage1 v 1266) 1266 evNode1266 = true := by
  decide +kernel

/-- The packed values at the node `1267`. -/
def evNode1267 : ℕ := precomputed% 2280 0xf1ca3d2f70843b22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1267)
    (fun v ↦ evenKernel.profStage1 v 1267) 1267)

/-- At `β = 1267π/3612`, the stored values `evNode1267` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1267_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1267)
      (fun v ↦ evenKernel.profStage1 v 1267) 1267 evNode1267 = true := by
  decide +kernel

/-- The packed values at the node `1268`. -/
def evNode1268 : ℕ := precomputed% 2280 0x64d7657efd53634c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1268)
    (fun v ↦ evenKernel.profStage1 v 1268) 1268)

/-- At `β = 1268π/3612`, the stored values `evNode1268` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1268_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1268)
      (fun v ↦ evenKernel.profStage1 v 1268) 1268 evNode1268 = true := by
  decide +kernel

/-- The packed values at the node `1269`. -/
def evNode1269 : ℕ := precomputed% 2280 0x24e4f669b4165e7e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1269)
    (fun v ↦ evenKernel.profStage1 v 1269) 1269)

/-- At `β = 1269π/3612`, the stored values `evNode1269` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1269_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1269)
      (fun v ↦ evenKernel.profStage1 v 1269) 1269 evNode1269 = true := by
  decide +kernel

/-- The packed values at the node `1270`. -/
def evNode1270 : ℕ := precomputed% 2280 0xebc79861a93c5c78
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1270)
    (fun v ↦ evenKernel.profStage1 v 1270) 1270)

/-- At `β = 1270π/3612`, the stored values `evNode1270` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1270_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1270)
      (fun v ↦ evenKernel.profStage1 v 1270) 1270 evNode1270 = true := by
  decide +kernel

/-- The packed values at the node `1271`. -/
def evNode1271 : ℕ := precomputed% 2280 0x2ce90c3949d39c15
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1271)
    (fun v ↦ evenKernel.profStage1 v 1271) 1271)

/-- At `β = 1271π/3612`, the stored values `evNode1271` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1271_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1271)
      (fun v ↦ evenKernel.profStage1 v 1271) 1271 evNode1271 = true := by
  decide +kernel

/-- The packed values at the node `1272`. -/
def evNode1272 : ℕ := precomputed% 2280 0x4c9a0314a3aa5281
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1272)
    (fun v ↦ evenKernel.profStage1 v 1272) 1272)

/-- At `β = 1272π/3612`, the stored values `evNode1272` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1272_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1272)
      (fun v ↦ evenKernel.profStage1 v 1272) 1272 evNode1272 = true := by
  decide +kernel

/-- The packed values at the node `1273`. -/
def evNode1273 : ℕ := precomputed% 2280 0xc8e841fb8bc93cac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1273)
    (fun v ↦ evenKernel.profStage1 v 1273) 1273)

/-- At `β = 1273π/3612`, the stored values `evNode1273` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1273_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1273)
      (fun v ↦ evenKernel.profStage1 v 1273) 1273 evNode1273 = true := by
  decide +kernel

/-- The packed values at the node `1274`. -/
def evNode1274 : ℕ := precomputed% 2280 0x3fc22e01a133d306
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1274)
    (fun v ↦ evenKernel.profStage1 v 1274) 1274)

/-- At `β = 1274π/3612`, the stored values `evNode1274` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1274_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1274)
      (fun v ↦ evenKernel.profStage1 v 1274) 1274 evNode1274 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
