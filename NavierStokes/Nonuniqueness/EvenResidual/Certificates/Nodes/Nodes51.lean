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
# The even residual pairings at the nodes 1275 to 1299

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

/-- The packed values at the node `1275`. -/
def evNode1275 : ℕ := precomputed% 2280 0x58387f366f51fa75
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1275)
    (fun v ↦ evenKernel.profStage1 v 1275) 1275)

/-- At `β = 1275π/3612`, the stored values `evNode1275` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1275_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1275)
      (fun v ↦ evenKernel.profStage1 v 1275) 1275 evNode1275 = true := by
  decide +kernel

/-- The packed values at the node `1276`. -/
def evNode1276 : ℕ := precomputed% 2280 0x2b38237854df88c0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1276)
    (fun v ↦ evenKernel.profStage1 v 1276) 1276)

/-- At `β = 1276π/3612`, the stored values `evNode1276` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1276_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1276)
      (fun v ↦ evenKernel.profStage1 v 1276) 1276 evNode1276 = true := by
  decide +kernel

/-- The packed values at the node `1277`. -/
def evNode1277 : ℕ := precomputed% 2280 0x7b3e0421989e0b13
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1277)
    (fun v ↦ evenKernel.profStage1 v 1277) 1277)

/-- At `β = 1277π/3612`, the stored values `evNode1277` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1277_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1277)
      (fun v ↦ evenKernel.profStage1 v 1277) 1277 evNode1277 = true := by
  decide +kernel

/-- The packed values at the node `1278`. -/
def evNode1278 : ℕ := precomputed% 2280 0x0f60f4a1175219fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1278)
    (fun v ↦ evenKernel.profStage1 v 1278) 1278)

/-- At `β = 1278π/3612`, the stored values `evNode1278` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1278_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1278)
      (fun v ↦ evenKernel.profStage1 v 1278) 1278 evNode1278 = true := by
  decide +kernel

/-- The packed values at the node `1279`. -/
def evNode1279 : ℕ := precomputed% 2280 0x9ff3b8bce40fd871
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1279)
    (fun v ↦ evenKernel.profStage1 v 1279) 1279)

/-- At `β = 1279π/3612`, the stored values `evNode1279` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1279_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1279)
      (fun v ↦ evenKernel.profStage1 v 1279) 1279 evNode1279 = true := by
  decide +kernel

/-- The packed values at the node `1280`. -/
def evNode1280 : ℕ := precomputed% 2280 0x0f946f8a6cdc6c22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1280)
    (fun v ↦ evenKernel.profStage1 v 1280) 1280)

/-- At `β = 1280π/3612`, the stored values `evNode1280` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1280_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1280)
      (fun v ↦ evenKernel.profStage1 v 1280) 1280 evNode1280 = true := by
  decide +kernel

/-- The packed values at the node `1281`. -/
def evNode1281 : ℕ := precomputed% 2280 0x4738e70ad5ad1581
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1281)
    (fun v ↦ evenKernel.profStage1 v 1281) 1281)

/-- At `β = 1281π/3612`, the stored values `evNode1281` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1281_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1281)
      (fun v ↦ evenKernel.profStage1 v 1281) 1281 evNode1281 = true := by
  decide +kernel

/-- The packed values at the node `1282`. -/
def evNode1282 : ℕ := precomputed% 2280 0x283496fa2939e125
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1282)
    (fun v ↦ evenKernel.profStage1 v 1282) 1282)

/-- At `β = 1282π/3612`, the stored values `evNode1282` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1282_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1282)
      (fun v ↦ evenKernel.profStage1 v 1282) 1282 evNode1282 = true := by
  decide +kernel

/-- The packed values at the node `1283`. -/
def evNode1283 : ℕ := precomputed% 2280 0x2419510feadf541a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1283)
    (fun v ↦ evenKernel.profStage1 v 1283) 1283)

/-- At `β = 1283π/3612`, the stored values `evNode1283` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1283_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1283)
      (fun v ↦ evenKernel.profStage1 v 1283) 1283 evNode1283 = true := by
  decide +kernel

/-- The packed values at the node `1284`. -/
def evNode1284 : ℕ := precomputed% 2280 0x7f69c8a018c32d22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1284)
    (fun v ↦ evenKernel.profStage1 v 1284) 1284)

/-- At `β = 1284π/3612`, the stored values `evNode1284` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1284_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1284)
      (fun v ↦ evenKernel.profStage1 v 1284) 1284 evNode1284 = true := by
  decide +kernel

/-- The packed values at the node `1285`. -/
def evNode1285 : ℕ := precomputed% 2280 0xe41cb6cc3753513e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1285)
    (fun v ↦ evenKernel.profStage1 v 1285) 1285)

/-- At `β = 1285π/3612`, the stored values `evNode1285` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1285_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1285)
      (fun v ↦ evenKernel.profStage1 v 1285) 1285 evNode1285 = true := by
  decide +kernel

/-- The packed values at the node `1286`. -/
def evNode1286 : ℕ := precomputed% 2280 0x476e1222cc9bb437
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1286)
    (fun v ↦ evenKernel.profStage1 v 1286) 1286)

/-- At `β = 1286π/3612`, the stored values `evNode1286` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1286_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1286)
      (fun v ↦ evenKernel.profStage1 v 1286) 1286 evNode1286 = true := by
  decide +kernel

/-- The packed values at the node `1287`. -/
def evNode1287 : ℕ := precomputed% 2280 0xa33b05d679a71bc5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1287)
    (fun v ↦ evenKernel.profStage1 v 1287) 1287)

/-- At `β = 1287π/3612`, the stored values `evNode1287` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1287_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1287)
      (fun v ↦ evenKernel.profStage1 v 1287) 1287 evNode1287 = true := by
  decide +kernel

/-- The packed values at the node `1288`. -/
def evNode1288 : ℕ := precomputed% 2280 0xb70293b56646681a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1288)
    (fun v ↦ evenKernel.profStage1 v 1288) 1288)

/-- At `β = 1288π/3612`, the stored values `evNode1288` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1288_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1288)
      (fun v ↦ evenKernel.profStage1 v 1288) 1288 evNode1288 = true := by
  decide +kernel

/-- The packed values at the node `1289`. -/
def evNode1289 : ℕ := precomputed% 2280 0x2c141c411588a0e7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1289)
    (fun v ↦ evenKernel.profStage1 v 1289) 1289)

/-- At `β = 1289π/3612`, the stored values `evNode1289` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1289_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1289)
      (fun v ↦ evenKernel.profStage1 v 1289) 1289 evNode1289 = true := by
  decide +kernel

/-- The packed values at the node `1290`. -/
def evNode1290 : ℕ := precomputed% 2280 0xd282eec7cf4df35a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1290)
    (fun v ↦ evenKernel.profStage1 v 1290) 1290)

/-- At `β = 1290π/3612`, the stored values `evNode1290` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1290_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1290)
      (fun v ↦ evenKernel.profStage1 v 1290) 1290 evNode1290 = true := by
  decide +kernel

/-- The packed values at the node `1291`. -/
def evNode1291 : ℕ := precomputed% 2280 0x9db23122679a673c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1291)
    (fun v ↦ evenKernel.profStage1 v 1291) 1291)

/-- At `β = 1291π/3612`, the stored values `evNode1291` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1291_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1291)
      (fun v ↦ evenKernel.profStage1 v 1291) 1291 evNode1291 = true := by
  decide +kernel

/-- The packed values at the node `1292`. -/
def evNode1292 : ℕ := precomputed% 2280 0xa64e773dbeb454bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1292)
    (fun v ↦ evenKernel.profStage1 v 1292) 1292)

/-- At `β = 1292π/3612`, the stored values `evNode1292` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1292_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1292)
      (fun v ↦ evenKernel.profStage1 v 1292) 1292 evNode1292 = true := by
  decide +kernel

/-- The packed values at the node `1293`. -/
def evNode1293 : ℕ := precomputed% 2280 0x70f551ad22bf4e01
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1293)
    (fun v ↦ evenKernel.profStage1 v 1293) 1293)

/-- At `β = 1293π/3612`, the stored values `evNode1293` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1293_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1293)
      (fun v ↦ evenKernel.profStage1 v 1293) 1293 evNode1293 = true := by
  decide +kernel

/-- The packed values at the node `1294`. -/
def evNode1294 : ℕ := precomputed% 2280 0x8dd59db49b4cf360
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1294)
    (fun v ↦ evenKernel.profStage1 v 1294) 1294)

/-- At `β = 1294π/3612`, the stored values `evNode1294` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1294_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1294)
      (fun v ↦ evenKernel.profStage1 v 1294) 1294 evNode1294 = true := by
  decide +kernel

/-- The packed values at the node `1295`. -/
def evNode1295 : ℕ := precomputed% 2280 0xa4d331ca005f1c60
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1295)
    (fun v ↦ evenKernel.profStage1 v 1295) 1295)

/-- At `β = 1295π/3612`, the stored values `evNode1295` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1295_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1295)
      (fun v ↦ evenKernel.profStage1 v 1295) 1295 evNode1295 = true := by
  decide +kernel

/-- The packed values at the node `1296`. -/
def evNode1296 : ℕ := precomputed% 2280 0x08e0c2f5c0ec54b1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1296)
    (fun v ↦ evenKernel.profStage1 v 1296) 1296)

/-- At `β = 1296π/3612`, the stored values `evNode1296` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1296_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1296)
      (fun v ↦ evenKernel.profStage1 v 1296) 1296 evNode1296 = true := by
  decide +kernel

/-- The packed values at the node `1297`. -/
def evNode1297 : ℕ := precomputed% 2280 0xd094562f17c64172
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1297)
    (fun v ↦ evenKernel.profStage1 v 1297) 1297)

/-- At `β = 1297π/3612`, the stored values `evNode1297` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1297_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1297)
      (fun v ↦ evenKernel.profStage1 v 1297) 1297 evNode1297 = true := by
  decide +kernel

/-- The packed values at the node `1298`. -/
def evNode1298 : ℕ := precomputed% 2280 0x2261875fab7eb028
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1298)
    (fun v ↦ evenKernel.profStage1 v 1298) 1298)

/-- At `β = 1298π/3612`, the stored values `evNode1298` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1298_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1298)
      (fun v ↦ evenKernel.profStage1 v 1298) 1298 evNode1298 = true := by
  decide +kernel

/-- The packed values at the node `1299`. -/
def evNode1299 : ℕ := precomputed% 2280 0x51c185e18bcf63d4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1299)
    (fun v ↦ evenKernel.profStage1 v 1299) 1299)

/-- At `β = 1299π/3612`, the stored values `evNode1299` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1299_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1299)
      (fun v ↦ evenKernel.profStage1 v 1299) 1299 evNode1299 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
