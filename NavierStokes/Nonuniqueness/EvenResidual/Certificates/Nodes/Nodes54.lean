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
# The even residual pairings at the nodes 1350 to 1374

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

/-- The packed values at the node `1350`. -/
def evNode1350 : ℕ := precomputed% 2280 0x10c4895718870e99
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1350)
    (fun v ↦ evenKernel.profStage1 v 1350) 1350)

/-- At `β = 1350π/3612`, the stored values `evNode1350` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1350_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1350)
      (fun v ↦ evenKernel.profStage1 v 1350) 1350 evNode1350 = true := by
  decide +kernel

/-- The packed values at the node `1351`. -/
def evNode1351 : ℕ := precomputed% 2280 0xf832fe89219e8589
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1351)
    (fun v ↦ evenKernel.profStage1 v 1351) 1351)

/-- At `β = 1351π/3612`, the stored values `evNode1351` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1351_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1351)
      (fun v ↦ evenKernel.profStage1 v 1351) 1351 evNode1351 = true := by
  decide +kernel

/-- The packed values at the node `1352`. -/
def evNode1352 : ℕ := precomputed% 2280 0xcf3a7ef14708bb90
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1352)
    (fun v ↦ evenKernel.profStage1 v 1352) 1352)

/-- At `β = 1352π/3612`, the stored values `evNode1352` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1352_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1352)
      (fun v ↦ evenKernel.profStage1 v 1352) 1352 evNode1352 = true := by
  decide +kernel

/-- The packed values at the node `1353`. -/
def evNode1353 : ℕ := precomputed% 2280 0x0de0846413779cc4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1353)
    (fun v ↦ evenKernel.profStage1 v 1353) 1353)

/-- At `β = 1353π/3612`, the stored values `evNode1353` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1353_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1353)
      (fun v ↦ evenKernel.profStage1 v 1353) 1353 evNode1353 = true := by
  decide +kernel

/-- The packed values at the node `1354`. -/
def evNode1354 : ℕ := precomputed% 2280 0xc0f4212eabcf95d5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1354)
    (fun v ↦ evenKernel.profStage1 v 1354) 1354)

/-- At `β = 1354π/3612`, the stored values `evNode1354` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1354_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1354)
      (fun v ↦ evenKernel.profStage1 v 1354) 1354 evNode1354 = true := by
  decide +kernel

/-- The packed values at the node `1355`. -/
def evNode1355 : ℕ := precomputed% 2280 0x507fdfcf0d1d5fd6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1355)
    (fun v ↦ evenKernel.profStage1 v 1355) 1355)

/-- At `β = 1355π/3612`, the stored values `evNode1355` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1355_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1355)
      (fun v ↦ evenKernel.profStage1 v 1355) 1355 evNode1355 = true := by
  decide +kernel

/-- The packed values at the node `1356`. -/
def evNode1356 : ℕ := precomputed% 2280 0x42b4f039fdae43b7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1356)
    (fun v ↦ evenKernel.profStage1 v 1356) 1356)

/-- At `β = 1356π/3612`, the stored values `evNode1356` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1356_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1356)
      (fun v ↦ evenKernel.profStage1 v 1356) 1356 evNode1356 = true := by
  decide +kernel

/-- The packed values at the node `1357`. -/
def evNode1357 : ℕ := precomputed% 2280 0xddb856a67eb41735
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1357)
    (fun v ↦ evenKernel.profStage1 v 1357) 1357)

/-- At `β = 1357π/3612`, the stored values `evNode1357` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1357_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1357)
      (fun v ↦ evenKernel.profStage1 v 1357) 1357 evNode1357 = true := by
  decide +kernel

/-- The packed values at the node `1358`. -/
def evNode1358 : ℕ := precomputed% 2280 0xe5256cec93e9e7b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1358)
    (fun v ↦ evenKernel.profStage1 v 1358) 1358)

/-- At `β = 1358π/3612`, the stored values `evNode1358` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1358_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1358)
      (fun v ↦ evenKernel.profStage1 v 1358) 1358 evNode1358 = true := by
  decide +kernel

/-- The packed values at the node `1359`. -/
def evNode1359 : ℕ := precomputed% 2280 0x54d973d5dd4acbb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1359)
    (fun v ↦ evenKernel.profStage1 v 1359) 1359)

/-- At `β = 1359π/3612`, the stored values `evNode1359` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1359_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1359)
      (fun v ↦ evenKernel.profStage1 v 1359) 1359 evNode1359 = true := by
  decide +kernel

/-- The packed values at the node `1360`. -/
def evNode1360 : ℕ := precomputed% 2280 0xec9cef7f6e125a46
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1360)
    (fun v ↦ evenKernel.profStage1 v 1360) 1360)

/-- At `β = 1360π/3612`, the stored values `evNode1360` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1360_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1360)
      (fun v ↦ evenKernel.profStage1 v 1360) 1360 evNode1360 = true := by
  decide +kernel

/-- The packed values at the node `1361`. -/
def evNode1361 : ℕ := precomputed% 2280 0x5f18927e61a982c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1361)
    (fun v ↦ evenKernel.profStage1 v 1361) 1361)

/-- At `β = 1361π/3612`, the stored values `evNode1361` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1361_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1361)
      (fun v ↦ evenKernel.profStage1 v 1361) 1361 evNode1361 = true := by
  decide +kernel

/-- The packed values at the node `1362`. -/
def evNode1362 : ℕ := precomputed% 2280 0xad6ec1946acfac0c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1362)
    (fun v ↦ evenKernel.profStage1 v 1362) 1362)

/-- At `β = 1362π/3612`, the stored values `evNode1362` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1362_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1362)
      (fun v ↦ evenKernel.profStage1 v 1362) 1362 evNode1362 = true := by
  decide +kernel

/-- The packed values at the node `1363`. -/
def evNode1363 : ℕ := precomputed% 2280 0xe57a93bc96d9501c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1363)
    (fun v ↦ evenKernel.profStage1 v 1363) 1363)

/-- At `β = 1363π/3612`, the stored values `evNode1363` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1363_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1363)
      (fun v ↦ evenKernel.profStage1 v 1363) 1363 evNode1363 = true := by
  decide +kernel

/-- The packed values at the node `1364`. -/
def evNode1364 : ℕ := precomputed% 2280 0x69c29413e892cd5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1364)
    (fun v ↦ evenKernel.profStage1 v 1364) 1364)

/-- At `β = 1364π/3612`, the stored values `evNode1364` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1364_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1364)
      (fun v ↦ evenKernel.profStage1 v 1364) 1364 evNode1364 = true := by
  decide +kernel

/-- The packed values at the node `1365`. -/
def evNode1365 : ℕ := precomputed% 2280 0x96b15e37f11aecef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1365)
    (fun v ↦ evenKernel.profStage1 v 1365) 1365)

/-- At `β = 1365π/3612`, the stored values `evNode1365` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1365_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1365)
      (fun v ↦ evenKernel.profStage1 v 1365) 1365 evNode1365 = true := by
  decide +kernel

/-- The packed values at the node `1366`. -/
def evNode1366 : ℕ := precomputed% 2280 0x989dce3a142fe138
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1366)
    (fun v ↦ evenKernel.profStage1 v 1366) 1366)

/-- At `β = 1366π/3612`, the stored values `evNode1366` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1366_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1366)
      (fun v ↦ evenKernel.profStage1 v 1366) 1366 evNode1366 = true := by
  decide +kernel

/-- The packed values at the node `1367`. -/
def evNode1367 : ℕ := precomputed% 2280 0xac12ff0960c48054
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1367)
    (fun v ↦ evenKernel.profStage1 v 1367) 1367)

/-- At `β = 1367π/3612`, the stored values `evNode1367` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1367_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1367)
      (fun v ↦ evenKernel.profStage1 v 1367) 1367 evNode1367 = true := by
  decide +kernel

/-- The packed values at the node `1368`. -/
def evNode1368 : ℕ := precomputed% 2280 0xf4f63afee81cce59
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1368)
    (fun v ↦ evenKernel.profStage1 v 1368) 1368)

/-- At `β = 1368π/3612`, the stored values `evNode1368` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1368_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1368)
      (fun v ↦ evenKernel.profStage1 v 1368) 1368 evNode1368 = true := by
  decide +kernel

/-- The packed values at the node `1369`. -/
def evNode1369 : ℕ := precomputed% 2280 0x12fd53331ff10be3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1369)
    (fun v ↦ evenKernel.profStage1 v 1369) 1369)

/-- At `β = 1369π/3612`, the stored values `evNode1369` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1369_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1369)
      (fun v ↦ evenKernel.profStage1 v 1369) 1369 evNode1369 = true := by
  decide +kernel

/-- The packed values at the node `1370`. -/
def evNode1370 : ℕ := precomputed% 2280 0x14c170ffa301a64c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1370)
    (fun v ↦ evenKernel.profStage1 v 1370) 1370)

/-- At `β = 1370π/3612`, the stored values `evNode1370` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1370_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1370)
      (fun v ↦ evenKernel.profStage1 v 1370) 1370 evNode1370 = true := by
  decide +kernel

/-- The packed values at the node `1371`. -/
def evNode1371 : ℕ := precomputed% 2280 0xaf14e07b45dc9d91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1371)
    (fun v ↦ evenKernel.profStage1 v 1371) 1371)

/-- At `β = 1371π/3612`, the stored values `evNode1371` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1371_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1371)
      (fun v ↦ evenKernel.profStage1 v 1371) 1371 evNode1371 = true := by
  decide +kernel

/-- The packed values at the node `1372`. -/
def evNode1372 : ℕ := precomputed% 2280 0x647f56f772470d3e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1372)
    (fun v ↦ evenKernel.profStage1 v 1372) 1372)

/-- At `β = 1372π/3612`, the stored values `evNode1372` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1372_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1372)
      (fun v ↦ evenKernel.profStage1 v 1372) 1372 evNode1372 = true := by
  decide +kernel

/-- The packed values at the node `1373`. -/
def evNode1373 : ℕ := precomputed% 2280 0xaf8c26e43114ed2b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1373)
    (fun v ↦ evenKernel.profStage1 v 1373) 1373)

/-- At `β = 1373π/3612`, the stored values `evNode1373` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1373_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1373)
      (fun v ↦ evenKernel.profStage1 v 1373) 1373 evNode1373 = true := by
  decide +kernel

/-- The packed values at the node `1374`. -/
def evNode1374 : ℕ := precomputed% 2280 0xc14900a45172d0f5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1374)
    (fun v ↦ evenKernel.profStage1 v 1374) 1374)

/-- At `β = 1374π/3612`, the stored values `evNode1374` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1374_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1374)
      (fun v ↦ evenKernel.profStage1 v 1374) 1374 evNode1374 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
