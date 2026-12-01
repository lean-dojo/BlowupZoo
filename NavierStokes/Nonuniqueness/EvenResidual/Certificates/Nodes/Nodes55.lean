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
# The even residual pairings at the nodes 1375 to 1399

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

/-- The packed values at the node `1375`. -/
def evNode1375 : ℕ := precomputed% 2280 0xc6f75e83d7caa095
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1375)
    (fun v ↦ evenKernel.profStage1 v 1375) 1375)

/-- At `β = 1375π/3612`, the stored values `evNode1375` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1375_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1375)
      (fun v ↦ evenKernel.profStage1 v 1375) 1375 evNode1375 = true := by
  decide +kernel

/-- The packed values at the node `1376`. -/
def evNode1376 : ℕ := precomputed% 2280 0x593936a5c93b32f9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1376)
    (fun v ↦ evenKernel.profStage1 v 1376) 1376)

/-- At `β = 1376π/3612`, the stored values `evNode1376` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1376_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1376)
      (fun v ↦ evenKernel.profStage1 v 1376) 1376 evNode1376 = true := by
  decide +kernel

/-- The packed values at the node `1377`. -/
def evNode1377 : ℕ := precomputed% 2280 0x6acdecb943c93250
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1377)
    (fun v ↦ evenKernel.profStage1 v 1377) 1377)

/-- At `β = 1377π/3612`, the stored values `evNode1377` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1377_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1377)
      (fun v ↦ evenKernel.profStage1 v 1377) 1377 evNode1377 = true := by
  decide +kernel

/-- The packed values at the node `1378`. -/
def evNode1378 : ℕ := precomputed% 2280 0xd425a10fe9ad474d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1378)
    (fun v ↦ evenKernel.profStage1 v 1378) 1378)

/-- At `β = 1378π/3612`, the stored values `evNode1378` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1378_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1378)
      (fun v ↦ evenKernel.profStage1 v 1378) 1378 evNode1378 = true := by
  decide +kernel

/-- The packed values at the node `1379`. -/
def evNode1379 : ℕ := precomputed% 2280 0x67ab1ff4818712bd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1379)
    (fun v ↦ evenKernel.profStage1 v 1379) 1379)

/-- At `β = 1379π/3612`, the stored values `evNode1379` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1379_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1379)
      (fun v ↦ evenKernel.profStage1 v 1379) 1379 evNode1379 = true := by
  decide +kernel

/-- The packed values at the node `1380`. -/
def evNode1380 : ℕ := precomputed% 2280 0xa044116c1a534063
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1380)
    (fun v ↦ evenKernel.profStage1 v 1380) 1380)

/-- At `β = 1380π/3612`, the stored values `evNode1380` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1380_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1380)
      (fun v ↦ evenKernel.profStage1 v 1380) 1380 evNode1380 = true := by
  decide +kernel

/-- The packed values at the node `1381`. -/
def evNode1381 : ℕ := precomputed% 2280 0xacf85206f0e7d6dd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1381)
    (fun v ↦ evenKernel.profStage1 v 1381) 1381)

/-- At `β = 1381π/3612`, the stored values `evNode1381` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1381_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1381)
      (fun v ↦ evenKernel.profStage1 v 1381) 1381 evNode1381 = true := by
  decide +kernel

/-- The packed values at the node `1382`. -/
def evNode1382 : ℕ := precomputed% 2280 0x9440035ccb7b38b7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1382)
    (fun v ↦ evenKernel.profStage1 v 1382) 1382)

/-- At `β = 1382π/3612`, the stored values `evNode1382` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1382_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1382)
      (fun v ↦ evenKernel.profStage1 v 1382) 1382 evNode1382 = true := by
  decide +kernel

/-- The packed values at the node `1383`. -/
def evNode1383 : ℕ := precomputed% 2280 0x7ff39ba265158c63
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1383)
    (fun v ↦ evenKernel.profStage1 v 1383) 1383)

/-- At `β = 1383π/3612`, the stored values `evNode1383` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1383_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1383)
      (fun v ↦ evenKernel.profStage1 v 1383) 1383 evNode1383 = true := by
  decide +kernel

/-- The packed values at the node `1384`. -/
def evNode1384 : ℕ := precomputed% 2280 0x8734475dfddb8fef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1384)
    (fun v ↦ evenKernel.profStage1 v 1384) 1384)

/-- At `β = 1384π/3612`, the stored values `evNode1384` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1384_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1384)
      (fun v ↦ evenKernel.profStage1 v 1384) 1384 evNode1384 = true := by
  decide +kernel

/-- The packed values at the node `1385`. -/
def evNode1385 : ℕ := precomputed% 2280 0xbff0aab52beef3d6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1385)
    (fun v ↦ evenKernel.profStage1 v 1385) 1385)

/-- At `β = 1385π/3612`, the stored values `evNode1385` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1385_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1385)
      (fun v ↦ evenKernel.profStage1 v 1385) 1385 evNode1385 = true := by
  decide +kernel

/-- The packed values at the node `1386`. -/
def evNode1386 : ℕ := precomputed% 2280 0x4e6a8095cc5c0527
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1386)
    (fun v ↦ evenKernel.profStage1 v 1386) 1386)

/-- At `β = 1386π/3612`, the stored values `evNode1386` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1386_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1386)
      (fun v ↦ evenKernel.profStage1 v 1386) 1386 evNode1386 = true := by
  decide +kernel

/-- The packed values at the node `1387`. -/
def evNode1387 : ℕ := precomputed% 2280 0xbc35f95989d0a905
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1387)
    (fun v ↦ evenKernel.profStage1 v 1387) 1387)

/-- At `β = 1387π/3612`, the stored values `evNode1387` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1387_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1387)
      (fun v ↦ evenKernel.profStage1 v 1387) 1387 evNode1387 = true := by
  decide +kernel

/-- The packed values at the node `1388`. -/
def evNode1388 : ℕ := precomputed% 2280 0x0b6975d87c3c4914
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1388)
    (fun v ↦ evenKernel.profStage1 v 1388) 1388)

/-- At `β = 1388π/3612`, the stored values `evNode1388` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1388_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1388)
      (fun v ↦ evenKernel.profStage1 v 1388) 1388 evNode1388 = true := by
  decide +kernel

/-- The packed values at the node `1389`. -/
def evNode1389 : ℕ := precomputed% 2280 0x9fcc42d0a87349a7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1389)
    (fun v ↦ evenKernel.profStage1 v 1389) 1389)

/-- At `β = 1389π/3612`, the stored values `evNode1389` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1389_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1389)
      (fun v ↦ evenKernel.profStage1 v 1389) 1389 evNode1389 = true := by
  decide +kernel

/-- The packed values at the node `1390`. -/
def evNode1390 : ℕ := precomputed% 2280 0x5e83640049d375b0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1390)
    (fun v ↦ evenKernel.profStage1 v 1390) 1390)

/-- At `β = 1390π/3612`, the stored values `evNode1390` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1390_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1390)
      (fun v ↦ evenKernel.profStage1 v 1390) 1390 evNode1390 = true := by
  decide +kernel

/-- The packed values at the node `1391`. -/
def evNode1391 : ℕ := precomputed% 2280 0xfa8da0f8f2f96d44
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1391)
    (fun v ↦ evenKernel.profStage1 v 1391) 1391)

/-- At `β = 1391π/3612`, the stored values `evNode1391` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1391_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1391)
      (fun v ↦ evenKernel.profStage1 v 1391) 1391 evNode1391 = true := by
  decide +kernel

/-- The packed values at the node `1392`. -/
def evNode1392 : ℕ := precomputed% 2280 0x7459a4eac735e02e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1392)
    (fun v ↦ evenKernel.profStage1 v 1392) 1392)

/-- At `β = 1392π/3612`, the stored values `evNode1392` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1392_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1392)
      (fun v ↦ evenKernel.profStage1 v 1392) 1392 evNode1392 = true := by
  decide +kernel

/-- The packed values at the node `1393`. -/
def evNode1393 : ℕ := precomputed% 2280 0x96387a9e13fc1510
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1393)
    (fun v ↦ evenKernel.profStage1 v 1393) 1393)

/-- At `β = 1393π/3612`, the stored values `evNode1393` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1393_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1393)
      (fun v ↦ evenKernel.profStage1 v 1393) 1393 evNode1393 = true := by
  decide +kernel

/-- The packed values at the node `1394`. -/
def evNode1394 : ℕ := precomputed% 2280 0x0900dbb7e3fab1d2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1394)
    (fun v ↦ evenKernel.profStage1 v 1394) 1394)

/-- At `β = 1394π/3612`, the stored values `evNode1394` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1394_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1394)
      (fun v ↦ evenKernel.profStage1 v 1394) 1394 evNode1394 = true := by
  decide +kernel

/-- The packed values at the node `1395`. -/
def evNode1395 : ℕ := precomputed% 2280 0xeeee6a4eae0a795e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1395)
    (fun v ↦ evenKernel.profStage1 v 1395) 1395)

/-- At `β = 1395π/3612`, the stored values `evNode1395` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1395_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1395)
      (fun v ↦ evenKernel.profStage1 v 1395) 1395 evNode1395 = true := by
  decide +kernel

/-- The packed values at the node `1396`. -/
def evNode1396 : ℕ := precomputed% 2280 0x5925758b8b5f69e8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1396)
    (fun v ↦ evenKernel.profStage1 v 1396) 1396)

/-- At `β = 1396π/3612`, the stored values `evNode1396` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1396_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1396)
      (fun v ↦ evenKernel.profStage1 v 1396) 1396 evNode1396 = true := by
  decide +kernel

/-- The packed values at the node `1397`. -/
def evNode1397 : ℕ := precomputed% 2280 0x2df78385f326100b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1397)
    (fun v ↦ evenKernel.profStage1 v 1397) 1397)

/-- At `β = 1397π/3612`, the stored values `evNode1397` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1397_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1397)
      (fun v ↦ evenKernel.profStage1 v 1397) 1397 evNode1397 = true := by
  decide +kernel

/-- The packed values at the node `1398`. -/
def evNode1398 : ℕ := precomputed% 2280 0xbaf10de263830cb6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1398)
    (fun v ↦ evenKernel.profStage1 v 1398) 1398)

/-- At `β = 1398π/3612`, the stored values `evNode1398` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1398_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1398)
      (fun v ↦ evenKernel.profStage1 v 1398) 1398 evNode1398 = true := by
  decide +kernel

/-- The packed values at the node `1399`. -/
def evNode1399 : ℕ := precomputed% 2280 0xc94463d573942f89
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1399)
    (fun v ↦ evenKernel.profStage1 v 1399) 1399)

/-- At `β = 1399π/3612`, the stored values `evNode1399` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1399_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1399)
      (fun v ↦ evenKernel.profStage1 v 1399) 1399 evNode1399 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
