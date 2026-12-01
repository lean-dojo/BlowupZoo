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
# The even residual pairings at the nodes 1325 to 1349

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

/-- The packed values at the node `1325`. -/
def evNode1325 : ℕ := precomputed% 2280 0xc96dcccc4ea12b1e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1325)
    (fun v ↦ evenKernel.profStage1 v 1325) 1325)

/-- At `β = 1325π/3612`, the stored values `evNode1325` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1325_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1325)
      (fun v ↦ evenKernel.profStage1 v 1325) 1325 evNode1325 = true := by
  decide +kernel

/-- The packed values at the node `1326`. -/
def evNode1326 : ℕ := precomputed% 2280 0x0b4bdd13feefbca7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1326)
    (fun v ↦ evenKernel.profStage1 v 1326) 1326)

/-- At `β = 1326π/3612`, the stored values `evNode1326` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1326_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1326)
      (fun v ↦ evenKernel.profStage1 v 1326) 1326 evNode1326 = true := by
  decide +kernel

/-- The packed values at the node `1327`. -/
def evNode1327 : ℕ := precomputed% 2280 0x52716be8e17454ca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1327)
    (fun v ↦ evenKernel.profStage1 v 1327) 1327)

/-- At `β = 1327π/3612`, the stored values `evNode1327` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1327_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1327)
      (fun v ↦ evenKernel.profStage1 v 1327) 1327 evNode1327 = true := by
  decide +kernel

/-- The packed values at the node `1328`. -/
def evNode1328 : ℕ := precomputed% 2280 0xd50192fb62696195
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1328)
    (fun v ↦ evenKernel.profStage1 v 1328) 1328)

/-- At `β = 1328π/3612`, the stored values `evNode1328` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1328_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1328)
      (fun v ↦ evenKernel.profStage1 v 1328) 1328 evNode1328 = true := by
  decide +kernel

/-- The packed values at the node `1329`. -/
def evNode1329 : ℕ := precomputed% 2280 0x4eb896d121785c93
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1329)
    (fun v ↦ evenKernel.profStage1 v 1329) 1329)

/-- At `β = 1329π/3612`, the stored values `evNode1329` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1329_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1329)
      (fun v ↦ evenKernel.profStage1 v 1329) 1329 evNode1329 = true := by
  decide +kernel

/-- The packed values at the node `1330`. -/
def evNode1330 : ℕ := precomputed% 2280 0xed1ecaa02d2c9388
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1330)
    (fun v ↦ evenKernel.profStage1 v 1330) 1330)

/-- At `β = 1330π/3612`, the stored values `evNode1330` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1330_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1330)
      (fun v ↦ evenKernel.profStage1 v 1330) 1330 evNode1330 = true := by
  decide +kernel

/-- The packed values at the node `1331`. -/
def evNode1331 : ℕ := precomputed% 2280 0xb175ccf3b0249a3c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1331)
    (fun v ↦ evenKernel.profStage1 v 1331) 1331)

/-- At `β = 1331π/3612`, the stored values `evNode1331` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1331_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1331)
      (fun v ↦ evenKernel.profStage1 v 1331) 1331 evNode1331 = true := by
  decide +kernel

/-- The packed values at the node `1332`. -/
def evNode1332 : ℕ := precomputed% 2280 0x02530654bb76496d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1332)
    (fun v ↦ evenKernel.profStage1 v 1332) 1332)

/-- At `β = 1332π/3612`, the stored values `evNode1332` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1332_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1332)
      (fun v ↦ evenKernel.profStage1 v 1332) 1332 evNode1332 = true := by
  decide +kernel

/-- The packed values at the node `1333`. -/
def evNode1333 : ℕ := precomputed% 2280 0x383099fff84257ec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1333)
    (fun v ↦ evenKernel.profStage1 v 1333) 1333)

/-- At `β = 1333π/3612`, the stored values `evNode1333` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1333_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1333)
      (fun v ↦ evenKernel.profStage1 v 1333) 1333 evNode1333 = true := by
  decide +kernel

/-- The packed values at the node `1334`. -/
def evNode1334 : ℕ := precomputed% 2280 0x2051ba38e15f96ea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1334)
    (fun v ↦ evenKernel.profStage1 v 1334) 1334)

/-- At `β = 1334π/3612`, the stored values `evNode1334` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1334_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1334)
      (fun v ↦ evenKernel.profStage1 v 1334) 1334 evNode1334 = true := by
  decide +kernel

/-- The packed values at the node `1335`. -/
def evNode1335 : ℕ := precomputed% 2280 0x54d11c77764884e9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1335)
    (fun v ↦ evenKernel.profStage1 v 1335) 1335)

/-- At `β = 1335π/3612`, the stored values `evNode1335` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1335_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1335)
      (fun v ↦ evenKernel.profStage1 v 1335) 1335 evNode1335 = true := by
  decide +kernel

/-- The packed values at the node `1336`. -/
def evNode1336 : ℕ := precomputed% 2280 0x40b18978a3031899
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1336)
    (fun v ↦ evenKernel.profStage1 v 1336) 1336)

/-- At `β = 1336π/3612`, the stored values `evNode1336` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1336_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1336)
      (fun v ↦ evenKernel.profStage1 v 1336) 1336 evNode1336 = true := by
  decide +kernel

/-- The packed values at the node `1337`. -/
def evNode1337 : ℕ := precomputed% 2280 0xa382c9e7564d7d63
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1337)
    (fun v ↦ evenKernel.profStage1 v 1337) 1337)

/-- At `β = 1337π/3612`, the stored values `evNode1337` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1337_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1337)
      (fun v ↦ evenKernel.profStage1 v 1337) 1337 evNode1337 = true := by
  decide +kernel

/-- The packed values at the node `1338`. -/
def evNode1338 : ℕ := precomputed% 2280 0x243a6da1c9acbcc0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1338)
    (fun v ↦ evenKernel.profStage1 v 1338) 1338)

/-- At `β = 1338π/3612`, the stored values `evNode1338` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1338_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1338)
      (fun v ↦ evenKernel.profStage1 v 1338) 1338 evNode1338 = true := by
  decide +kernel

/-- The packed values at the node `1339`. -/
def evNode1339 : ℕ := precomputed% 2280 0x3509a11dfdef9618
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1339)
    (fun v ↦ evenKernel.profStage1 v 1339) 1339)

/-- At `β = 1339π/3612`, the stored values `evNode1339` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1339_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1339)
      (fun v ↦ evenKernel.profStage1 v 1339) 1339 evNode1339 = true := by
  decide +kernel

/-- The packed values at the node `1340`. -/
def evNode1340 : ℕ := precomputed% 2280 0xc632cf281a0ebfbd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1340)
    (fun v ↦ evenKernel.profStage1 v 1340) 1340)

/-- At `β = 1340π/3612`, the stored values `evNode1340` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1340_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1340)
      (fun v ↦ evenKernel.profStage1 v 1340) 1340 evNode1340 = true := by
  decide +kernel

/-- The packed values at the node `1341`. -/
def evNode1341 : ℕ := precomputed% 2280 0x4ef57af9c3f2bef1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1341)
    (fun v ↦ evenKernel.profStage1 v 1341) 1341)

/-- At `β = 1341π/3612`, the stored values `evNode1341` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1341_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1341)
      (fun v ↦ evenKernel.profStage1 v 1341) 1341 evNode1341 = true := by
  decide +kernel

/-- The packed values at the node `1342`. -/
def evNode1342 : ℕ := precomputed% 2280 0x2cb3428ef3ff041e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1342)
    (fun v ↦ evenKernel.profStage1 v 1342) 1342)

/-- At `β = 1342π/3612`, the stored values `evNode1342` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1342_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1342)
      (fun v ↦ evenKernel.profStage1 v 1342) 1342 evNode1342 = true := by
  decide +kernel

/-- The packed values at the node `1343`. -/
def evNode1343 : ℕ := precomputed% 2280 0x13ca8029927e7790
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1343)
    (fun v ↦ evenKernel.profStage1 v 1343) 1343)

/-- At `β = 1343π/3612`, the stored values `evNode1343` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1343_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1343)
      (fun v ↦ evenKernel.profStage1 v 1343) 1343 evNode1343 = true := by
  decide +kernel

/-- The packed values at the node `1344`. -/
def evNode1344 : ℕ := precomputed% 2280 0x8e2c6f534dd3df9a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1344)
    (fun v ↦ evenKernel.profStage1 v 1344) 1344)

/-- At `β = 1344π/3612`, the stored values `evNode1344` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1344_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1344)
      (fun v ↦ evenKernel.profStage1 v 1344) 1344 evNode1344 = true := by
  decide +kernel

/-- The packed values at the node `1345`. -/
def evNode1345 : ℕ := precomputed% 2280 0x2df75a916f6f83cb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1345)
    (fun v ↦ evenKernel.profStage1 v 1345) 1345)

/-- At `β = 1345π/3612`, the stored values `evNode1345` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1345_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1345)
      (fun v ↦ evenKernel.profStage1 v 1345) 1345 evNode1345 = true := by
  decide +kernel

/-- The packed values at the node `1346`. -/
def evNode1346 : ℕ := precomputed% 2280 0x8d4cde168f1909d0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1346)
    (fun v ↦ evenKernel.profStage1 v 1346) 1346)

/-- At `β = 1346π/3612`, the stored values `evNode1346` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1346_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1346)
      (fun v ↦ evenKernel.profStage1 v 1346) 1346 evNode1346 = true := by
  decide +kernel

/-- The packed values at the node `1347`. -/
def evNode1347 : ℕ := precomputed% 2280 0x8d80f3d1053d17d3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1347)
    (fun v ↦ evenKernel.profStage1 v 1347) 1347)

/-- At `β = 1347π/3612`, the stored values `evNode1347` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1347_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1347)
      (fun v ↦ evenKernel.profStage1 v 1347) 1347 evNode1347 = true := by
  decide +kernel

/-- The packed values at the node `1348`. -/
def evNode1348 : ℕ := precomputed% 2280 0xef8ef2ba3763a864
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1348)
    (fun v ↦ evenKernel.profStage1 v 1348) 1348)

/-- At `β = 1348π/3612`, the stored values `evNode1348` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1348_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1348)
      (fun v ↦ evenKernel.profStage1 v 1348) 1348 evNode1348 = true := by
  decide +kernel

/-- The packed values at the node `1349`. -/
def evNode1349 : ℕ := precomputed% 2280 0x4577a0402c54ad81
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1349)
    (fun v ↦ evenKernel.profStage1 v 1349) 1349)

/-- At `β = 1349π/3612`, the stored values `evNode1349` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1349_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1349)
      (fun v ↦ evenKernel.profStage1 v 1349) 1349 evNode1349 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
