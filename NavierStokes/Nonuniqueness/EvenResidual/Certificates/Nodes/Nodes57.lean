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
# The even residual pairings at the nodes 1425 to 1449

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

/-- The packed values at the node `1425`. -/
def evNode1425 : ℕ := precomputed% 2280 0xcef4f6d3143cd8f1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1425)
    (fun v ↦ evenKernel.profStage1 v 1425) 1425)

/-- At `β = 1425π/3612`, the stored values `evNode1425` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1425_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1425)
      (fun v ↦ evenKernel.profStage1 v 1425) 1425 evNode1425 = true := by
  decide +kernel

/-- The packed values at the node `1426`. -/
def evNode1426 : ℕ := precomputed% 2280 0x11e6f58fd928185f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1426)
    (fun v ↦ evenKernel.profStage1 v 1426) 1426)

/-- At `β = 1426π/3612`, the stored values `evNode1426` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1426_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1426)
      (fun v ↦ evenKernel.profStage1 v 1426) 1426 evNode1426 = true := by
  decide +kernel

/-- The packed values at the node `1427`. -/
def evNode1427 : ℕ := precomputed% 2280 0x1d8e33ac4db2982e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1427)
    (fun v ↦ evenKernel.profStage1 v 1427) 1427)

/-- At `β = 1427π/3612`, the stored values `evNode1427` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1427_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1427)
      (fun v ↦ evenKernel.profStage1 v 1427) 1427 evNode1427 = true := by
  decide +kernel

/-- The packed values at the node `1428`. -/
def evNode1428 : ℕ := precomputed% 2280 0x6ccefa6361c923c7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1428)
    (fun v ↦ evenKernel.profStage1 v 1428) 1428)

/-- At `β = 1428π/3612`, the stored values `evNode1428` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1428_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1428)
      (fun v ↦ evenKernel.profStage1 v 1428) 1428 evNode1428 = true := by
  decide +kernel

/-- The packed values at the node `1429`. -/
def evNode1429 : ℕ := precomputed% 2280 0x064b7fa2dc1f0797
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1429)
    (fun v ↦ evenKernel.profStage1 v 1429) 1429)

/-- At `β = 1429π/3612`, the stored values `evNode1429` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1429_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1429)
      (fun v ↦ evenKernel.profStage1 v 1429) 1429 evNode1429 = true := by
  decide +kernel

/-- The packed values at the node `1430`. -/
def evNode1430 : ℕ := precomputed% 2280 0x34cdcaab6e90d0d9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1430)
    (fun v ↦ evenKernel.profStage1 v 1430) 1430)

/-- At `β = 1430π/3612`, the stored values `evNode1430` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1430_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1430)
      (fun v ↦ evenKernel.profStage1 v 1430) 1430 evNode1430 = true := by
  decide +kernel

/-- The packed values at the node `1431`. -/
def evNode1431 : ℕ := precomputed% 2280 0x0b1da036a786b036
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1431)
    (fun v ↦ evenKernel.profStage1 v 1431) 1431)

/-- At `β = 1431π/3612`, the stored values `evNode1431` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1431_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1431)
      (fun v ↦ evenKernel.profStage1 v 1431) 1431 evNode1431 = true := by
  decide +kernel

/-- The packed values at the node `1432`. -/
def evNode1432 : ℕ := precomputed% 2280 0xc2d94c427cbe69c4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1432)
    (fun v ↦ evenKernel.profStage1 v 1432) 1432)

/-- At `β = 1432π/3612`, the stored values `evNode1432` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1432_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1432)
      (fun v ↦ evenKernel.profStage1 v 1432) 1432 evNode1432 = true := by
  decide +kernel

/-- The packed values at the node `1433`. -/
def evNode1433 : ℕ := precomputed% 2280 0xb623e7e337d17202
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1433)
    (fun v ↦ evenKernel.profStage1 v 1433) 1433)

/-- At `β = 1433π/3612`, the stored values `evNode1433` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1433_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1433)
      (fun v ↦ evenKernel.profStage1 v 1433) 1433 evNode1433 = true := by
  decide +kernel

/-- The packed values at the node `1434`. -/
def evNode1434 : ℕ := precomputed% 2280 0x3cd036a9f4dc2355
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1434)
    (fun v ↦ evenKernel.profStage1 v 1434) 1434)

/-- At `β = 1434π/3612`, the stored values `evNode1434` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1434_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1434)
      (fun v ↦ evenKernel.profStage1 v 1434) 1434 evNode1434 = true := by
  decide +kernel

/-- The packed values at the node `1435`. -/
def evNode1435 : ℕ := precomputed% 2280 0xdadb54a1f9b0c8f5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1435)
    (fun v ↦ evenKernel.profStage1 v 1435) 1435)

/-- At `β = 1435π/3612`, the stored values `evNode1435` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1435_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1435)
      (fun v ↦ evenKernel.profStage1 v 1435) 1435 evNode1435 = true := by
  decide +kernel

/-- The packed values at the node `1436`. -/
def evNode1436 : ℕ := precomputed% 2280 0x6c027cb9d177cc54
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1436)
    (fun v ↦ evenKernel.profStage1 v 1436) 1436)

/-- At `β = 1436π/3612`, the stored values `evNode1436` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1436_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1436)
      (fun v ↦ evenKernel.profStage1 v 1436) 1436 evNode1436 = true := by
  decide +kernel

/-- The packed values at the node `1437`. -/
def evNode1437 : ℕ := precomputed% 2280 0x673ef88736bd9663
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1437)
    (fun v ↦ evenKernel.profStage1 v 1437) 1437)

/-- At `β = 1437π/3612`, the stored values `evNode1437` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1437_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1437)
      (fun v ↦ evenKernel.profStage1 v 1437) 1437 evNode1437 = true := by
  decide +kernel

/-- The packed values at the node `1438`. -/
def evNode1438 : ℕ := precomputed% 2280 0xc16e543df5d92622
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1438)
    (fun v ↦ evenKernel.profStage1 v 1438) 1438)

/-- At `β = 1438π/3612`, the stored values `evNode1438` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1438_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1438)
      (fun v ↦ evenKernel.profStage1 v 1438) 1438 evNode1438 = true := by
  decide +kernel

/-- The packed values at the node `1439`. -/
def evNode1439 : ℕ := precomputed% 2280 0x51ccac1b9384b17f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1439)
    (fun v ↦ evenKernel.profStage1 v 1439) 1439)

/-- At `β = 1439π/3612`, the stored values `evNode1439` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1439_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1439)
      (fun v ↦ evenKernel.profStage1 v 1439) 1439 evNode1439 = true := by
  decide +kernel

/-- The packed values at the node `1440`. -/
def evNode1440 : ℕ := precomputed% 2280 0x508bd782e2b83aba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1440)
    (fun v ↦ evenKernel.profStage1 v 1440) 1440)

/-- At `β = 1440π/3612`, the stored values `evNode1440` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1440_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1440)
      (fun v ↦ evenKernel.profStage1 v 1440) 1440 evNode1440 = true := by
  decide +kernel

/-- The packed values at the node `1441`. -/
def evNode1441 : ℕ := precomputed% 2280 0x79fd802a01959592
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1441)
    (fun v ↦ evenKernel.profStage1 v 1441) 1441)

/-- At `β = 1441π/3612`, the stored values `evNode1441` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1441_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1441)
      (fun v ↦ evenKernel.profStage1 v 1441) 1441 evNode1441 = true := by
  decide +kernel

/-- The packed values at the node `1442`. -/
def evNode1442 : ℕ := precomputed% 2280 0x73cdddfdd025f3f0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1442)
    (fun v ↦ evenKernel.profStage1 v 1442) 1442)

/-- At `β = 1442π/3612`, the stored values `evNode1442` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1442_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1442)
      (fun v ↦ evenKernel.profStage1 v 1442) 1442 evNode1442 = true := by
  decide +kernel

/-- The packed values at the node `1443`. -/
def evNode1443 : ℕ := precomputed% 2280 0xfdbe9497f9128a70
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1443)
    (fun v ↦ evenKernel.profStage1 v 1443) 1443)

/-- At `β = 1443π/3612`, the stored values `evNode1443` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1443_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1443)
      (fun v ↦ evenKernel.profStage1 v 1443) 1443 evNode1443 = true := by
  decide +kernel

/-- The packed values at the node `1444`. -/
def evNode1444 : ℕ := precomputed% 2280 0xf25188a759826016
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1444)
    (fun v ↦ evenKernel.profStage1 v 1444) 1444)

/-- At `β = 1444π/3612`, the stored values `evNode1444` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1444_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1444)
      (fun v ↦ evenKernel.profStage1 v 1444) 1444 evNode1444 = true := by
  decide +kernel

/-- The packed values at the node `1445`. -/
def evNode1445 : ℕ := precomputed% 2280 0x02d883d3eef0c416
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1445)
    (fun v ↦ evenKernel.profStage1 v 1445) 1445)

/-- At `β = 1445π/3612`, the stored values `evNode1445` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1445_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1445)
      (fun v ↦ evenKernel.profStage1 v 1445) 1445 evNode1445 = true := by
  decide +kernel

/-- The packed values at the node `1446`. -/
def evNode1446 : ℕ := precomputed% 2280 0xe57095208fcca422
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1446)
    (fun v ↦ evenKernel.profStage1 v 1446) 1446)

/-- At `β = 1446π/3612`, the stored values `evNode1446` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1446_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1446)
      (fun v ↦ evenKernel.profStage1 v 1446) 1446 evNode1446 = true := by
  decide +kernel

/-- The packed values at the node `1447`. -/
def evNode1447 : ℕ := precomputed% 2280 0xd664bbb23b8495de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1447)
    (fun v ↦ evenKernel.profStage1 v 1447) 1447)

/-- At `β = 1447π/3612`, the stored values `evNode1447` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1447_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1447)
      (fun v ↦ evenKernel.profStage1 v 1447) 1447 evNode1447 = true := by
  decide +kernel

/-- The packed values at the node `1448`. -/
def evNode1448 : ℕ := precomputed% 2280 0xc129e2481f5fde9e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1448)
    (fun v ↦ evenKernel.profStage1 v 1448) 1448)

/-- At `β = 1448π/3612`, the stored values `evNode1448` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1448_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1448)
      (fun v ↦ evenKernel.profStage1 v 1448) 1448 evNode1448 = true := by
  decide +kernel

/-- The packed values at the node `1449`. -/
def evNode1449 : ℕ := precomputed% 2280 0x60be4555c7451ee9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1449)
    (fun v ↦ evenKernel.profStage1 v 1449) 1449)

/-- At `β = 1449π/3612`, the stored values `evNode1449` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1449_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1449)
      (fun v ↦ evenKernel.profStage1 v 1449) 1449 evNode1449 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
