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
# The even residual pairings at the nodes 1500 to 1524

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

/-- The packed values at the node `1500`. -/
def evNode1500 : ℕ := precomputed% 2280 0x46eb13ba91cb28e6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1500)
    (fun v ↦ evenKernel.profStage1 v 1500) 1500)

/-- At `β = 1500π/3612`, the stored values `evNode1500` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1500_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1500)
      (fun v ↦ evenKernel.profStage1 v 1500) 1500 evNode1500 = true := by
  decide +kernel

/-- The packed values at the node `1501`. -/
def evNode1501 : ℕ := precomputed% 2280 0x2fe2c3bbe4583240
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1501)
    (fun v ↦ evenKernel.profStage1 v 1501) 1501)

/-- At `β = 1501π/3612`, the stored values `evNode1501` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1501_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1501)
      (fun v ↦ evenKernel.profStage1 v 1501) 1501 evNode1501 = true := by
  decide +kernel

/-- The packed values at the node `1502`. -/
def evNode1502 : ℕ := precomputed% 2280 0xeee16cb1f9efd245
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1502)
    (fun v ↦ evenKernel.profStage1 v 1502) 1502)

/-- At `β = 1502π/3612`, the stored values `evNode1502` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1502_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1502)
      (fun v ↦ evenKernel.profStage1 v 1502) 1502 evNode1502 = true := by
  decide +kernel

/-- The packed values at the node `1503`. -/
def evNode1503 : ℕ := precomputed% 2280 0x3bafdcd818ebb91d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1503)
    (fun v ↦ evenKernel.profStage1 v 1503) 1503)

/-- At `β = 1503π/3612`, the stored values `evNode1503` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1503_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1503)
      (fun v ↦ evenKernel.profStage1 v 1503) 1503 evNode1503 = true := by
  decide +kernel

/-- The packed values at the node `1504`. -/
def evNode1504 : ℕ := precomputed% 2280 0x4903d9fe0648b792
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1504)
    (fun v ↦ evenKernel.profStage1 v 1504) 1504)

/-- At `β = 1504π/3612`, the stored values `evNode1504` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1504_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1504)
      (fun v ↦ evenKernel.profStage1 v 1504) 1504 evNode1504 = true := by
  decide +kernel

/-- The packed values at the node `1505`. -/
def evNode1505 : ℕ := precomputed% 2280 0xb6f029bfcdc84aa8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1505)
    (fun v ↦ evenKernel.profStage1 v 1505) 1505)

/-- At `β = 1505π/3612`, the stored values `evNode1505` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1505_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1505)
      (fun v ↦ evenKernel.profStage1 v 1505) 1505 evNode1505 = true := by
  decide +kernel

/-- The packed values at the node `1506`. -/
def evNode1506 : ℕ := precomputed% 2280 0xe35b74f27735dbb4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1506)
    (fun v ↦ evenKernel.profStage1 v 1506) 1506)

/-- At `β = 1506π/3612`, the stored values `evNode1506` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1506_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1506)
      (fun v ↦ evenKernel.profStage1 v 1506) 1506 evNode1506 = true := by
  decide +kernel

/-- The packed values at the node `1507`. -/
def evNode1507 : ℕ := precomputed% 2280 0xdb1313cf38a766be
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1507)
    (fun v ↦ evenKernel.profStage1 v 1507) 1507)

/-- At `β = 1507π/3612`, the stored values `evNode1507` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1507_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1507)
      (fun v ↦ evenKernel.profStage1 v 1507) 1507 evNode1507 = true := by
  decide +kernel

/-- The packed values at the node `1508`. -/
def evNode1508 : ℕ := precomputed% 2280 0x51cc4ecfb178f31b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1508)
    (fun v ↦ evenKernel.profStage1 v 1508) 1508)

/-- At `β = 1508π/3612`, the stored values `evNode1508` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1508_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1508)
      (fun v ↦ evenKernel.profStage1 v 1508) 1508 evNode1508 = true := by
  decide +kernel

/-- The packed values at the node `1509`. -/
def evNode1509 : ℕ := precomputed% 2280 0xd2a5670f272af694
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1509)
    (fun v ↦ evenKernel.profStage1 v 1509) 1509)

/-- At `β = 1509π/3612`, the stored values `evNode1509` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1509_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1509)
      (fun v ↦ evenKernel.profStage1 v 1509) 1509 evNode1509 = true := by
  decide +kernel

/-- The packed values at the node `1510`. -/
def evNode1510 : ℕ := precomputed% 2280 0x85b6ca3d068411e0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1510)
    (fun v ↦ evenKernel.profStage1 v 1510) 1510)

/-- At `β = 1510π/3612`, the stored values `evNode1510` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1510_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1510)
      (fun v ↦ evenKernel.profStage1 v 1510) 1510 evNode1510 = true := by
  decide +kernel

/-- The packed values at the node `1511`. -/
def evNode1511 : ℕ := precomputed% 2280 0x1f9ac2365356a9fe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1511)
    (fun v ↦ evenKernel.profStage1 v 1511) 1511)

/-- At `β = 1511π/3612`, the stored values `evNode1511` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1511_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1511)
      (fun v ↦ evenKernel.profStage1 v 1511) 1511 evNode1511 = true := by
  decide +kernel

/-- The packed values at the node `1512`. -/
def evNode1512 : ℕ := precomputed% 2280 0x086f8ae443c1ece5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1512)
    (fun v ↦ evenKernel.profStage1 v 1512) 1512)

/-- At `β = 1512π/3612`, the stored values `evNode1512` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1512_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1512)
      (fun v ↦ evenKernel.profStage1 v 1512) 1512 evNode1512 = true := by
  decide +kernel

/-- The packed values at the node `1513`. -/
def evNode1513 : ℕ := precomputed% 2280 0xc05fbecddbe0d46c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1513)
    (fun v ↦ evenKernel.profStage1 v 1513) 1513)

/-- At `β = 1513π/3612`, the stored values `evNode1513` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1513_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1513)
      (fun v ↦ evenKernel.profStage1 v 1513) 1513 evNode1513 = true := by
  decide +kernel

/-- The packed values at the node `1514`. -/
def evNode1514 : ℕ := precomputed% 2280 0x80a8a0a1f1eca269
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1514)
    (fun v ↦ evenKernel.profStage1 v 1514) 1514)

/-- At `β = 1514π/3612`, the stored values `evNode1514` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1514_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1514)
      (fun v ↦ evenKernel.profStage1 v 1514) 1514 evNode1514 = true := by
  decide +kernel

/-- The packed values at the node `1515`. -/
def evNode1515 : ℕ := precomputed% 2280 0xdbae7d2277cc978a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1515)
    (fun v ↦ evenKernel.profStage1 v 1515) 1515)

/-- At `β = 1515π/3612`, the stored values `evNode1515` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1515_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1515)
      (fun v ↦ evenKernel.profStage1 v 1515) 1515 evNode1515 = true := by
  decide +kernel

/-- The packed values at the node `1516`. -/
def evNode1516 : ℕ := precomputed% 2280 0xa1c4ed0235ec38a9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1516)
    (fun v ↦ evenKernel.profStage1 v 1516) 1516)

/-- At `β = 1516π/3612`, the stored values `evNode1516` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1516_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1516)
      (fun v ↦ evenKernel.profStage1 v 1516) 1516 evNode1516 = true := by
  decide +kernel

/-- The packed values at the node `1517`. -/
def evNode1517 : ℕ := precomputed% 2280 0x8f34b0c5f9c91422
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1517)
    (fun v ↦ evenKernel.profStage1 v 1517) 1517)

/-- At `β = 1517π/3612`, the stored values `evNode1517` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1517_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1517)
      (fun v ↦ evenKernel.profStage1 v 1517) 1517 evNode1517 = true := by
  decide +kernel

/-- The packed values at the node `1518`. -/
def evNode1518 : ℕ := precomputed% 2280 0xb29e0e723f429879
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1518)
    (fun v ↦ evenKernel.profStage1 v 1518) 1518)

/-- At `β = 1518π/3612`, the stored values `evNode1518` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1518_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1518)
      (fun v ↦ evenKernel.profStage1 v 1518) 1518 evNode1518 = true := by
  decide +kernel

/-- The packed values at the node `1519`. -/
def evNode1519 : ℕ := precomputed% 2280 0x05f32e9135b5f617
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1519)
    (fun v ↦ evenKernel.profStage1 v 1519) 1519)

/-- At `β = 1519π/3612`, the stored values `evNode1519` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1519_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1519)
      (fun v ↦ evenKernel.profStage1 v 1519) 1519 evNode1519 = true := by
  decide +kernel

/-- The packed values at the node `1520`. -/
def evNode1520 : ℕ := precomputed% 2280 0xa8622aa1b85fe305
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1520)
    (fun v ↦ evenKernel.profStage1 v 1520) 1520)

/-- At `β = 1520π/3612`, the stored values `evNode1520` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1520_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1520)
      (fun v ↦ evenKernel.profStage1 v 1520) 1520 evNode1520 = true := by
  decide +kernel

/-- The packed values at the node `1521`. -/
def evNode1521 : ℕ := precomputed% 2280 0x49414dce03687f50
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1521)
    (fun v ↦ evenKernel.profStage1 v 1521) 1521)

/-- At `β = 1521π/3612`, the stored values `evNode1521` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1521_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1521)
      (fun v ↦ evenKernel.profStage1 v 1521) 1521 evNode1521 = true := by
  decide +kernel

/-- The packed values at the node `1522`. -/
def evNode1522 : ℕ := precomputed% 2280 0x985d36bc4a7c709e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1522)
    (fun v ↦ evenKernel.profStage1 v 1522) 1522)

/-- At `β = 1522π/3612`, the stored values `evNode1522` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1522_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1522)
      (fun v ↦ evenKernel.profStage1 v 1522) 1522 evNode1522 = true := by
  decide +kernel

/-- The packed values at the node `1523`. -/
def evNode1523 : ℕ := precomputed% 2280 0x79f54926eb9017ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1523)
    (fun v ↦ evenKernel.profStage1 v 1523) 1523)

/-- At `β = 1523π/3612`, the stored values `evNode1523` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1523_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1523)
      (fun v ↦ evenKernel.profStage1 v 1523) 1523 evNode1523 = true := by
  decide +kernel

/-- The packed values at the node `1524`. -/
def evNode1524 : ℕ := precomputed% 2280 0x0d6803b5c9fd24cf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1524)
    (fun v ↦ evenKernel.profStage1 v 1524) 1524)

/-- At `β = 1524π/3612`, the stored values `evNode1524` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1524_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1524)
      (fun v ↦ evenKernel.profStage1 v 1524) 1524 evNode1524 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
