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
# The even residual pairings at the nodes 1450 to 1474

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

/-- The packed values at the node `1450`. -/
def evNode1450 : ℕ := precomputed% 2280 0xd33c3bbeec4e5091
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1450)
    (fun v ↦ evenKernel.profStage1 v 1450) 1450)

/-- At `β = 1450π/3612`, the stored values `evNode1450` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1450_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1450)
      (fun v ↦ evenKernel.profStage1 v 1450) 1450 evNode1450 = true := by
  decide +kernel

/-- The packed values at the node `1451`. -/
def evNode1451 : ℕ := precomputed% 2280 0xfa3f1d4d925a1ba5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1451)
    (fun v ↦ evenKernel.profStage1 v 1451) 1451)

/-- At `β = 1451π/3612`, the stored values `evNode1451` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1451_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1451)
      (fun v ↦ evenKernel.profStage1 v 1451) 1451 evNode1451 = true := by
  decide +kernel

/-- The packed values at the node `1452`. -/
def evNode1452 : ℕ := precomputed% 2280 0x8f616def1c157446
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1452)
    (fun v ↦ evenKernel.profStage1 v 1452) 1452)

/-- At `β = 1452π/3612`, the stored values `evNode1452` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1452_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1452)
      (fun v ↦ evenKernel.profStage1 v 1452) 1452 evNode1452 = true := by
  decide +kernel

/-- The packed values at the node `1453`. -/
def evNode1453 : ℕ := precomputed% 2280 0x887b8fe0f610b1ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1453)
    (fun v ↦ evenKernel.profStage1 v 1453) 1453)

/-- At `β = 1453π/3612`, the stored values `evNode1453` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1453_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1453)
      (fun v ↦ evenKernel.profStage1 v 1453) 1453 evNode1453 = true := by
  decide +kernel

/-- The packed values at the node `1454`. -/
def evNode1454 : ℕ := precomputed% 2280 0x3f2d98c6c3846d99
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1454)
    (fun v ↦ evenKernel.profStage1 v 1454) 1454)

/-- At `β = 1454π/3612`, the stored values `evNode1454` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1454_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1454)
      (fun v ↦ evenKernel.profStage1 v 1454) 1454 evNode1454 = true := by
  decide +kernel

/-- The packed values at the node `1455`. -/
def evNode1455 : ℕ := precomputed% 2280 0xe270e5617533af68
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1455)
    (fun v ↦ evenKernel.profStage1 v 1455) 1455)

/-- At `β = 1455π/3612`, the stored values `evNode1455` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1455_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1455)
      (fun v ↦ evenKernel.profStage1 v 1455) 1455 evNode1455 = true := by
  decide +kernel

/-- The packed values at the node `1456`. -/
def evNode1456 : ℕ := precomputed% 2280 0xa03a24cc5dced63a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1456)
    (fun v ↦ evenKernel.profStage1 v 1456) 1456)

/-- At `β = 1456π/3612`, the stored values `evNode1456` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1456_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1456)
      (fun v ↦ evenKernel.profStage1 v 1456) 1456 evNode1456 = true := by
  decide +kernel

/-- The packed values at the node `1457`. -/
def evNode1457 : ℕ := precomputed% 2280 0x5acd8f09b2ac0841
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1457)
    (fun v ↦ evenKernel.profStage1 v 1457) 1457)

/-- At `β = 1457π/3612`, the stored values `evNode1457` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1457_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1457)
      (fun v ↦ evenKernel.profStage1 v 1457) 1457 evNode1457 = true := by
  decide +kernel

/-- The packed values at the node `1458`. -/
def evNode1458 : ℕ := precomputed% 2280 0x51e83a0ced21b57e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1458)
    (fun v ↦ evenKernel.profStage1 v 1458) 1458)

/-- At `β = 1458π/3612`, the stored values `evNode1458` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1458_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1458)
      (fun v ↦ evenKernel.profStage1 v 1458) 1458 evNode1458 = true := by
  decide +kernel

/-- The packed values at the node `1459`. -/
def evNode1459 : ℕ := precomputed% 2280 0xffbeed5e3f473db0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1459)
    (fun v ↦ evenKernel.profStage1 v 1459) 1459)

/-- At `β = 1459π/3612`, the stored values `evNode1459` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1459_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1459)
      (fun v ↦ evenKernel.profStage1 v 1459) 1459 evNode1459 = true := by
  decide +kernel

/-- The packed values at the node `1460`. -/
def evNode1460 : ℕ := precomputed% 2280 0x03199bfa9bbaf802
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1460)
    (fun v ↦ evenKernel.profStage1 v 1460) 1460)

/-- At `β = 1460π/3612`, the stored values `evNode1460` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1460_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1460)
      (fun v ↦ evenKernel.profStage1 v 1460) 1460 evNode1460 = true := by
  decide +kernel

/-- The packed values at the node `1461`. -/
def evNode1461 : ℕ := precomputed% 2280 0x21faaf33ada63e37
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1461)
    (fun v ↦ evenKernel.profStage1 v 1461) 1461)

/-- At `β = 1461π/3612`, the stored values `evNode1461` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1461_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1461)
      (fun v ↦ evenKernel.profStage1 v 1461) 1461 evNode1461 = true := by
  decide +kernel

/-- The packed values at the node `1462`. -/
def evNode1462 : ℕ := precomputed% 2280 0x17242b733fffb14c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1462)
    (fun v ↦ evenKernel.profStage1 v 1462) 1462)

/-- At `β = 1462π/3612`, the stored values `evNode1462` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1462_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1462)
      (fun v ↦ evenKernel.profStage1 v 1462) 1462 evNode1462 = true := by
  decide +kernel

/-- The packed values at the node `1463`. -/
def evNode1463 : ℕ := precomputed% 2280 0x302deb7236d94b68
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1463)
    (fun v ↦ evenKernel.profStage1 v 1463) 1463)

/-- At `β = 1463π/3612`, the stored values `evNode1463` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1463_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1463)
      (fun v ↦ evenKernel.profStage1 v 1463) 1463 evNode1463 = true := by
  decide +kernel

/-- The packed values at the node `1464`. -/
def evNode1464 : ℕ := precomputed% 2280 0x2f44bff80d07e938
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1464)
    (fun v ↦ evenKernel.profStage1 v 1464) 1464)

/-- At `β = 1464π/3612`, the stored values `evNode1464` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1464_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1464)
      (fun v ↦ evenKernel.profStage1 v 1464) 1464 evNode1464 = true := by
  decide +kernel

/-- The packed values at the node `1465`. -/
def evNode1465 : ℕ := precomputed% 2280 0x83d4b6e2ee2ad4f8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1465)
    (fun v ↦ evenKernel.profStage1 v 1465) 1465)

/-- At `β = 1465π/3612`, the stored values `evNode1465` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1465_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1465)
      (fun v ↦ evenKernel.profStage1 v 1465) 1465 evNode1465 = true := by
  decide +kernel

/-- The packed values at the node `1466`. -/
def evNode1466 : ℕ := precomputed% 2280 0xf3691d5b6c62033c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1466)
    (fun v ↦ evenKernel.profStage1 v 1466) 1466)

/-- At `β = 1466π/3612`, the stored values `evNode1466` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1466_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1466)
      (fun v ↦ evenKernel.profStage1 v 1466) 1466 evNode1466 = true := by
  decide +kernel

/-- The packed values at the node `1467`. -/
def evNode1467 : ℕ := precomputed% 2280 0xc91b6326bea3cc6e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1467)
    (fun v ↦ evenKernel.profStage1 v 1467) 1467)

/-- At `β = 1467π/3612`, the stored values `evNode1467` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1467_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1467)
      (fun v ↦ evenKernel.profStage1 v 1467) 1467 evNode1467 = true := by
  decide +kernel

/-- The packed values at the node `1468`. -/
def evNode1468 : ℕ := precomputed% 2280 0x26aadef112259ad8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1468)
    (fun v ↦ evenKernel.profStage1 v 1468) 1468)

/-- At `β = 1468π/3612`, the stored values `evNode1468` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1468_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1468)
      (fun v ↦ evenKernel.profStage1 v 1468) 1468 evNode1468 = true := by
  decide +kernel

/-- The packed values at the node `1469`. -/
def evNode1469 : ℕ := precomputed% 2280 0x6d300ac07a3b1f83
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1469)
    (fun v ↦ evenKernel.profStage1 v 1469) 1469)

/-- At `β = 1469π/3612`, the stored values `evNode1469` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1469_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1469)
      (fun v ↦ evenKernel.profStage1 v 1469) 1469 evNode1469 = true := by
  decide +kernel

/-- The packed values at the node `1470`. -/
def evNode1470 : ℕ := precomputed% 2280 0x159f0bfb3cd6ef9f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1470)
    (fun v ↦ evenKernel.profStage1 v 1470) 1470)

/-- At `β = 1470π/3612`, the stored values `evNode1470` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1470_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1470)
      (fun v ↦ evenKernel.profStage1 v 1470) 1470 evNode1470 = true := by
  decide +kernel

/-- The packed values at the node `1471`. -/
def evNode1471 : ℕ := precomputed% 2280 0x01c2262c63ff6647
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1471)
    (fun v ↦ evenKernel.profStage1 v 1471) 1471)

/-- At `β = 1471π/3612`, the stored values `evNode1471` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1471_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1471)
      (fun v ↦ evenKernel.profStage1 v 1471) 1471 evNode1471 = true := by
  decide +kernel

/-- The packed values at the node `1472`. -/
def evNode1472 : ℕ := precomputed% 2280 0x3b55523983123120
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1472)
    (fun v ↦ evenKernel.profStage1 v 1472) 1472)

/-- At `β = 1472π/3612`, the stored values `evNode1472` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1472_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1472)
      (fun v ↦ evenKernel.profStage1 v 1472) 1472 evNode1472 = true := by
  decide +kernel

/-- The packed values at the node `1473`. -/
def evNode1473 : ℕ := precomputed% 2280 0xca62888dffde7d5f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1473)
    (fun v ↦ evenKernel.profStage1 v 1473) 1473)

/-- At `β = 1473π/3612`, the stored values `evNode1473` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1473_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1473)
      (fun v ↦ evenKernel.profStage1 v 1473) 1473 evNode1473 = true := by
  decide +kernel

/-- The packed values at the node `1474`. -/
def evNode1474 : ℕ := precomputed% 2280 0xb15e24357cc69b1a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1474)
    (fun v ↦ evenKernel.profStage1 v 1474) 1474)

/-- At `β = 1474π/3612`, the stored values `evNode1474` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1474_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1474)
      (fun v ↦ evenKernel.profStage1 v 1474) 1474 evNode1474 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
