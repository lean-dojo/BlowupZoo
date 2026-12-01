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
# The even residual pairings at the nodes 1475 to 1499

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

/-- The packed values at the node `1475`. -/
def evNode1475 : ℕ := precomputed% 2280 0x2dae407725167e8b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1475)
    (fun v ↦ evenKernel.profStage1 v 1475) 1475)

/-- At `β = 1475π/3612`, the stored values `evNode1475` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1475_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1475)
      (fun v ↦ evenKernel.profStage1 v 1475) 1475 evNode1475 = true := by
  decide +kernel

/-- The packed values at the node `1476`. -/
def evNode1476 : ℕ := precomputed% 2280 0xc1e5763320853922
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1476)
    (fun v ↦ evenKernel.profStage1 v 1476) 1476)

/-- At `β = 1476π/3612`, the stored values `evNode1476` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1476_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1476)
      (fun v ↦ evenKernel.profStage1 v 1476) 1476 evNode1476 = true := by
  decide +kernel

/-- The packed values at the node `1477`. -/
def evNode1477 : ℕ := precomputed% 2280 0x8614d3210c8e88f2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1477)
    (fun v ↦ evenKernel.profStage1 v 1477) 1477)

/-- At `β = 1477π/3612`, the stored values `evNode1477` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1477_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1477)
      (fun v ↦ evenKernel.profStage1 v 1477) 1477 evNode1477 = true := by
  decide +kernel

/-- The packed values at the node `1478`. -/
def evNode1478 : ℕ := precomputed% 2280 0xcaf52343f45d408b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1478)
    (fun v ↦ evenKernel.profStage1 v 1478) 1478)

/-- At `β = 1478π/3612`, the stored values `evNode1478` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1478_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1478)
      (fun v ↦ evenKernel.profStage1 v 1478) 1478 evNode1478 = true := by
  decide +kernel

/-- The packed values at the node `1479`. -/
def evNode1479 : ℕ := precomputed% 2280 0xd075b8361da50a73
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1479)
    (fun v ↦ evenKernel.profStage1 v 1479) 1479)

/-- At `β = 1479π/3612`, the stored values `evNode1479` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1479_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1479)
      (fun v ↦ evenKernel.profStage1 v 1479) 1479 evNode1479 = true := by
  decide +kernel

/-- The packed values at the node `1480`. -/
def evNode1480 : ℕ := precomputed% 2280 0x6d881cfda465f934
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1480)
    (fun v ↦ evenKernel.profStage1 v 1480) 1480)

/-- At `β = 1480π/3612`, the stored values `evNode1480` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1480_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1480)
      (fun v ↦ evenKernel.profStage1 v 1480) 1480 evNode1480 = true := by
  decide +kernel

/-- The packed values at the node `1481`. -/
def evNode1481 : ℕ := precomputed% 2280 0xfe8a3b55c52a4d30
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1481)
    (fun v ↦ evenKernel.profStage1 v 1481) 1481)

/-- At `β = 1481π/3612`, the stored values `evNode1481` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1481_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1481)
      (fun v ↦ evenKernel.profStage1 v 1481) 1481 evNode1481 = true := by
  decide +kernel

/-- The packed values at the node `1482`. -/
def evNode1482 : ℕ := precomputed% 2280 0x8c278640a87bede4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1482)
    (fun v ↦ evenKernel.profStage1 v 1482) 1482)

/-- At `β = 1482π/3612`, the stored values `evNode1482` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1482_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1482)
      (fun v ↦ evenKernel.profStage1 v 1482) 1482 evNode1482 = true := by
  decide +kernel

/-- The packed values at the node `1483`. -/
def evNode1483 : ℕ := precomputed% 2280 0xca3f7d7da2fbc406
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1483)
    (fun v ↦ evenKernel.profStage1 v 1483) 1483)

/-- At `β = 1483π/3612`, the stored values `evNode1483` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1483_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1483)
      (fun v ↦ evenKernel.profStage1 v 1483) 1483 evNode1483 = true := by
  decide +kernel

/-- The packed values at the node `1484`. -/
def evNode1484 : ℕ := precomputed% 2280 0x9cb43975c0e46b81
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1484)
    (fun v ↦ evenKernel.profStage1 v 1484) 1484)

/-- At `β = 1484π/3612`, the stored values `evNode1484` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1484_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1484)
      (fun v ↦ evenKernel.profStage1 v 1484) 1484 evNode1484 = true := by
  decide +kernel

/-- The packed values at the node `1485`. -/
def evNode1485 : ℕ := precomputed% 2280 0xb7a76b5bba852538
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1485)
    (fun v ↦ evenKernel.profStage1 v 1485) 1485)

/-- At `β = 1485π/3612`, the stored values `evNode1485` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1485_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1485)
      (fun v ↦ evenKernel.profStage1 v 1485) 1485 evNode1485 = true := by
  decide +kernel

/-- The packed values at the node `1486`. -/
def evNode1486 : ℕ := precomputed% 2280 0x4c7996f043c9e05c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1486)
    (fun v ↦ evenKernel.profStage1 v 1486) 1486)

/-- At `β = 1486π/3612`, the stored values `evNode1486` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1486_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1486)
      (fun v ↦ evenKernel.profStage1 v 1486) 1486 evNode1486 = true := by
  decide +kernel

/-- The packed values at the node `1487`. -/
def evNode1487 : ℕ := precomputed% 2280 0xc75f47f11f8b3b67
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1487)
    (fun v ↦ evenKernel.profStage1 v 1487) 1487)

/-- At `β = 1487π/3612`, the stored values `evNode1487` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1487_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1487)
      (fun v ↦ evenKernel.profStage1 v 1487) 1487 evNode1487 = true := by
  decide +kernel

/-- The packed values at the node `1488`. -/
def evNode1488 : ℕ := precomputed% 2280 0x45f69473862a29ed
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1488)
    (fun v ↦ evenKernel.profStage1 v 1488) 1488)

/-- At `β = 1488π/3612`, the stored values `evNode1488` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1488_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1488)
      (fun v ↦ evenKernel.profStage1 v 1488) 1488 evNode1488 = true := by
  decide +kernel

/-- The packed values at the node `1489`. -/
def evNode1489 : ℕ := precomputed% 2280 0x5f6466317cecaedb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1489)
    (fun v ↦ evenKernel.profStage1 v 1489) 1489)

/-- At `β = 1489π/3612`, the stored values `evNode1489` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1489_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1489)
      (fun v ↦ evenKernel.profStage1 v 1489) 1489 evNode1489 = true := by
  decide +kernel

/-- The packed values at the node `1490`. -/
def evNode1490 : ℕ := precomputed% 2280 0xafc5e9483851e3ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1490)
    (fun v ↦ evenKernel.profStage1 v 1490) 1490)

/-- At `β = 1490π/3612`, the stored values `evNode1490` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1490_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1490)
      (fun v ↦ evenKernel.profStage1 v 1490) 1490 evNode1490 = true := by
  decide +kernel

/-- The packed values at the node `1491`. -/
def evNode1491 : ℕ := precomputed% 2280 0xa8c7e62f15b35ab6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1491)
    (fun v ↦ evenKernel.profStage1 v 1491) 1491)

/-- At `β = 1491π/3612`, the stored values `evNode1491` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1491_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1491)
      (fun v ↦ evenKernel.profStage1 v 1491) 1491 evNode1491 = true := by
  decide +kernel

/-- The packed values at the node `1492`. -/
def evNode1492 : ℕ := precomputed% 2280 0xe43968b52768a89a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1492)
    (fun v ↦ evenKernel.profStage1 v 1492) 1492)

/-- At `β = 1492π/3612`, the stored values `evNode1492` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1492_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1492)
      (fun v ↦ evenKernel.profStage1 v 1492) 1492 evNode1492 = true := by
  decide +kernel

/-- The packed values at the node `1493`. -/
def evNode1493 : ℕ := precomputed% 2280 0xdc9b8d5f5081dc5f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1493)
    (fun v ↦ evenKernel.profStage1 v 1493) 1493)

/-- At `β = 1493π/3612`, the stored values `evNode1493` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1493_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1493)
      (fun v ↦ evenKernel.profStage1 v 1493) 1493 evNode1493 = true := by
  decide +kernel

/-- The packed values at the node `1494`. -/
def evNode1494 : ℕ := precomputed% 2280 0x0a8090fa1dd26ecc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1494)
    (fun v ↦ evenKernel.profStage1 v 1494) 1494)

/-- At `β = 1494π/3612`, the stored values `evNode1494` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1494_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1494)
      (fun v ↦ evenKernel.profStage1 v 1494) 1494 evNode1494 = true := by
  decide +kernel

/-- The packed values at the node `1495`. -/
def evNode1495 : ℕ := precomputed% 2280 0x5669c3da60050144
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1495)
    (fun v ↦ evenKernel.profStage1 v 1495) 1495)

/-- At `β = 1495π/3612`, the stored values `evNode1495` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1495_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1495)
      (fun v ↦ evenKernel.profStage1 v 1495) 1495 evNode1495 = true := by
  decide +kernel

/-- The packed values at the node `1496`. -/
def evNode1496 : ℕ := precomputed% 2280 0x510c3a4c765932f7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1496)
    (fun v ↦ evenKernel.profStage1 v 1496) 1496)

/-- At `β = 1496π/3612`, the stored values `evNode1496` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1496_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1496)
      (fun v ↦ evenKernel.profStage1 v 1496) 1496 evNode1496 = true := by
  decide +kernel

/-- The packed values at the node `1497`. -/
def evNode1497 : ℕ := precomputed% 2280 0x8954f3407b4bd5c8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1497)
    (fun v ↦ evenKernel.profStage1 v 1497) 1497)

/-- At `β = 1497π/3612`, the stored values `evNode1497` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1497_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1497)
      (fun v ↦ evenKernel.profStage1 v 1497) 1497 evNode1497 = true := by
  decide +kernel

/-- The packed values at the node `1498`. -/
def evNode1498 : ℕ := precomputed% 2280 0x4dc53b773e89d213
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1498)
    (fun v ↦ evenKernel.profStage1 v 1498) 1498)

/-- At `β = 1498π/3612`, the stored values `evNode1498` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1498_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1498)
      (fun v ↦ evenKernel.profStage1 v 1498) 1498 evNode1498 = true := by
  decide +kernel

/-- The packed values at the node `1499`. -/
def evNode1499 : ℕ := precomputed% 2280 0xfaebe8d0d3734065
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1499)
    (fun v ↦ evenKernel.profStage1 v 1499) 1499)

/-- At `β = 1499π/3612`, the stored values `evNode1499` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1499_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1499)
      (fun v ↦ evenKernel.profStage1 v 1499) 1499 evNode1499 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
