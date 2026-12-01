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
# The even residual pairings at the nodes 1525 to 1549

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

/-- The packed values at the node `1525`. -/
def evNode1525 : ℕ := precomputed% 2280 0x2e46766bee92a999
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1525)
    (fun v ↦ evenKernel.profStage1 v 1525) 1525)

/-- At `β = 1525π/3612`, the stored values `evNode1525` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1525_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1525)
      (fun v ↦ evenKernel.profStage1 v 1525) 1525 evNode1525 = true := by
  decide +kernel

/-- The packed values at the node `1526`. -/
def evNode1526 : ℕ := precomputed% 2280 0xe43fdc7468954308
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1526)
    (fun v ↦ evenKernel.profStage1 v 1526) 1526)

/-- At `β = 1526π/3612`, the stored values `evNode1526` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1526_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1526)
      (fun v ↦ evenKernel.profStage1 v 1526) 1526 evNode1526 = true := by
  decide +kernel

/-- The packed values at the node `1527`. -/
def evNode1527 : ℕ := precomputed% 2280 0xf5c3b2e932069625
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1527)
    (fun v ↦ evenKernel.profStage1 v 1527) 1527)

/-- At `β = 1527π/3612`, the stored values `evNode1527` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1527_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1527)
      (fun v ↦ evenKernel.profStage1 v 1527) 1527 evNode1527 = true := by
  decide +kernel

/-- The packed values at the node `1528`. -/
def evNode1528 : ℕ := precomputed% 2280 0x8abc89993f08b87d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1528)
    (fun v ↦ evenKernel.profStage1 v 1528) 1528)

/-- At `β = 1528π/3612`, the stored values `evNode1528` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1528_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1528)
      (fun v ↦ evenKernel.profStage1 v 1528) 1528 evNode1528 = true := by
  decide +kernel

/-- The packed values at the node `1529`. -/
def evNode1529 : ℕ := precomputed% 2280 0x1e94699743d73146
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1529)
    (fun v ↦ evenKernel.profStage1 v 1529) 1529)

/-- At `β = 1529π/3612`, the stored values `evNode1529` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1529_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1529)
      (fun v ↦ evenKernel.profStage1 v 1529) 1529 evNode1529 = true := by
  decide +kernel

/-- The packed values at the node `1530`. -/
def evNode1530 : ℕ := precomputed% 2280 0xa8fd0d3cccca50de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1530)
    (fun v ↦ evenKernel.profStage1 v 1530) 1530)

/-- At `β = 1530π/3612`, the stored values `evNode1530` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1530_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1530)
      (fun v ↦ evenKernel.profStage1 v 1530) 1530 evNode1530 = true := by
  decide +kernel

/-- The packed values at the node `1531`. -/
def evNode1531 : ℕ := precomputed% 2280 0xa2999349dff31e39
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1531)
    (fun v ↦ evenKernel.profStage1 v 1531) 1531)

/-- At `β = 1531π/3612`, the stored values `evNode1531` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1531_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1531)
      (fun v ↦ evenKernel.profStage1 v 1531) 1531 evNode1531 = true := by
  decide +kernel

/-- The packed values at the node `1532`. -/
def evNode1532 : ℕ := precomputed% 2280 0x2c121139103f4e71
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1532)
    (fun v ↦ evenKernel.profStage1 v 1532) 1532)

/-- At `β = 1532π/3612`, the stored values `evNode1532` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1532_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1532)
      (fun v ↦ evenKernel.profStage1 v 1532) 1532 evNode1532 = true := by
  decide +kernel

/-- The packed values at the node `1533`. -/
def evNode1533 : ℕ := precomputed% 2280 0xef3aec5f79543f6e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1533)
    (fun v ↦ evenKernel.profStage1 v 1533) 1533)

/-- At `β = 1533π/3612`, the stored values `evNode1533` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1533_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1533)
      (fun v ↦ evenKernel.profStage1 v 1533) 1533 evNode1533 = true := by
  decide +kernel

/-- The packed values at the node `1534`. -/
def evNode1534 : ℕ := precomputed% 2280 0x8e7bfd1e320a2eb6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1534)
    (fun v ↦ evenKernel.profStage1 v 1534) 1534)

/-- At `β = 1534π/3612`, the stored values `evNode1534` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1534_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1534)
      (fun v ↦ evenKernel.profStage1 v 1534) 1534 evNode1534 = true := by
  decide +kernel

/-- The packed values at the node `1535`. -/
def evNode1535 : ℕ := precomputed% 2280 0x433957325fb66404
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1535)
    (fun v ↦ evenKernel.profStage1 v 1535) 1535)

/-- At `β = 1535π/3612`, the stored values `evNode1535` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1535_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1535)
      (fun v ↦ evenKernel.profStage1 v 1535) 1535 evNode1535 = true := by
  decide +kernel

/-- The packed values at the node `1536`. -/
def evNode1536 : ℕ := precomputed% 2280 0xffa2d0f989115624
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1536)
    (fun v ↦ evenKernel.profStage1 v 1536) 1536)

/-- At `β = 1536π/3612`, the stored values `evNode1536` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1536_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1536)
      (fun v ↦ evenKernel.profStage1 v 1536) 1536 evNode1536 = true := by
  decide +kernel

/-- The packed values at the node `1537`. -/
def evNode1537 : ℕ := precomputed% 2280 0xcf5f7d1f4afb67e6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1537)
    (fun v ↦ evenKernel.profStage1 v 1537) 1537)

/-- At `β = 1537π/3612`, the stored values `evNode1537` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1537_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1537)
      (fun v ↦ evenKernel.profStage1 v 1537) 1537 evNode1537 = true := by
  decide +kernel

/-- The packed values at the node `1538`. -/
def evNode1538 : ℕ := precomputed% 2280 0xc27c404fc767c609
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1538)
    (fun v ↦ evenKernel.profStage1 v 1538) 1538)

/-- At `β = 1538π/3612`, the stored values `evNode1538` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1538_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1538)
      (fun v ↦ evenKernel.profStage1 v 1538) 1538 evNode1538 = true := by
  decide +kernel

/-- The packed values at the node `1539`. -/
def evNode1539 : ℕ := precomputed% 2280 0x5189c946e5e01ed5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1539)
    (fun v ↦ evenKernel.profStage1 v 1539) 1539)

/-- At `β = 1539π/3612`, the stored values `evNode1539` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1539_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1539)
      (fun v ↦ evenKernel.profStage1 v 1539) 1539 evNode1539 = true := by
  decide +kernel

/-- The packed values at the node `1540`. -/
def evNode1540 : ℕ := precomputed% 2280 0x2426ac183c972c4c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1540)
    (fun v ↦ evenKernel.profStage1 v 1540) 1540)

/-- At `β = 1540π/3612`, the stored values `evNode1540` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1540_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1540)
      (fun v ↦ evenKernel.profStage1 v 1540) 1540 evNode1540 = true := by
  decide +kernel

/-- The packed values at the node `1541`. -/
def evNode1541 : ℕ := precomputed% 2280 0x4a4670e6d3c844f3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1541)
    (fun v ↦ evenKernel.profStage1 v 1541) 1541)

/-- At `β = 1541π/3612`, the stored values `evNode1541` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1541_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1541)
      (fun v ↦ evenKernel.profStage1 v 1541) 1541 evNode1541 = true := by
  decide +kernel

/-- The packed values at the node `1542`. -/
def evNode1542 : ℕ := precomputed% 2280 0xc66f3343647befba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1542)
    (fun v ↦ evenKernel.profStage1 v 1542) 1542)

/-- At `β = 1542π/3612`, the stored values `evNode1542` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1542_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1542)
      (fun v ↦ evenKernel.profStage1 v 1542) 1542 evNode1542 = true := by
  decide +kernel

/-- The packed values at the node `1543`. -/
def evNode1543 : ℕ := precomputed% 2280 0x309e9c657fb75fc3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1543)
    (fun v ↦ evenKernel.profStage1 v 1543) 1543)

/-- At `β = 1543π/3612`, the stored values `evNode1543` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1543_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1543)
      (fun v ↦ evenKernel.profStage1 v 1543) 1543 evNode1543 = true := by
  decide +kernel

/-- The packed values at the node `1544`. -/
def evNode1544 : ℕ := precomputed% 2280 0x79c125f071876277
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1544)
    (fun v ↦ evenKernel.profStage1 v 1544) 1544)

/-- At `β = 1544π/3612`, the stored values `evNode1544` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1544_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1544)
      (fun v ↦ evenKernel.profStage1 v 1544) 1544 evNode1544 = true := by
  decide +kernel

/-- The packed values at the node `1545`. -/
def evNode1545 : ℕ := precomputed% 2280 0x9b110004600dac4d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1545)
    (fun v ↦ evenKernel.profStage1 v 1545) 1545)

/-- At `β = 1545π/3612`, the stored values `evNode1545` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1545_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1545)
      (fun v ↦ evenKernel.profStage1 v 1545) 1545 evNode1545 = true := by
  decide +kernel

/-- The packed values at the node `1546`. -/
def evNode1546 : ℕ := precomputed% 2280 0xe962e20acd787080
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1546)
    (fun v ↦ evenKernel.profStage1 v 1546) 1546)

/-- At `β = 1546π/3612`, the stored values `evNode1546` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1546_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1546)
      (fun v ↦ evenKernel.profStage1 v 1546) 1546 evNode1546 = true := by
  decide +kernel

/-- The packed values at the node `1547`. -/
def evNode1547 : ℕ := precomputed% 2280 0x69e0a6618dbc2fdd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1547)
    (fun v ↦ evenKernel.profStage1 v 1547) 1547)

/-- At `β = 1547π/3612`, the stored values `evNode1547` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1547_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1547)
      (fun v ↦ evenKernel.profStage1 v 1547) 1547 evNode1547 = true := by
  decide +kernel

/-- The packed values at the node `1548`. -/
def evNode1548 : ℕ := precomputed% 2280 0x806029f37851a826
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1548)
    (fun v ↦ evenKernel.profStage1 v 1548) 1548)

/-- At `β = 1548π/3612`, the stored values `evNode1548` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1548_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1548)
      (fun v ↦ evenKernel.profStage1 v 1548) 1548 evNode1548 = true := by
  decide +kernel

/-- The packed values at the node `1549`. -/
def evNode1549 : ℕ := precomputed% 2280 0x0edb17e5cadd7026
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1549)
    (fun v ↦ evenKernel.profStage1 v 1549) 1549)

/-- At `β = 1549π/3612`, the stored values `evNode1549` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1549_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1549)
      (fun v ↦ evenKernel.profStage1 v 1549) 1549 evNode1549 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
