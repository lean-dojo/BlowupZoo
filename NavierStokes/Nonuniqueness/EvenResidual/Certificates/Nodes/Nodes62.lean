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
# The even residual pairings at the nodes 1550 to 1574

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

/-- The packed values at the node `1550`. -/
def evNode1550 : ℕ := precomputed% 2280 0x5d5ea924f1ba6288
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1550)
    (fun v ↦ evenKernel.profStage1 v 1550) 1550)

/-- At `β = 1550π/3612`, the stored values `evNode1550` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1550_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1550)
      (fun v ↦ evenKernel.profStage1 v 1550) 1550 evNode1550 = true := by
  decide +kernel

/-- The packed values at the node `1551`. -/
def evNode1551 : ℕ := precomputed% 2280 0x8fbd62bebb398571
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1551)
    (fun v ↦ evenKernel.profStage1 v 1551) 1551)

/-- At `β = 1551π/3612`, the stored values `evNode1551` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1551_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1551)
      (fun v ↦ evenKernel.profStage1 v 1551) 1551 evNode1551 = true := by
  decide +kernel

/-- The packed values at the node `1552`. -/
def evNode1552 : ℕ := precomputed% 2280 0xc6fdf2fb68b8ddb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1552)
    (fun v ↦ evenKernel.profStage1 v 1552) 1552)

/-- At `β = 1552π/3612`, the stored values `evNode1552` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1552_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1552)
      (fun v ↦ evenKernel.profStage1 v 1552) 1552 evNode1552 = true := by
  decide +kernel

/-- The packed values at the node `1553`. -/
def evNode1553 : ℕ := precomputed% 2280 0x8577c6bfb10d5d49
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1553)
    (fun v ↦ evenKernel.profStage1 v 1553) 1553)

/-- At `β = 1553π/3612`, the stored values `evNode1553` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1553_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1553)
      (fun v ↦ evenKernel.profStage1 v 1553) 1553 evNode1553 = true := by
  decide +kernel

/-- The packed values at the node `1554`. -/
def evNode1554 : ℕ := precomputed% 2280 0x8f99a784a8bb010b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1554)
    (fun v ↦ evenKernel.profStage1 v 1554) 1554)

/-- At `β = 1554π/3612`, the stored values `evNode1554` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1554_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1554)
      (fun v ↦ evenKernel.profStage1 v 1554) 1554 evNode1554 = true := by
  decide +kernel

/-- The packed values at the node `1555`. -/
def evNode1555 : ℕ := precomputed% 2280 0xb3f77aa9ac497acf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1555)
    (fun v ↦ evenKernel.profStage1 v 1555) 1555)

/-- At `β = 1555π/3612`, the stored values `evNode1555` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1555_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1555)
      (fun v ↦ evenKernel.profStage1 v 1555) 1555 evNode1555 = true := by
  decide +kernel

/-- The packed values at the node `1556`. -/
def evNode1556 : ℕ := precomputed% 2280 0x22cb36cb802b0ec5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1556)
    (fun v ↦ evenKernel.profStage1 v 1556) 1556)

/-- At `β = 1556π/3612`, the stored values `evNode1556` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1556_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1556)
      (fun v ↦ evenKernel.profStage1 v 1556) 1556 evNode1556 = true := by
  decide +kernel

/-- The packed values at the node `1557`. -/
def evNode1557 : ℕ := precomputed% 2280 0x1e17ae55a1951cd2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1557)
    (fun v ↦ evenKernel.profStage1 v 1557) 1557)

/-- At `β = 1557π/3612`, the stored values `evNode1557` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1557_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1557)
      (fun v ↦ evenKernel.profStage1 v 1557) 1557 evNode1557 = true := by
  decide +kernel

/-- The packed values at the node `1558`. -/
def evNode1558 : ℕ := precomputed% 2280 0x7fbea421f7fd28ed
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1558)
    (fun v ↦ evenKernel.profStage1 v 1558) 1558)

/-- At `β = 1558π/3612`, the stored values `evNode1558` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1558_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1558)
      (fun v ↦ evenKernel.profStage1 v 1558) 1558 evNode1558 = true := by
  decide +kernel

/-- The packed values at the node `1559`. -/
def evNode1559 : ℕ := precomputed% 2280 0x0ac12268d51bafdf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1559)
    (fun v ↦ evenKernel.profStage1 v 1559) 1559)

/-- At `β = 1559π/3612`, the stored values `evNode1559` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1559_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1559)
      (fun v ↦ evenKernel.profStage1 v 1559) 1559 evNode1559 = true := by
  decide +kernel

/-- The packed values at the node `1560`. -/
def evNode1560 : ℕ := precomputed% 2280 0x432ef2aa4f869e7b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1560)
    (fun v ↦ evenKernel.profStage1 v 1560) 1560)

/-- At `β = 1560π/3612`, the stored values `evNode1560` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1560_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1560)
      (fun v ↦ evenKernel.profStage1 v 1560) 1560 evNode1560 = true := by
  decide +kernel

/-- The packed values at the node `1561`. -/
def evNode1561 : ℕ := precomputed% 2280 0x047e062d992a9471
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1561)
    (fun v ↦ evenKernel.profStage1 v 1561) 1561)

/-- At `β = 1561π/3612`, the stored values `evNode1561` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1561_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1561)
      (fun v ↦ evenKernel.profStage1 v 1561) 1561 evNode1561 = true := by
  decide +kernel

/-- The packed values at the node `1562`. -/
def evNode1562 : ℕ := precomputed% 2280 0x67320d35602ef8fd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1562)
    (fun v ↦ evenKernel.profStage1 v 1562) 1562)

/-- At `β = 1562π/3612`, the stored values `evNode1562` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1562_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1562)
      (fun v ↦ evenKernel.profStage1 v 1562) 1562 evNode1562 = true := by
  decide +kernel

/-- The packed values at the node `1563`. -/
def evNode1563 : ℕ := precomputed% 2280 0x543d92905fcee36d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1563)
    (fun v ↦ evenKernel.profStage1 v 1563) 1563)

/-- At `β = 1563π/3612`, the stored values `evNode1563` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1563_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1563)
      (fun v ↦ evenKernel.profStage1 v 1563) 1563 evNode1563 = true := by
  decide +kernel

/-- The packed values at the node `1564`. -/
def evNode1564 : ℕ := precomputed% 2280 0x243da85d39c69800
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1564)
    (fun v ↦ evenKernel.profStage1 v 1564) 1564)

/-- At `β = 1564π/3612`, the stored values `evNode1564` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1564_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1564)
      (fun v ↦ evenKernel.profStage1 v 1564) 1564 evNode1564 = true := by
  decide +kernel

/-- The packed values at the node `1565`. -/
def evNode1565 : ℕ := precomputed% 2280 0x2725c688d6ff58ce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1565)
    (fun v ↦ evenKernel.profStage1 v 1565) 1565)

/-- At `β = 1565π/3612`, the stored values `evNode1565` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1565_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1565)
      (fun v ↦ evenKernel.profStage1 v 1565) 1565 evNode1565 = true := by
  decide +kernel

/-- The packed values at the node `1566`. -/
def evNode1566 : ℕ := precomputed% 2280 0x38041e96ae4f00fa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1566)
    (fun v ↦ evenKernel.profStage1 v 1566) 1566)

/-- At `β = 1566π/3612`, the stored values `evNode1566` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1566_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1566)
      (fun v ↦ evenKernel.profStage1 v 1566) 1566 evNode1566 = true := by
  decide +kernel

/-- The packed values at the node `1567`. -/
def evNode1567 : ℕ := precomputed% 2280 0xd110ab5df21bc867
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1567)
    (fun v ↦ evenKernel.profStage1 v 1567) 1567)

/-- At `β = 1567π/3612`, the stored values `evNode1567` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1567_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1567)
      (fun v ↦ evenKernel.profStage1 v 1567) 1567 evNode1567 = true := by
  decide +kernel

/-- The packed values at the node `1568`. -/
def evNode1568 : ℕ := precomputed% 2280 0xad84a4200f1f2edb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1568)
    (fun v ↦ evenKernel.profStage1 v 1568) 1568)

/-- At `β = 1568π/3612`, the stored values `evNode1568` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1568_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1568)
      (fun v ↦ evenKernel.profStage1 v 1568) 1568 evNode1568 = true := by
  decide +kernel

/-- The packed values at the node `1569`. -/
def evNode1569 : ℕ := precomputed% 2280 0x62906e876991942e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1569)
    (fun v ↦ evenKernel.profStage1 v 1569) 1569)

/-- At `β = 1569π/3612`, the stored values `evNode1569` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1569_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1569)
      (fun v ↦ evenKernel.profStage1 v 1569) 1569 evNode1569 = true := by
  decide +kernel

/-- The packed values at the node `1570`. -/
def evNode1570 : ℕ := precomputed% 2280 0xd1ff11d173c7626a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1570)
    (fun v ↦ evenKernel.profStage1 v 1570) 1570)

/-- At `β = 1570π/3612`, the stored values `evNode1570` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1570_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1570)
      (fun v ↦ evenKernel.profStage1 v 1570) 1570 evNode1570 = true := by
  decide +kernel

/-- The packed values at the node `1571`. -/
def evNode1571 : ℕ := precomputed% 2280 0xc916ff60b608f6d7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1571)
    (fun v ↦ evenKernel.profStage1 v 1571) 1571)

/-- At `β = 1571π/3612`, the stored values `evNode1571` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1571_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1571)
      (fun v ↦ evenKernel.profStage1 v 1571) 1571 evNode1571 = true := by
  decide +kernel

/-- The packed values at the node `1572`. -/
def evNode1572 : ℕ := precomputed% 2280 0x232b4bc7a7488a83
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1572)
    (fun v ↦ evenKernel.profStage1 v 1572) 1572)

/-- At `β = 1572π/3612`, the stored values `evNode1572` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1572_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1572)
      (fun v ↦ evenKernel.profStage1 v 1572) 1572 evNode1572 = true := by
  decide +kernel

/-- The packed values at the node `1573`. -/
def evNode1573 : ℕ := precomputed% 2280 0x679b3e1eb3b5c805
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1573)
    (fun v ↦ evenKernel.profStage1 v 1573) 1573)

/-- At `β = 1573π/3612`, the stored values `evNode1573` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1573_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1573)
      (fun v ↦ evenKernel.profStage1 v 1573) 1573 evNode1573 = true := by
  decide +kernel

/-- The packed values at the node `1574`. -/
def evNode1574 : ℕ := precomputed% 2280 0x4b488e1eab5c9c74
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1574)
    (fun v ↦ evenKernel.profStage1 v 1574) 1574)

/-- At `β = 1574π/3612`, the stored values `evNode1574` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1574_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1574)
      (fun v ↦ evenKernel.profStage1 v 1574) 1574 evNode1574 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
