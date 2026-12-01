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
# The even residual pairings at the nodes 1575 to 1599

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

/-- The packed values at the node `1575`. -/
def evNode1575 : ℕ := precomputed% 2280 0xcc6ad12991bfb082
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1575)
    (fun v ↦ evenKernel.profStage1 v 1575) 1575)

/-- At `β = 1575π/3612`, the stored values `evNode1575` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1575_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1575)
      (fun v ↦ evenKernel.profStage1 v 1575) 1575 evNode1575 = true := by
  decide +kernel

/-- The packed values at the node `1576`. -/
def evNode1576 : ℕ := precomputed% 2280 0x70c0243feb9a7dd7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1576)
    (fun v ↦ evenKernel.profStage1 v 1576) 1576)

/-- At `β = 1576π/3612`, the stored values `evNode1576` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1576_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1576)
      (fun v ↦ evenKernel.profStage1 v 1576) 1576 evNode1576 = true := by
  decide +kernel

/-- The packed values at the node `1577`. -/
def evNode1577 : ℕ := precomputed% 2280 0xe9e171cb24f93cf1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1577)
    (fun v ↦ evenKernel.profStage1 v 1577) 1577)

/-- At `β = 1577π/3612`, the stored values `evNode1577` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1577_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1577)
      (fun v ↦ evenKernel.profStage1 v 1577) 1577 evNode1577 = true := by
  decide +kernel

/-- The packed values at the node `1578`. -/
def evNode1578 : ℕ := precomputed% 2280 0x6b1b6b204833b3ac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1578)
    (fun v ↦ evenKernel.profStage1 v 1578) 1578)

/-- At `β = 1578π/3612`, the stored values `evNode1578` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1578_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1578)
      (fun v ↦ evenKernel.profStage1 v 1578) 1578 evNode1578 = true := by
  decide +kernel

/-- The packed values at the node `1579`. -/
def evNode1579 : ℕ := precomputed% 2280 0xd8466f049a5d0084
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1579)
    (fun v ↦ evenKernel.profStage1 v 1579) 1579)

/-- At `β = 1579π/3612`, the stored values `evNode1579` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1579_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1579)
      (fun v ↦ evenKernel.profStage1 v 1579) 1579 evNode1579 = true := by
  decide +kernel

/-- The packed values at the node `1580`. -/
def evNode1580 : ℕ := precomputed% 2280 0x41f51a0418b498a1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1580)
    (fun v ↦ evenKernel.profStage1 v 1580) 1580)

/-- At `β = 1580π/3612`, the stored values `evNode1580` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1580_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1580)
      (fun v ↦ evenKernel.profStage1 v 1580) 1580 evNode1580 = true := by
  decide +kernel

/-- The packed values at the node `1581`. -/
def evNode1581 : ℕ := precomputed% 2280 0x43276cd475408dc3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1581)
    (fun v ↦ evenKernel.profStage1 v 1581) 1581)

/-- At `β = 1581π/3612`, the stored values `evNode1581` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1581_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1581)
      (fun v ↦ evenKernel.profStage1 v 1581) 1581 evNode1581 = true := by
  decide +kernel

/-- The packed values at the node `1582`. -/
def evNode1582 : ℕ := precomputed% 2280 0xa53ef42831055c82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1582)
    (fun v ↦ evenKernel.profStage1 v 1582) 1582)

/-- At `β = 1582π/3612`, the stored values `evNode1582` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1582_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1582)
      (fun v ↦ evenKernel.profStage1 v 1582) 1582 evNode1582 = true := by
  decide +kernel

/-- The packed values at the node `1583`. -/
def evNode1583 : ℕ := precomputed% 2280 0xf12045149d6fb24d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1583)
    (fun v ↦ evenKernel.profStage1 v 1583) 1583)

/-- At `β = 1583π/3612`, the stored values `evNode1583` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1583_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1583)
      (fun v ↦ evenKernel.profStage1 v 1583) 1583 evNode1583 = true := by
  decide +kernel

/-- The packed values at the node `1584`. -/
def evNode1584 : ℕ := precomputed% 2280 0x41c17356a1f89da5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1584)
    (fun v ↦ evenKernel.profStage1 v 1584) 1584)

/-- At `β = 1584π/3612`, the stored values `evNode1584` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1584_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1584)
      (fun v ↦ evenKernel.profStage1 v 1584) 1584 evNode1584 = true := by
  decide +kernel

/-- The packed values at the node `1585`. -/
def evNode1585 : ℕ := precomputed% 2280 0x6d71629dd567b1b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1585)
    (fun v ↦ evenKernel.profStage1 v 1585) 1585)

/-- At `β = 1585π/3612`, the stored values `evNode1585` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1585_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1585)
      (fun v ↦ evenKernel.profStage1 v 1585) 1585 evNode1585 = true := by
  decide +kernel

/-- The packed values at the node `1586`. -/
def evNode1586 : ℕ := precomputed% 2280 0x77950bd9577c90c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1586)
    (fun v ↦ evenKernel.profStage1 v 1586) 1586)

/-- At `β = 1586π/3612`, the stored values `evNode1586` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1586_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1586)
      (fun v ↦ evenKernel.profStage1 v 1586) 1586 evNode1586 = true := by
  decide +kernel

/-- The packed values at the node `1587`. -/
def evNode1587 : ℕ := precomputed% 2280 0x113d5cad2324a196
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1587)
    (fun v ↦ evenKernel.profStage1 v 1587) 1587)

/-- At `β = 1587π/3612`, the stored values `evNode1587` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1587_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1587)
      (fun v ↦ evenKernel.profStage1 v 1587) 1587 evNode1587 = true := by
  decide +kernel

/-- The packed values at the node `1588`. -/
def evNode1588 : ℕ := precomputed% 2280 0x51777e31cf4f2a6f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1588)
    (fun v ↦ evenKernel.profStage1 v 1588) 1588)

/-- At `β = 1588π/3612`, the stored values `evNode1588` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1588_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1588)
      (fun v ↦ evenKernel.profStage1 v 1588) 1588 evNode1588 = true := by
  decide +kernel

/-- The packed values at the node `1589`. -/
def evNode1589 : ℕ := precomputed% 2280 0x0bfd1367ea3d0aa6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1589)
    (fun v ↦ evenKernel.profStage1 v 1589) 1589)

/-- At `β = 1589π/3612`, the stored values `evNode1589` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1589_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1589)
      (fun v ↦ evenKernel.profStage1 v 1589) 1589 evNode1589 = true := by
  decide +kernel

/-- The packed values at the node `1590`. -/
def evNode1590 : ℕ := precomputed% 2280 0x5b19e07945c38cbc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1590)
    (fun v ↦ evenKernel.profStage1 v 1590) 1590)

/-- At `β = 1590π/3612`, the stored values `evNode1590` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1590_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1590)
      (fun v ↦ evenKernel.profStage1 v 1590) 1590 evNode1590 = true := by
  decide +kernel

/-- The packed values at the node `1591`. -/
def evNode1591 : ℕ := precomputed% 2280 0xd2884eca5cfb9c88
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1591)
    (fun v ↦ evenKernel.profStage1 v 1591) 1591)

/-- At `β = 1591π/3612`, the stored values `evNode1591` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1591_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1591)
      (fun v ↦ evenKernel.profStage1 v 1591) 1591 evNode1591 = true := by
  decide +kernel

/-- The packed values at the node `1592`. -/
def evNode1592 : ℕ := precomputed% 2280 0xf6ac75aaf505c894
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1592)
    (fun v ↦ evenKernel.profStage1 v 1592) 1592)

/-- At `β = 1592π/3612`, the stored values `evNode1592` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1592_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1592)
      (fun v ↦ evenKernel.profStage1 v 1592) 1592 evNode1592 = true := by
  decide +kernel

/-- The packed values at the node `1593`. -/
def evNode1593 : ℕ := precomputed% 2280 0x3f8c254d5067b1a8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1593)
    (fun v ↦ evenKernel.profStage1 v 1593) 1593)

/-- At `β = 1593π/3612`, the stored values `evNode1593` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1593_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1593)
      (fun v ↦ evenKernel.profStage1 v 1593) 1593 evNode1593 = true := by
  decide +kernel

/-- The packed values at the node `1594`. -/
def evNode1594 : ℕ := precomputed% 2280 0x9de98f3ae9506604
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1594)
    (fun v ↦ evenKernel.profStage1 v 1594) 1594)

/-- At `β = 1594π/3612`, the stored values `evNode1594` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1594_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1594)
      (fun v ↦ evenKernel.profStage1 v 1594) 1594 evNode1594 = true := by
  decide +kernel

/-- The packed values at the node `1595`. -/
def evNode1595 : ℕ := precomputed% 2280 0x7898a1b3ccaf0368
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1595)
    (fun v ↦ evenKernel.profStage1 v 1595) 1595)

/-- At `β = 1595π/3612`, the stored values `evNode1595` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1595_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1595)
      (fun v ↦ evenKernel.profStage1 v 1595) 1595 evNode1595 = true := by
  decide +kernel

/-- The packed values at the node `1596`. -/
def evNode1596 : ℕ := precomputed% 2280 0x74eac9ebaf335ca4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1596)
    (fun v ↦ evenKernel.profStage1 v 1596) 1596)

/-- At `β = 1596π/3612`, the stored values `evNode1596` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1596_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1596)
      (fun v ↦ evenKernel.profStage1 v 1596) 1596 evNode1596 = true := by
  decide +kernel

/-- The packed values at the node `1597`. -/
def evNode1597 : ℕ := precomputed% 2280 0x0e9b9243c8d552d0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1597)
    (fun v ↦ evenKernel.profStage1 v 1597) 1597)

/-- At `β = 1597π/3612`, the stored values `evNode1597` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1597_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1597)
      (fun v ↦ evenKernel.profStage1 v 1597) 1597 evNode1597 = true := by
  decide +kernel

/-- The packed values at the node `1598`. -/
def evNode1598 : ℕ := precomputed% 2280 0x9e5635e2d28260b4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1598)
    (fun v ↦ evenKernel.profStage1 v 1598) 1598)

/-- At `β = 1598π/3612`, the stored values `evNode1598` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1598_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1598)
      (fun v ↦ evenKernel.profStage1 v 1598) 1598 evNode1598 = true := by
  decide +kernel

/-- The packed values at the node `1599`. -/
def evNode1599 : ℕ := precomputed% 2280 0x5b8fec5563724389
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1599)
    (fun v ↦ evenKernel.profStage1 v 1599) 1599)

/-- At `β = 1599π/3612`, the stored values `evNode1599` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1599_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1599)
      (fun v ↦ evenKernel.profStage1 v 1599) 1599 evNode1599 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
