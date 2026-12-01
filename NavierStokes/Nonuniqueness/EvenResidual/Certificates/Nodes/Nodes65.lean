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
# The even residual pairings at the nodes 1625 to 1649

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

/-- The packed values at the node `1625`. -/
def evNode1625 : ℕ := precomputed% 2280 0x14ea9845cf6fa40c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1625)
    (fun v ↦ evenKernel.profStage1 v 1625) 1625)

/-- At `β = 1625π/3612`, the stored values `evNode1625` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1625_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1625)
      (fun v ↦ evenKernel.profStage1 v 1625) 1625 evNode1625 = true := by
  decide +kernel

/-- The packed values at the node `1626`. -/
def evNode1626 : ℕ := precomputed% 2280 0x2e38cf879094a839
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1626)
    (fun v ↦ evenKernel.profStage1 v 1626) 1626)

/-- At `β = 1626π/3612`, the stored values `evNode1626` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1626_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1626)
      (fun v ↦ evenKernel.profStage1 v 1626) 1626 evNode1626 = true := by
  decide +kernel

/-- The packed values at the node `1627`. -/
def evNode1627 : ℕ := precomputed% 2280 0xfff5312f8091ee13
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1627)
    (fun v ↦ evenKernel.profStage1 v 1627) 1627)

/-- At `β = 1627π/3612`, the stored values `evNode1627` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1627_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1627)
      (fun v ↦ evenKernel.profStage1 v 1627) 1627 evNode1627 = true := by
  decide +kernel

/-- The packed values at the node `1628`. -/
def evNode1628 : ℕ := precomputed% 2280 0xb2aeed6754905acd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1628)
    (fun v ↦ evenKernel.profStage1 v 1628) 1628)

/-- At `β = 1628π/3612`, the stored values `evNode1628` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1628_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1628)
      (fun v ↦ evenKernel.profStage1 v 1628) 1628 evNode1628 = true := by
  decide +kernel

/-- The packed values at the node `1629`. -/
def evNode1629 : ℕ := precomputed% 2280 0x4658a2351687fdd7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1629)
    (fun v ↦ evenKernel.profStage1 v 1629) 1629)

/-- At `β = 1629π/3612`, the stored values `evNode1629` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1629_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1629)
      (fun v ↦ evenKernel.profStage1 v 1629) 1629 evNode1629 = true := by
  decide +kernel

/-- The packed values at the node `1630`. -/
def evNode1630 : ℕ := precomputed% 2280 0xd9b33e35ec465cfa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1630)
    (fun v ↦ evenKernel.profStage1 v 1630) 1630)

/-- At `β = 1630π/3612`, the stored values `evNode1630` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1630_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1630)
      (fun v ↦ evenKernel.profStage1 v 1630) 1630 evNode1630 = true := by
  decide +kernel

/-- The packed values at the node `1631`. -/
def evNode1631 : ℕ := precomputed% 2280 0x7b59b7d237abb62c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1631)
    (fun v ↦ evenKernel.profStage1 v 1631) 1631)

/-- At `β = 1631π/3612`, the stored values `evNode1631` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1631_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1631)
      (fun v ↦ evenKernel.profStage1 v 1631) 1631 evNode1631 = true := by
  decide +kernel

/-- The packed values at the node `1632`. -/
def evNode1632 : ℕ := precomputed% 2280 0xeebfd7b9a4e84a50
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1632)
    (fun v ↦ evenKernel.profStage1 v 1632) 1632)

/-- At `β = 1632π/3612`, the stored values `evNode1632` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1632_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1632)
      (fun v ↦ evenKernel.profStage1 v 1632) 1632 evNode1632 = true := by
  decide +kernel

/-- The packed values at the node `1633`. -/
def evNode1633 : ℕ := precomputed% 2280 0x92226c64a9e461a5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1633)
    (fun v ↦ evenKernel.profStage1 v 1633) 1633)

/-- At `β = 1633π/3612`, the stored values `evNode1633` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1633_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1633)
      (fun v ↦ evenKernel.profStage1 v 1633) 1633 evNode1633 = true := by
  decide +kernel

/-- The packed values at the node `1634`. -/
def evNode1634 : ℕ := precomputed% 2280 0xcbee54233f9bf46a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1634)
    (fun v ↦ evenKernel.profStage1 v 1634) 1634)

/-- At `β = 1634π/3612`, the stored values `evNode1634` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1634_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1634)
      (fun v ↦ evenKernel.profStage1 v 1634) 1634 evNode1634 = true := by
  decide +kernel

/-- The packed values at the node `1635`. -/
def evNode1635 : ℕ := precomputed% 2280 0xe73fc82eb25aced5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1635)
    (fun v ↦ evenKernel.profStage1 v 1635) 1635)

/-- At `β = 1635π/3612`, the stored values `evNode1635` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1635_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1635)
      (fun v ↦ evenKernel.profStage1 v 1635) 1635 evNode1635 = true := by
  decide +kernel

/-- The packed values at the node `1636`. -/
def evNode1636 : ℕ := precomputed% 2280 0xd44b1dcd534e8f6d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1636)
    (fun v ↦ evenKernel.profStage1 v 1636) 1636)

/-- At `β = 1636π/3612`, the stored values `evNode1636` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1636_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1636)
      (fun v ↦ evenKernel.profStage1 v 1636) 1636 evNode1636 = true := by
  decide +kernel

/-- The packed values at the node `1637`. -/
def evNode1637 : ℕ := precomputed% 2280 0x0625c0de7482afae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1637)
    (fun v ↦ evenKernel.profStage1 v 1637) 1637)

/-- At `β = 1637π/3612`, the stored values `evNode1637` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1637_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1637)
      (fun v ↦ evenKernel.profStage1 v 1637) 1637 evNode1637 = true := by
  decide +kernel

/-- The packed values at the node `1638`. -/
def evNode1638 : ℕ := precomputed% 2280 0x7fc066adeb5842c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1638)
    (fun v ↦ evenKernel.profStage1 v 1638) 1638)

/-- At `β = 1638π/3612`, the stored values `evNode1638` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1638_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1638)
      (fun v ↦ evenKernel.profStage1 v 1638) 1638 evNode1638 = true := by
  decide +kernel

/-- The packed values at the node `1639`. -/
def evNode1639 : ℕ := precomputed% 2280 0xa1f27f06dc2e1c59
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1639)
    (fun v ↦ evenKernel.profStage1 v 1639) 1639)

/-- At `β = 1639π/3612`, the stored values `evNode1639` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1639_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1639)
      (fun v ↦ evenKernel.profStage1 v 1639) 1639 evNode1639 = true := by
  decide +kernel

/-- The packed values at the node `1640`. -/
def evNode1640 : ℕ := precomputed% 2280 0xd51f77ed3b4be6fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1640)
    (fun v ↦ evenKernel.profStage1 v 1640) 1640)

/-- At `β = 1640π/3612`, the stored values `evNode1640` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1640_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1640)
      (fun v ↦ evenKernel.profStage1 v 1640) 1640 evNode1640 = true := by
  decide +kernel

/-- The packed values at the node `1641`. -/
def evNode1641 : ℕ := precomputed% 2280 0x37eab0ff897ce0d1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1641)
    (fun v ↦ evenKernel.profStage1 v 1641) 1641)

/-- At `β = 1641π/3612`, the stored values `evNode1641` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1641_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1641)
      (fun v ↦ evenKernel.profStage1 v 1641) 1641 evNode1641 = true := by
  decide +kernel

/-- The packed values at the node `1642`. -/
def evNode1642 : ℕ := precomputed% 2280 0x63bb5114a260f4fe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1642)
    (fun v ↦ evenKernel.profStage1 v 1642) 1642)

/-- At `β = 1642π/3612`, the stored values `evNode1642` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1642_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1642)
      (fun v ↦ evenKernel.profStage1 v 1642) 1642 evNode1642 = true := by
  decide +kernel

/-- The packed values at the node `1643`. -/
def evNode1643 : ℕ := precomputed% 2280 0x0fd5b978ba840480
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1643)
    (fun v ↦ evenKernel.profStage1 v 1643) 1643)

/-- At `β = 1643π/3612`, the stored values `evNode1643` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1643_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1643)
      (fun v ↦ evenKernel.profStage1 v 1643) 1643 evNode1643 = true := by
  decide +kernel

/-- The packed values at the node `1644`. -/
def evNode1644 : ℕ := precomputed% 2280 0x104fb41c00016d91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1644)
    (fun v ↦ evenKernel.profStage1 v 1644) 1644)

/-- At `β = 1644π/3612`, the stored values `evNode1644` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1644_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1644)
      (fun v ↦ evenKernel.profStage1 v 1644) 1644 evNode1644 = true := by
  decide +kernel

/-- The packed values at the node `1645`. -/
def evNode1645 : ℕ := precomputed% 2280 0x274ea825c855e5f2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1645)
    (fun v ↦ evenKernel.profStage1 v 1645) 1645)

/-- At `β = 1645π/3612`, the stored values `evNode1645` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1645_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1645)
      (fun v ↦ evenKernel.profStage1 v 1645) 1645 evNode1645 = true := by
  decide +kernel

/-- The packed values at the node `1646`. -/
def evNode1646 : ℕ := precomputed% 2280 0x27efb060818a9a8b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1646)
    (fun v ↦ evenKernel.profStage1 v 1646) 1646)

/-- At `β = 1646π/3612`, the stored values `evNode1646` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1646_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1646)
      (fun v ↦ evenKernel.profStage1 v 1646) 1646 evNode1646 = true := by
  decide +kernel

/-- The packed values at the node `1647`. -/
def evNode1647 : ℕ := precomputed% 2280 0x0d1259f3101e66c3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1647)
    (fun v ↦ evenKernel.profStage1 v 1647) 1647)

/-- At `β = 1647π/3612`, the stored values `evNode1647` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1647_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1647)
      (fun v ↦ evenKernel.profStage1 v 1647) 1647 evNode1647 = true := by
  decide +kernel

/-- The packed values at the node `1648`. -/
def evNode1648 : ℕ := precomputed% 2280 0x0a47a6bba9b86f91
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1648)
    (fun v ↦ evenKernel.profStage1 v 1648) 1648)

/-- At `β = 1648π/3612`, the stored values `evNode1648` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1648_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1648)
      (fun v ↦ evenKernel.profStage1 v 1648) 1648 evNode1648 = true := by
  decide +kernel

/-- The packed values at the node `1649`. -/
def evNode1649 : ℕ := precomputed% 2280 0x332a908d6e14a5ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1649)
    (fun v ↦ evenKernel.profStage1 v 1649) 1649)

/-- At `β = 1649π/3612`, the stored values `evNode1649` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1649_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1649)
      (fun v ↦ evenKernel.profStage1 v 1649) 1649 evNode1649 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
