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
# The even residual pairings at the nodes 1675 to 1699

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

/-- The packed values at the node `1675`. -/
def evNode1675 : ℕ := precomputed% 2280 0x8f34fc4ba5c29c63
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1675)
    (fun v ↦ evenKernel.profStage1 v 1675) 1675)

/-- At `β = 1675π/3612`, the stored values `evNode1675` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1675_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1675)
      (fun v ↦ evenKernel.profStage1 v 1675) 1675 evNode1675 = true := by
  decide +kernel

/-- The packed values at the node `1676`. -/
def evNode1676 : ℕ := precomputed% 2280 0xdf3bd76772ac745b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1676)
    (fun v ↦ evenKernel.profStage1 v 1676) 1676)

/-- At `β = 1676π/3612`, the stored values `evNode1676` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1676_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1676)
      (fun v ↦ evenKernel.profStage1 v 1676) 1676 evNode1676 = true := by
  decide +kernel

/-- The packed values at the node `1677`. -/
def evNode1677 : ℕ := precomputed% 2280 0xf9be8524b1bec99e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1677)
    (fun v ↦ evenKernel.profStage1 v 1677) 1677)

/-- At `β = 1677π/3612`, the stored values `evNode1677` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1677_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1677)
      (fun v ↦ evenKernel.profStage1 v 1677) 1677 evNode1677 = true := by
  decide +kernel

/-- The packed values at the node `1678`. -/
def evNode1678 : ℕ := precomputed% 2280 0x47df9178af5ec129
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1678)
    (fun v ↦ evenKernel.profStage1 v 1678) 1678)

/-- At `β = 1678π/3612`, the stored values `evNode1678` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1678_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1678)
      (fun v ↦ evenKernel.profStage1 v 1678) 1678 evNode1678 = true := by
  decide +kernel

/-- The packed values at the node `1679`. -/
def evNode1679 : ℕ := precomputed% 2280 0x3a4249b172935c82
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1679)
    (fun v ↦ evenKernel.profStage1 v 1679) 1679)

/-- At `β = 1679π/3612`, the stored values `evNode1679` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1679_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1679)
      (fun v ↦ evenKernel.profStage1 v 1679) 1679 evNode1679 = true := by
  decide +kernel

/-- The packed values at the node `1680`. -/
def evNode1680 : ℕ := precomputed% 2280 0x9e2e95ec755deded
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1680)
    (fun v ↦ evenKernel.profStage1 v 1680) 1680)

/-- At `β = 1680π/3612`, the stored values `evNode1680` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1680_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1680)
      (fun v ↦ evenKernel.profStage1 v 1680) 1680 evNode1680 = true := by
  decide +kernel

/-- The packed values at the node `1681`. -/
def evNode1681 : ℕ := precomputed% 2280 0x2d038a1db366de65
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1681)
    (fun v ↦ evenKernel.profStage1 v 1681) 1681)

/-- At `β = 1681π/3612`, the stored values `evNode1681` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1681_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1681)
      (fun v ↦ evenKernel.profStage1 v 1681) 1681 evNode1681 = true := by
  decide +kernel

/-- The packed values at the node `1682`. -/
def evNode1682 : ℕ := precomputed% 2280 0xb4a4b5f2121d25fb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1682)
    (fun v ↦ evenKernel.profStage1 v 1682) 1682)

/-- At `β = 1682π/3612`, the stored values `evNode1682` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1682_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1682)
      (fun v ↦ evenKernel.profStage1 v 1682) 1682 evNode1682 = true := by
  decide +kernel

/-- The packed values at the node `1683`. -/
def evNode1683 : ℕ := precomputed% 2280 0x7b869bed01774297
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1683)
    (fun v ↦ evenKernel.profStage1 v 1683) 1683)

/-- At `β = 1683π/3612`, the stored values `evNode1683` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1683_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1683)
      (fun v ↦ evenKernel.profStage1 v 1683) 1683 evNode1683 = true := by
  decide +kernel

/-- The packed values at the node `1684`. -/
def evNode1684 : ℕ := precomputed% 2280 0x003aac861c4495d5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1684)
    (fun v ↦ evenKernel.profStage1 v 1684) 1684)

/-- At `β = 1684π/3612`, the stored values `evNode1684` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1684_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1684)
      (fun v ↦ evenKernel.profStage1 v 1684) 1684 evNode1684 = true := by
  decide +kernel

/-- The packed values at the node `1685`. -/
def evNode1685 : ℕ := precomputed% 2280 0xd3dc84e9e2cb5e23
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1685)
    (fun v ↦ evenKernel.profStage1 v 1685) 1685)

/-- At `β = 1685π/3612`, the stored values `evNode1685` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1685_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1685)
      (fun v ↦ evenKernel.profStage1 v 1685) 1685 evNode1685 = true := by
  decide +kernel

/-- The packed values at the node `1686`. -/
def evNode1686 : ℕ := precomputed% 2280 0xdd8d603998a0ad77
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1686)
    (fun v ↦ evenKernel.profStage1 v 1686) 1686)

/-- At `β = 1686π/3612`, the stored values `evNode1686` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1686_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1686)
      (fun v ↦ evenKernel.profStage1 v 1686) 1686 evNode1686 = true := by
  decide +kernel

/-- The packed values at the node `1687`. -/
def evNode1687 : ℕ := precomputed% 2280 0x0fcb692178039adc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1687)
    (fun v ↦ evenKernel.profStage1 v 1687) 1687)

/-- At `β = 1687π/3612`, the stored values `evNode1687` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1687_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1687)
      (fun v ↦ evenKernel.profStage1 v 1687) 1687 evNode1687 = true := by
  decide +kernel

/-- The packed values at the node `1688`. -/
def evNode1688 : ℕ := precomputed% 2280 0x30fbf80aa13a4f41
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1688)
    (fun v ↦ evenKernel.profStage1 v 1688) 1688)

/-- At `β = 1688π/3612`, the stored values `evNode1688` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1688_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1688)
      (fun v ↦ evenKernel.profStage1 v 1688) 1688 evNode1688 = true := by
  decide +kernel

/-- The packed values at the node `1689`. -/
def evNode1689 : ℕ := precomputed% 2280 0x0dee36ecee66ae23
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1689)
    (fun v ↦ evenKernel.profStage1 v 1689) 1689)

/-- At `β = 1689π/3612`, the stored values `evNode1689` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1689_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1689)
      (fun v ↦ evenKernel.profStage1 v 1689) 1689 evNode1689 = true := by
  decide +kernel

/-- The packed values at the node `1690`. -/
def evNode1690 : ℕ := precomputed% 2280 0xd9727e3c99da5853
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1690)
    (fun v ↦ evenKernel.profStage1 v 1690) 1690)

/-- At `β = 1690π/3612`, the stored values `evNode1690` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1690_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1690)
      (fun v ↦ evenKernel.profStage1 v 1690) 1690 evNode1690 = true := by
  decide +kernel

/-- The packed values at the node `1691`. -/
def evNode1691 : ℕ := precomputed% 2280 0x9611f151d821ce96
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1691)
    (fun v ↦ evenKernel.profStage1 v 1691) 1691)

/-- At `β = 1691π/3612`, the stored values `evNode1691` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1691_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1691)
      (fun v ↦ evenKernel.profStage1 v 1691) 1691 evNode1691 = true := by
  decide +kernel

/-- The packed values at the node `1692`. -/
def evNode1692 : ℕ := precomputed% 2280 0xd33aefa63527b4e5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1692)
    (fun v ↦ evenKernel.profStage1 v 1692) 1692)

/-- At `β = 1692π/3612`, the stored values `evNode1692` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1692_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1692)
      (fun v ↦ evenKernel.profStage1 v 1692) 1692 evNode1692 = true := by
  decide +kernel

/-- The packed values at the node `1693`. -/
def evNode1693 : ℕ := precomputed% 2280 0xeed0f85b5ed3821a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1693)
    (fun v ↦ evenKernel.profStage1 v 1693) 1693)

/-- At `β = 1693π/3612`, the stored values `evNode1693` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1693_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1693)
      (fun v ↦ evenKernel.profStage1 v 1693) 1693 evNode1693 = true := by
  decide +kernel

/-- The packed values at the node `1694`. -/
def evNode1694 : ℕ := precomputed% 2280 0x6fd178474f025df2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1694)
    (fun v ↦ evenKernel.profStage1 v 1694) 1694)

/-- At `β = 1694π/3612`, the stored values `evNode1694` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1694_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1694)
      (fun v ↦ evenKernel.profStage1 v 1694) 1694 evNode1694 = true := by
  decide +kernel

/-- The packed values at the node `1695`. -/
def evNode1695 : ℕ := precomputed% 2280 0xd4fd11dc768379b5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1695)
    (fun v ↦ evenKernel.profStage1 v 1695) 1695)

/-- At `β = 1695π/3612`, the stored values `evNode1695` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1695_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1695)
      (fun v ↦ evenKernel.profStage1 v 1695) 1695 evNode1695 = true := by
  decide +kernel

/-- The packed values at the node `1696`. -/
def evNode1696 : ℕ := precomputed% 2280 0x681629400092e8e0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1696)
    (fun v ↦ evenKernel.profStage1 v 1696) 1696)

/-- At `β = 1696π/3612`, the stored values `evNode1696` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1696_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1696)
      (fun v ↦ evenKernel.profStage1 v 1696) 1696 evNode1696 = true := by
  decide +kernel

/-- The packed values at the node `1697`. -/
def evNode1697 : ℕ := precomputed% 2280 0x150143f5d0bae420
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1697)
    (fun v ↦ evenKernel.profStage1 v 1697) 1697)

/-- At `β = 1697π/3612`, the stored values `evNode1697` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1697_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1697)
      (fun v ↦ evenKernel.profStage1 v 1697) 1697 evNode1697 = true := by
  decide +kernel

/-- The packed values at the node `1698`. -/
def evNode1698 : ℕ := precomputed% 2280 0x89d0edaacf71e2b2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1698)
    (fun v ↦ evenKernel.profStage1 v 1698) 1698)

/-- At `β = 1698π/3612`, the stored values `evNode1698` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1698_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1698)
      (fun v ↦ evenKernel.profStage1 v 1698) 1698 evNode1698 = true := by
  decide +kernel

/-- The packed values at the node `1699`. -/
def evNode1699 : ℕ := precomputed% 2280 0x08d206f0e6466fce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1699)
    (fun v ↦ evenKernel.profStage1 v 1699) 1699)

/-- At `β = 1699π/3612`, the stored values `evNode1699` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1699_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1699)
      (fun v ↦ evenKernel.profStage1 v 1699) 1699 evNode1699 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
