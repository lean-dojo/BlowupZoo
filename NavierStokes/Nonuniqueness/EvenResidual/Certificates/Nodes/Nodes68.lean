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
# The even residual pairings at the nodes 1700 to 1724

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

/-- The packed values at the node `1700`. -/
def evNode1700 : ℕ := precomputed% 2280 0x74f47eadb9922d8d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1700)
    (fun v ↦ evenKernel.profStage1 v 1700) 1700)

/-- At `β = 1700π/3612`, the stored values `evNode1700` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1700_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1700)
      (fun v ↦ evenKernel.profStage1 v 1700) 1700 evNode1700 = true := by
  decide +kernel

/-- The packed values at the node `1701`. -/
def evNode1701 : ℕ := precomputed% 2280 0x068ad0e05416a0ef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1701)
    (fun v ↦ evenKernel.profStage1 v 1701) 1701)

/-- At `β = 1701π/3612`, the stored values `evNode1701` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1701_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1701)
      (fun v ↦ evenKernel.profStage1 v 1701) 1701 evNode1701 = true := by
  decide +kernel

/-- The packed values at the node `1702`. -/
def evNode1702 : ℕ := precomputed% 2280 0x36e42c922d5184d8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1702)
    (fun v ↦ evenKernel.profStage1 v 1702) 1702)

/-- At `β = 1702π/3612`, the stored values `evNode1702` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1702_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1702)
      (fun v ↦ evenKernel.profStage1 v 1702) 1702 evNode1702 = true := by
  decide +kernel

/-- The packed values at the node `1703`. -/
def evNode1703 : ℕ := precomputed% 2280 0xfbefaf1965bdc8f3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1703)
    (fun v ↦ evenKernel.profStage1 v 1703) 1703)

/-- At `β = 1703π/3612`, the stored values `evNode1703` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1703_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1703)
      (fun v ↦ evenKernel.profStage1 v 1703) 1703 evNode1703 = true := by
  decide +kernel

/-- The packed values at the node `1704`. -/
def evNode1704 : ℕ := precomputed% 2280 0x8fd747549b6efa47
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1704)
    (fun v ↦ evenKernel.profStage1 v 1704) 1704)

/-- At `β = 1704π/3612`, the stored values `evNode1704` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1704_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1704)
      (fun v ↦ evenKernel.profStage1 v 1704) 1704 evNode1704 = true := by
  decide +kernel

/-- The packed values at the node `1705`. -/
def evNode1705 : ℕ := precomputed% 2280 0xb3595dbb0eba5be8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1705)
    (fun v ↦ evenKernel.profStage1 v 1705) 1705)

/-- At `β = 1705π/3612`, the stored values `evNode1705` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1705_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1705)
      (fun v ↦ evenKernel.profStage1 v 1705) 1705 evNode1705 = true := by
  decide +kernel

/-- The packed values at the node `1706`. -/
def evNode1706 : ℕ := precomputed% 2280 0xbc4bbe8599a996cf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1706)
    (fun v ↦ evenKernel.profStage1 v 1706) 1706)

/-- At `β = 1706π/3612`, the stored values `evNode1706` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1706_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1706)
      (fun v ↦ evenKernel.profStage1 v 1706) 1706 evNode1706 = true := by
  decide +kernel

/-- The packed values at the node `1707`. -/
def evNode1707 : ℕ := precomputed% 2280 0x9e418fc84a1c482a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1707)
    (fun v ↦ evenKernel.profStage1 v 1707) 1707)

/-- At `β = 1707π/3612`, the stored values `evNode1707` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1707_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1707)
      (fun v ↦ evenKernel.profStage1 v 1707) 1707 evNode1707 = true := by
  decide +kernel

/-- The packed values at the node `1708`. -/
def evNode1708 : ℕ := precomputed% 2280 0x85c43bfba437f01b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1708)
    (fun v ↦ evenKernel.profStage1 v 1708) 1708)

/-- At `β = 1708π/3612`, the stored values `evNode1708` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1708_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1708)
      (fun v ↦ evenKernel.profStage1 v 1708) 1708 evNode1708 = true := by
  decide +kernel

/-- The packed values at the node `1709`. -/
def evNode1709 : ℕ := precomputed% 2280 0x3386fcf57570b3b4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1709)
    (fun v ↦ evenKernel.profStage1 v 1709) 1709)

/-- At `β = 1709π/3612`, the stored values `evNode1709` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1709_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1709)
      (fun v ↦ evenKernel.profStage1 v 1709) 1709 evNode1709 = true := by
  decide +kernel

/-- The packed values at the node `1710`. -/
def evNode1710 : ℕ := precomputed% 2280 0x2618ec176f234562
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1710)
    (fun v ↦ evenKernel.profStage1 v 1710) 1710)

/-- At `β = 1710π/3612`, the stored values `evNode1710` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1710_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1710)
      (fun v ↦ evenKernel.profStage1 v 1710) 1710 evNode1710 = true := by
  decide +kernel

/-- The packed values at the node `1711`. -/
def evNode1711 : ℕ := precomputed% 2280 0xebf83dde389d3776
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1711)
    (fun v ↦ evenKernel.profStage1 v 1711) 1711)

/-- At `β = 1711π/3612`, the stored values `evNode1711` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1711_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1711)
      (fun v ↦ evenKernel.profStage1 v 1711) 1711 evNode1711 = true := by
  decide +kernel

/-- The packed values at the node `1712`. -/
def evNode1712 : ℕ := precomputed% 2280 0x017ba43ca57c2fc0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1712)
    (fun v ↦ evenKernel.profStage1 v 1712) 1712)

/-- At `β = 1712π/3612`, the stored values `evNode1712` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1712_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1712)
      (fun v ↦ evenKernel.profStage1 v 1712) 1712 evNode1712 = true := by
  decide +kernel

/-- The packed values at the node `1713`. -/
def evNode1713 : ℕ := precomputed% 2280 0x35cf06d026ae4c01
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1713)
    (fun v ↦ evenKernel.profStage1 v 1713) 1713)

/-- At `β = 1713π/3612`, the stored values `evNode1713` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1713_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1713)
      (fun v ↦ evenKernel.profStage1 v 1713) 1713 evNode1713 = true := by
  decide +kernel

/-- The packed values at the node `1714`. -/
def evNode1714 : ℕ := precomputed% 2280 0x2e4bb88f82618b4e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1714)
    (fun v ↦ evenKernel.profStage1 v 1714) 1714)

/-- At `β = 1714π/3612`, the stored values `evNode1714` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1714_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1714)
      (fun v ↦ evenKernel.profStage1 v 1714) 1714 evNode1714 = true := by
  decide +kernel

/-- The packed values at the node `1715`. -/
def evNode1715 : ℕ := precomputed% 2280 0xc2657370047b1daa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1715)
    (fun v ↦ evenKernel.profStage1 v 1715) 1715)

/-- At `β = 1715π/3612`, the stored values `evNode1715` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1715_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1715)
      (fun v ↦ evenKernel.profStage1 v 1715) 1715 evNode1715 = true := by
  decide +kernel

/-- The packed values at the node `1716`. -/
def evNode1716 : ℕ := precomputed% 2280 0xe5f47a313c808850
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1716)
    (fun v ↦ evenKernel.profStage1 v 1716) 1716)

/-- At `β = 1716π/3612`, the stored values `evNode1716` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1716_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1716)
      (fun v ↦ evenKernel.profStage1 v 1716) 1716 evNode1716 = true := by
  decide +kernel

/-- The packed values at the node `1717`. -/
def evNode1717 : ℕ := precomputed% 2280 0xb6694ded9ba6bba1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1717)
    (fun v ↦ evenKernel.profStage1 v 1717) 1717)

/-- At `β = 1717π/3612`, the stored values `evNode1717` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1717_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1717)
      (fun v ↦ evenKernel.profStage1 v 1717) 1717 evNode1717 = true := by
  decide +kernel

/-- The packed values at the node `1718`. -/
def evNode1718 : ℕ := precomputed% 2280 0x61c81f72e42e4cc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1718)
    (fun v ↦ evenKernel.profStage1 v 1718) 1718)

/-- At `β = 1718π/3612`, the stored values `evNode1718` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1718_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1718)
      (fun v ↦ evenKernel.profStage1 v 1718) 1718 evNode1718 = true := by
  decide +kernel

/-- The packed values at the node `1719`. -/
def evNode1719 : ℕ := precomputed% 2280 0xe86a1afaac887030
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1719)
    (fun v ↦ evenKernel.profStage1 v 1719) 1719)

/-- At `β = 1719π/3612`, the stored values `evNode1719` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1719_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1719)
      (fun v ↦ evenKernel.profStage1 v 1719) 1719 evNode1719 = true := by
  decide +kernel

/-- The packed values at the node `1720`. -/
def evNode1720 : ℕ := precomputed% 2280 0xefbc64746e43929f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1720)
    (fun v ↦ evenKernel.profStage1 v 1720) 1720)

/-- At `β = 1720π/3612`, the stored values `evNode1720` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1720_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1720)
      (fun v ↦ evenKernel.profStage1 v 1720) 1720 evNode1720 = true := by
  decide +kernel

/-- The packed values at the node `1721`. -/
def evNode1721 : ℕ := precomputed% 2280 0xdf2dc9f07cd33f03
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1721)
    (fun v ↦ evenKernel.profStage1 v 1721) 1721)

/-- At `β = 1721π/3612`, the stored values `evNode1721` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1721_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1721)
      (fun v ↦ evenKernel.profStage1 v 1721) 1721 evNode1721 = true := by
  decide +kernel

/-- The packed values at the node `1722`. -/
def evNode1722 : ℕ := precomputed% 2280 0x45c0b1d887fc1c4a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1722)
    (fun v ↦ evenKernel.profStage1 v 1722) 1722)

/-- At `β = 1722π/3612`, the stored values `evNode1722` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1722_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1722)
      (fun v ↦ evenKernel.profStage1 v 1722) 1722 evNode1722 = true := by
  decide +kernel

/-- The packed values at the node `1723`. -/
def evNode1723 : ℕ := precomputed% 2280 0x39ea0fe8e7c209b0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1723)
    (fun v ↦ evenKernel.profStage1 v 1723) 1723)

/-- At `β = 1723π/3612`, the stored values `evNode1723` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1723_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1723)
      (fun v ↦ evenKernel.profStage1 v 1723) 1723 evNode1723 = true := by
  decide +kernel

/-- The packed values at the node `1724`. -/
def evNode1724 : ℕ := precomputed% 2280 0x775e4779b7718aa5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1724)
    (fun v ↦ evenKernel.profStage1 v 1724) 1724)

/-- At `β = 1724π/3612`, the stored values `evNode1724` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1724_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1724)
      (fun v ↦ evenKernel.profStage1 v 1724) 1724 evNode1724 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
