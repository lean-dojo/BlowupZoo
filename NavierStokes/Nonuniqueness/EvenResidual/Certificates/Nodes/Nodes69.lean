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
# The even residual pairings at the nodes 1725 to 1749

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

/-- The packed values at the node `1725`. -/
def evNode1725 : ℕ := precomputed% 2280 0x9a78d1eeca4225d9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1725)
    (fun v ↦ evenKernel.profStage1 v 1725) 1725)

/-- At `β = 1725π/3612`, the stored values `evNode1725` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1725_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1725)
      (fun v ↦ evenKernel.profStage1 v 1725) 1725 evNode1725 = true := by
  decide +kernel

/-- The packed values at the node `1726`. -/
def evNode1726 : ℕ := precomputed% 2280 0x5290e1b6880005bc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1726)
    (fun v ↦ evenKernel.profStage1 v 1726) 1726)

/-- At `β = 1726π/3612`, the stored values `evNode1726` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1726_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1726)
      (fun v ↦ evenKernel.profStage1 v 1726) 1726 evNode1726 = true := by
  decide +kernel

/-- The packed values at the node `1727`. -/
def evNode1727 : ℕ := precomputed% 2280 0x8393180dad750aed
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1727)
    (fun v ↦ evenKernel.profStage1 v 1727) 1727)

/-- At `β = 1727π/3612`, the stored values `evNode1727` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1727_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1727)
      (fun v ↦ evenKernel.profStage1 v 1727) 1727 evNode1727 = true := by
  decide +kernel

/-- The packed values at the node `1728`. -/
def evNode1728 : ℕ := precomputed% 2280 0x00a7133f5e426edc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1728)
    (fun v ↦ evenKernel.profStage1 v 1728) 1728)

/-- At `β = 1728π/3612`, the stored values `evNode1728` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1728_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1728)
      (fun v ↦ evenKernel.profStage1 v 1728) 1728 evNode1728 = true := by
  decide +kernel

/-- The packed values at the node `1729`. -/
def evNode1729 : ℕ := precomputed% 2280 0xc8b3b26a529123c8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1729)
    (fun v ↦ evenKernel.profStage1 v 1729) 1729)

/-- At `β = 1729π/3612`, the stored values `evNode1729` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1729_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1729)
      (fun v ↦ evenKernel.profStage1 v 1729) 1729 evNode1729 = true := by
  decide +kernel

/-- The packed values at the node `1730`. -/
def evNode1730 : ℕ := precomputed% 2280 0x6165769c9d07e6b9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1730)
    (fun v ↦ evenKernel.profStage1 v 1730) 1730)

/-- At `β = 1730π/3612`, the stored values `evNode1730` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1730_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1730)
      (fun v ↦ evenKernel.profStage1 v 1730) 1730 evNode1730 = true := by
  decide +kernel

/-- The packed values at the node `1731`. -/
def evNode1731 : ℕ := precomputed% 2280 0xee624ad79e32ab5f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1731)
    (fun v ↦ evenKernel.profStage1 v 1731) 1731)

/-- At `β = 1731π/3612`, the stored values `evNode1731` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1731_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1731)
      (fun v ↦ evenKernel.profStage1 v 1731) 1731 evNode1731 = true := by
  decide +kernel

/-- The packed values at the node `1732`. -/
def evNode1732 : ℕ := precomputed% 2280 0xc09524f58ec45eef
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1732)
    (fun v ↦ evenKernel.profStage1 v 1732) 1732)

/-- At `β = 1732π/3612`, the stored values `evNode1732` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1732_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1732)
      (fun v ↦ evenKernel.profStage1 v 1732) 1732 evNode1732 = true := by
  decide +kernel

/-- The packed values at the node `1733`. -/
def evNode1733 : ℕ := precomputed% 2280 0xacc779e658a9b1b0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1733)
    (fun v ↦ evenKernel.profStage1 v 1733) 1733)

/-- At `β = 1733π/3612`, the stored values `evNode1733` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1733_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1733)
      (fun v ↦ evenKernel.profStage1 v 1733) 1733 evNode1733 = true := by
  decide +kernel

/-- The packed values at the node `1734`. -/
def evNode1734 : ℕ := precomputed% 2280 0x6aefb53fcd2eda66
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1734)
    (fun v ↦ evenKernel.profStage1 v 1734) 1734)

/-- At `β = 1734π/3612`, the stored values `evNode1734` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1734_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1734)
      (fun v ↦ evenKernel.profStage1 v 1734) 1734 evNode1734 = true := by
  decide +kernel

/-- The packed values at the node `1735`. -/
def evNode1735 : ℕ := precomputed% 2280 0xbe26e1357e2fd314
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1735)
    (fun v ↦ evenKernel.profStage1 v 1735) 1735)

/-- At `β = 1735π/3612`, the stored values `evNode1735` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1735_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1735)
      (fun v ↦ evenKernel.profStage1 v 1735) 1735 evNode1735 = true := by
  decide +kernel

/-- The packed values at the node `1736`. -/
def evNode1736 : ℕ := precomputed% 2280 0x10724359afda0a22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1736)
    (fun v ↦ evenKernel.profStage1 v 1736) 1736)

/-- At `β = 1736π/3612`, the stored values `evNode1736` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1736_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1736)
      (fun v ↦ evenKernel.profStage1 v 1736) 1736 evNode1736 = true := by
  decide +kernel

/-- The packed values at the node `1737`. -/
def evNode1737 : ℕ := precomputed% 2280 0xec27e25728d42a57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1737)
    (fun v ↦ evenKernel.profStage1 v 1737) 1737)

/-- At `β = 1737π/3612`, the stored values `evNode1737` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1737_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1737)
      (fun v ↦ evenKernel.profStage1 v 1737) 1737 evNode1737 = true := by
  decide +kernel

/-- The packed values at the node `1738`. -/
def evNode1738 : ℕ := precomputed% 2280 0x1fb5a9aed2abee8e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1738)
    (fun v ↦ evenKernel.profStage1 v 1738) 1738)

/-- At `β = 1738π/3612`, the stored values `evNode1738` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1738_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1738)
      (fun v ↦ evenKernel.profStage1 v 1738) 1738 evNode1738 = true := by
  decide +kernel

/-- The packed values at the node `1739`. -/
def evNode1739 : ℕ := precomputed% 2280 0x49ee00ca4799c5e7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1739)
    (fun v ↦ evenKernel.profStage1 v 1739) 1739)

/-- At `β = 1739π/3612`, the stored values `evNode1739` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1739_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1739)
      (fun v ↦ evenKernel.profStage1 v 1739) 1739 evNode1739 = true := by
  decide +kernel

/-- The packed values at the node `1740`. -/
def evNode1740 : ℕ := precomputed% 2280 0x613211f01589be84
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1740)
    (fun v ↦ evenKernel.profStage1 v 1740) 1740)

/-- At `β = 1740π/3612`, the stored values `evNode1740` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1740_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1740)
      (fun v ↦ evenKernel.profStage1 v 1740) 1740 evNode1740 = true := by
  decide +kernel

/-- The packed values at the node `1741`. -/
def evNode1741 : ℕ := precomputed% 2280 0xdbdbd6edf98c2676
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1741)
    (fun v ↦ evenKernel.profStage1 v 1741) 1741)

/-- At `β = 1741π/3612`, the stored values `evNode1741` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1741_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1741)
      (fun v ↦ evenKernel.profStage1 v 1741) 1741 evNode1741 = true := by
  decide +kernel

/-- The packed values at the node `1742`. -/
def evNode1742 : ℕ := precomputed% 2280 0xb2c0c44c6ba587ff
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1742)
    (fun v ↦ evenKernel.profStage1 v 1742) 1742)

/-- At `β = 1742π/3612`, the stored values `evNode1742` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1742_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1742)
      (fun v ↦ evenKernel.profStage1 v 1742) 1742 evNode1742 = true := by
  decide +kernel

/-- The packed values at the node `1743`. -/
def evNode1743 : ℕ := precomputed% 2280 0x4281d8cb54ff60a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1743)
    (fun v ↦ evenKernel.profStage1 v 1743) 1743)

/-- At `β = 1743π/3612`, the stored values `evNode1743` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1743_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1743)
      (fun v ↦ evenKernel.profStage1 v 1743) 1743 evNode1743 = true := by
  decide +kernel

/-- The packed values at the node `1744`. -/
def evNode1744 : ℕ := precomputed% 2280 0x568d263894e97dde
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1744)
    (fun v ↦ evenKernel.profStage1 v 1744) 1744)

/-- At `β = 1744π/3612`, the stored values `evNode1744` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1744_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1744)
      (fun v ↦ evenKernel.profStage1 v 1744) 1744 evNode1744 = true := by
  decide +kernel

/-- The packed values at the node `1745`. -/
def evNode1745 : ℕ := precomputed% 2280 0x956d1278635ec77b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1745)
    (fun v ↦ evenKernel.profStage1 v 1745) 1745)

/-- At `β = 1745π/3612`, the stored values `evNode1745` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1745_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1745)
      (fun v ↦ evenKernel.profStage1 v 1745) 1745 evNode1745 = true := by
  decide +kernel

/-- The packed values at the node `1746`. -/
def evNode1746 : ℕ := precomputed% 2280 0x06f371c48cc32067
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1746)
    (fun v ↦ evenKernel.profStage1 v 1746) 1746)

/-- At `β = 1746π/3612`, the stored values `evNode1746` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1746_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1746)
      (fun v ↦ evenKernel.profStage1 v 1746) 1746 evNode1746 = true := by
  decide +kernel

/-- The packed values at the node `1747`. -/
def evNode1747 : ℕ := precomputed% 2280 0xd7d66ac7f1c11ccb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1747)
    (fun v ↦ evenKernel.profStage1 v 1747) 1747)

/-- At `β = 1747π/3612`, the stored values `evNode1747` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1747_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1747)
      (fun v ↦ evenKernel.profStage1 v 1747) 1747 evNode1747 = true := by
  decide +kernel

/-- The packed values at the node `1748`. -/
def evNode1748 : ℕ := precomputed% 2280 0xc51f3d39f8f359bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1748)
    (fun v ↦ evenKernel.profStage1 v 1748) 1748)

/-- At `β = 1748π/3612`, the stored values `evNode1748` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1748_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1748)
      (fun v ↦ evenKernel.profStage1 v 1748) 1748 evNode1748 = true := by
  decide +kernel

/-- The packed values at the node `1749`. -/
def evNode1749 : ℕ := precomputed% 2280 0x84544de5598abcc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1749)
    (fun v ↦ evenKernel.profStage1 v 1749) 1749)

/-- At `β = 1749π/3612`, the stored values `evNode1749` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1749_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1749)
      (fun v ↦ evenKernel.profStage1 v 1749) 1749 evNode1749 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
