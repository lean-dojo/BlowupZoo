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
# The even residual pairings at the nodes 1775 to 1799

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

/-- The packed values at the node `1775`. -/
def evNode1775 : ℕ := precomputed% 2280 0xebc968d9b799b32f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1775)
    (fun v ↦ evenKernel.profStage1 v 1775) 1775)

/-- At `β = 1775π/3612`, the stored values `evNode1775` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1775_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1775)
      (fun v ↦ evenKernel.profStage1 v 1775) 1775 evNode1775 = true := by
  decide +kernel

/-- The packed values at the node `1776`. -/
def evNode1776 : ℕ := precomputed% 2280 0xaf78455cdd3cdb5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1776)
    (fun v ↦ evenKernel.profStage1 v 1776) 1776)

/-- At `β = 1776π/3612`, the stored values `evNode1776` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1776_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1776)
      (fun v ↦ evenKernel.profStage1 v 1776) 1776 evNode1776 = true := by
  decide +kernel

/-- The packed values at the node `1777`. -/
def evNode1777 : ℕ := precomputed% 2280 0xef5b9d7af0a52bd9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1777)
    (fun v ↦ evenKernel.profStage1 v 1777) 1777)

/-- At `β = 1777π/3612`, the stored values `evNode1777` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1777_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1777)
      (fun v ↦ evenKernel.profStage1 v 1777) 1777 evNode1777 = true := by
  decide +kernel

/-- The packed values at the node `1778`. -/
def evNode1778 : ℕ := precomputed% 2280 0x65c551fe3592a5a8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1778)
    (fun v ↦ evenKernel.profStage1 v 1778) 1778)

/-- At `β = 1778π/3612`, the stored values `evNode1778` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1778_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1778)
      (fun v ↦ evenKernel.profStage1 v 1778) 1778 evNode1778 = true := by
  decide +kernel

/-- The packed values at the node `1779`. -/
def evNode1779 : ℕ := precomputed% 2280 0xf3dc0f9db835a918
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1779)
    (fun v ↦ evenKernel.profStage1 v 1779) 1779)

/-- At `β = 1779π/3612`, the stored values `evNode1779` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1779_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1779)
      (fun v ↦ evenKernel.profStage1 v 1779) 1779 evNode1779 = true := by
  decide +kernel

/-- The packed values at the node `1780`. -/
def evNode1780 : ℕ := precomputed% 2280 0x921fc2b2c5798a3f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1780)
    (fun v ↦ evenKernel.profStage1 v 1780) 1780)

/-- At `β = 1780π/3612`, the stored values `evNode1780` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1780_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1780)
      (fun v ↦ evenKernel.profStage1 v 1780) 1780 evNode1780 = true := by
  decide +kernel

/-- The packed values at the node `1781`. -/
def evNode1781 : ℕ := precomputed% 2280 0x42891786b3ed6ad6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1781)
    (fun v ↦ evenKernel.profStage1 v 1781) 1781)

/-- At `β = 1781π/3612`, the stored values `evNode1781` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1781_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1781)
      (fun v ↦ evenKernel.profStage1 v 1781) 1781 evNode1781 = true := by
  decide +kernel

/-- The packed values at the node `1782`. -/
def evNode1782 : ℕ := precomputed% 2280 0x771e82e1153ed648
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1782)
    (fun v ↦ evenKernel.profStage1 v 1782) 1782)

/-- At `β = 1782π/3612`, the stored values `evNode1782` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1782_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1782)
      (fun v ↦ evenKernel.profStage1 v 1782) 1782 evNode1782 = true := by
  decide +kernel

/-- The packed values at the node `1783`. -/
def evNode1783 : ℕ := precomputed% 2280 0x09a1c7faba9ef0ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1783)
    (fun v ↦ evenKernel.profStage1 v 1783) 1783)

/-- At `β = 1783π/3612`, the stored values `evNode1783` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1783_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1783)
      (fun v ↦ evenKernel.profStage1 v 1783) 1783 evNode1783 = true := by
  decide +kernel

/-- The packed values at the node `1784`. -/
def evNode1784 : ℕ := precomputed% 2280 0x51d643cc2442885b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1784)
    (fun v ↦ evenKernel.profStage1 v 1784) 1784)

/-- At `β = 1784π/3612`, the stored values `evNode1784` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1784_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1784)
      (fun v ↦ evenKernel.profStage1 v 1784) 1784 evNode1784 = true := by
  decide +kernel

/-- The packed values at the node `1785`. -/
def evNode1785 : ℕ := precomputed% 2280 0xc549a97e3dceece3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1785)
    (fun v ↦ evenKernel.profStage1 v 1785) 1785)

/-- At `β = 1785π/3612`, the stored values `evNode1785` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1785_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1785)
      (fun v ↦ evenKernel.profStage1 v 1785) 1785 evNode1785 = true := by
  decide +kernel

/-- The packed values at the node `1786`. -/
def evNode1786 : ℕ := precomputed% 2280 0x614088579406cdb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1786)
    (fun v ↦ evenKernel.profStage1 v 1786) 1786)

/-- At `β = 1786π/3612`, the stored values `evNode1786` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1786_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1786)
      (fun v ↦ evenKernel.profStage1 v 1786) 1786 evNode1786 = true := by
  decide +kernel

/-- The packed values at the node `1787`. -/
def evNode1787 : ℕ := precomputed% 2280 0xfdd9036137bca647
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1787)
    (fun v ↦ evenKernel.profStage1 v 1787) 1787)

/-- At `β = 1787π/3612`, the stored values `evNode1787` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1787_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1787)
      (fun v ↦ evenKernel.profStage1 v 1787) 1787 evNode1787 = true := by
  decide +kernel

/-- The packed values at the node `1788`. -/
def evNode1788 : ℕ := precomputed% 2280 0x90f9acfc95694fa2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1788)
    (fun v ↦ evenKernel.profStage1 v 1788) 1788)

/-- At `β = 1788π/3612`, the stored values `evNode1788` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1788_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1788)
      (fun v ↦ evenKernel.profStage1 v 1788) 1788 evNode1788 = true := by
  decide +kernel

/-- The packed values at the node `1789`. -/
def evNode1789 : ℕ := precomputed% 2280 0x3662034267001549
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1789)
    (fun v ↦ evenKernel.profStage1 v 1789) 1789)

/-- At `β = 1789π/3612`, the stored values `evNode1789` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1789_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1789)
      (fun v ↦ evenKernel.profStage1 v 1789) 1789 evNode1789 = true := by
  decide +kernel

/-- The packed values at the node `1790`. -/
def evNode1790 : ℕ := precomputed% 2280 0x514241adf29152f3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1790)
    (fun v ↦ evenKernel.profStage1 v 1790) 1790)

/-- At `β = 1790π/3612`, the stored values `evNode1790` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1790_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1790)
      (fun v ↦ evenKernel.profStage1 v 1790) 1790 evNode1790 = true := by
  decide +kernel

/-- The packed values at the node `1791`. -/
def evNode1791 : ℕ := precomputed% 2280 0x852178f823a5c23b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1791)
    (fun v ↦ evenKernel.profStage1 v 1791) 1791)

/-- At `β = 1791π/3612`, the stored values `evNode1791` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1791_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1791)
      (fun v ↦ evenKernel.profStage1 v 1791) 1791 evNode1791 = true := by
  decide +kernel

/-- The packed values at the node `1792`. -/
def evNode1792 : ℕ := precomputed% 2280 0x78cb8b8b222881f4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1792)
    (fun v ↦ evenKernel.profStage1 v 1792) 1792)

/-- At `β = 1792π/3612`, the stored values `evNode1792` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1792_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1792)
      (fun v ↦ evenKernel.profStage1 v 1792) 1792 evNode1792 = true := by
  decide +kernel

/-- The packed values at the node `1793`. -/
def evNode1793 : ℕ := precomputed% 2280 0x44177051f38048e1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1793)
    (fun v ↦ evenKernel.profStage1 v 1793) 1793)

/-- At `β = 1793π/3612`, the stored values `evNode1793` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1793_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1793)
      (fun v ↦ evenKernel.profStage1 v 1793) 1793 evNode1793 = true := by
  decide +kernel

/-- The packed values at the node `1794`. -/
def evNode1794 : ℕ := precomputed% 2280 0xea2e4d4c270a2ea1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1794)
    (fun v ↦ evenKernel.profStage1 v 1794) 1794)

/-- At `β = 1794π/3612`, the stored values `evNode1794` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1794_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1794)
      (fun v ↦ evenKernel.profStage1 v 1794) 1794 evNode1794 = true := by
  decide +kernel

/-- The packed values at the node `1795`. -/
def evNode1795 : ℕ := precomputed% 2280 0x298390fa9ea5a923
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1795)
    (fun v ↦ evenKernel.profStage1 v 1795) 1795)

/-- At `β = 1795π/3612`, the stored values `evNode1795` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1795_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1795)
      (fun v ↦ evenKernel.profStage1 v 1795) 1795 evNode1795 = true := by
  decide +kernel

/-- The packed values at the node `1796`. -/
def evNode1796 : ℕ := precomputed% 2280 0x6e2c0cab09fbd564
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1796)
    (fun v ↦ evenKernel.profStage1 v 1796) 1796)

/-- At `β = 1796π/3612`, the stored values `evNode1796` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1796_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1796)
      (fun v ↦ evenKernel.profStage1 v 1796) 1796 evNode1796 = true := by
  decide +kernel

/-- The packed values at the node `1797`. -/
def evNode1797 : ℕ := precomputed% 2280 0xceba03154c8cd2d3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1797)
    (fun v ↦ evenKernel.profStage1 v 1797) 1797)

/-- At `β = 1797π/3612`, the stored values `evNode1797` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1797_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1797)
      (fun v ↦ evenKernel.profStage1 v 1797) 1797 evNode1797 = true := by
  decide +kernel

/-- The packed values at the node `1798`. -/
def evNode1798 : ℕ := precomputed% 2280 0x728423dd87271dbd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1798)
    (fun v ↦ evenKernel.profStage1 v 1798) 1798)

/-- At `β = 1798π/3612`, the stored values `evNode1798` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1798_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1798)
      (fun v ↦ evenKernel.profStage1 v 1798) 1798 evNode1798 = true := by
  decide +kernel

/-- The packed values at the node `1799`. -/
def evNode1799 : ℕ := precomputed% 2280 0xb1795cb9d3a80ae6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1799)
    (fun v ↦ evenKernel.profStage1 v 1799) 1799)

/-- At `β = 1799π/3612`, the stored values `evNode1799` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1799_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1799)
      (fun v ↦ evenKernel.profStage1 v 1799) 1799 evNode1799 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
