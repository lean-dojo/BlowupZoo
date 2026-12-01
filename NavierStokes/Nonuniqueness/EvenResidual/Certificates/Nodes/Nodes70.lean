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
# The even residual pairings at the nodes 1750 to 1774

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

/-- The packed values at the node `1750`. -/
def evNode1750 : ℕ := precomputed% 2280 0xf5998dc2382b2081
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1750)
    (fun v ↦ evenKernel.profStage1 v 1750) 1750)

/-- At `β = 1750π/3612`, the stored values `evNode1750` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1750_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1750)
      (fun v ↦ evenKernel.profStage1 v 1750) 1750 evNode1750 = true := by
  decide +kernel

/-- The packed values at the node `1751`. -/
def evNode1751 : ℕ := precomputed% 2280 0x55036c1124a85da2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1751)
    (fun v ↦ evenKernel.profStage1 v 1751) 1751)

/-- At `β = 1751π/3612`, the stored values `evNode1751` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1751_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1751)
      (fun v ↦ evenKernel.profStage1 v 1751) 1751 evNode1751 = true := by
  decide +kernel

/-- The packed values at the node `1752`. -/
def evNode1752 : ℕ := precomputed% 2280 0xc05630d1774dadec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1752)
    (fun v ↦ evenKernel.profStage1 v 1752) 1752)

/-- At `β = 1752π/3612`, the stored values `evNode1752` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1752_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1752)
      (fun v ↦ evenKernel.profStage1 v 1752) 1752 evNode1752 = true := by
  decide +kernel

/-- The packed values at the node `1753`. -/
def evNode1753 : ℕ := precomputed% 2280 0x01d37b6118d75835
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1753)
    (fun v ↦ evenKernel.profStage1 v 1753) 1753)

/-- At `β = 1753π/3612`, the stored values `evNode1753` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1753_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1753)
      (fun v ↦ evenKernel.profStage1 v 1753) 1753 evNode1753 = true := by
  decide +kernel

/-- The packed values at the node `1754`. -/
def evNode1754 : ℕ := precomputed% 2280 0xc52e733b58f64f57
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1754)
    (fun v ↦ evenKernel.profStage1 v 1754) 1754)

/-- At `β = 1754π/3612`, the stored values `evNode1754` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1754_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1754)
      (fun v ↦ evenKernel.profStage1 v 1754) 1754 evNode1754 = true := by
  decide +kernel

/-- The packed values at the node `1755`. -/
def evNode1755 : ℕ := precomputed% 2280 0x9837801084c36ec1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1755)
    (fun v ↦ evenKernel.profStage1 v 1755) 1755)

/-- At `β = 1755π/3612`, the stored values `evNode1755` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1755_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1755)
      (fun v ↦ evenKernel.profStage1 v 1755) 1755 evNode1755 = true := by
  decide +kernel

/-- The packed values at the node `1756`. -/
def evNode1756 : ℕ := precomputed% 2280 0x353d55611215e657
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1756)
    (fun v ↦ evenKernel.profStage1 v 1756) 1756)

/-- At `β = 1756π/3612`, the stored values `evNode1756` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1756_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1756)
      (fun v ↦ evenKernel.profStage1 v 1756) 1756 evNode1756 = true := by
  decide +kernel

/-- The packed values at the node `1757`. -/
def evNode1757 : ℕ := precomputed% 2280 0x9cee0b0e7d0befe2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1757)
    (fun v ↦ evenKernel.profStage1 v 1757) 1757)

/-- At `β = 1757π/3612`, the stored values `evNode1757` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1757_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1757)
      (fun v ↦ evenKernel.profStage1 v 1757) 1757 evNode1757 = true := by
  decide +kernel

/-- The packed values at the node `1758`. -/
def evNode1758 : ℕ := precomputed% 2280 0x9c5406b95ff23df9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1758)
    (fun v ↦ evenKernel.profStage1 v 1758) 1758)

/-- At `β = 1758π/3612`, the stored values `evNode1758` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1758_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1758)
      (fun v ↦ evenKernel.profStage1 v 1758) 1758 evNode1758 = true := by
  decide +kernel

/-- The packed values at the node `1759`. -/
def evNode1759 : ℕ := precomputed% 2280 0x948fa6d45f51f850
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1759)
    (fun v ↦ evenKernel.profStage1 v 1759) 1759)

/-- At `β = 1759π/3612`, the stored values `evNode1759` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1759_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1759)
      (fun v ↦ evenKernel.profStage1 v 1759) 1759 evNode1759 = true := by
  decide +kernel

/-- The packed values at the node `1760`. -/
def evNode1760 : ℕ := precomputed% 2280 0x72795f905f98003e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1760)
    (fun v ↦ evenKernel.profStage1 v 1760) 1760)

/-- At `β = 1760π/3612`, the stored values `evNode1760` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1760_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1760)
      (fun v ↦ evenKernel.profStage1 v 1760) 1760 evNode1760 = true := by
  decide +kernel

/-- The packed values at the node `1761`. -/
def evNode1761 : ℕ := precomputed% 2280 0xebfd49ff628488d3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1761)
    (fun v ↦ evenKernel.profStage1 v 1761) 1761)

/-- At `β = 1761π/3612`, the stored values `evNode1761` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1761_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1761)
      (fun v ↦ evenKernel.profStage1 v 1761) 1761 evNode1761 = true := by
  decide +kernel

/-- The packed values at the node `1762`. -/
def evNode1762 : ℕ := precomputed% 2280 0x9d2c05fa870a3408
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1762)
    (fun v ↦ evenKernel.profStage1 v 1762) 1762)

/-- At `β = 1762π/3612`, the stored values `evNode1762` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1762_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1762)
      (fun v ↦ evenKernel.profStage1 v 1762) 1762 evNode1762 = true := by
  decide +kernel

/-- The packed values at the node `1763`. -/
def evNode1763 : ℕ := precomputed% 2280 0x310e85a559dddd50
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1763)
    (fun v ↦ evenKernel.profStage1 v 1763) 1763)

/-- At `β = 1763π/3612`, the stored values `evNode1763` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1763_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1763)
      (fun v ↦ evenKernel.profStage1 v 1763) 1763 evNode1763 = true := by
  decide +kernel

/-- The packed values at the node `1764`. -/
def evNode1764 : ℕ := precomputed% 2280 0x633c18e814912ad4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1764)
    (fun v ↦ evenKernel.profStage1 v 1764) 1764)

/-- At `β = 1764π/3612`, the stored values `evNode1764` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1764_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1764)
      (fun v ↦ evenKernel.profStage1 v 1764) 1764 evNode1764 = true := by
  decide +kernel

/-- The packed values at the node `1765`. -/
def evNode1765 : ℕ := precomputed% 2280 0x7d21f65e56b3b255
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1765)
    (fun v ↦ evenKernel.profStage1 v 1765) 1765)

/-- At `β = 1765π/3612`, the stored values `evNode1765` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1765_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1765)
      (fun v ↦ evenKernel.profStage1 v 1765) 1765 evNode1765 = true := by
  decide +kernel

/-- The packed values at the node `1766`. -/
def evNode1766 : ℕ := precomputed% 2280 0x7db3e041787d2dc9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1766)
    (fun v ↦ evenKernel.profStage1 v 1766) 1766)

/-- At `β = 1766π/3612`, the stored values `evNode1766` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1766_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1766)
      (fun v ↦ evenKernel.profStage1 v 1766) 1766 evNode1766 = true := by
  decide +kernel

/-- The packed values at the node `1767`. -/
def evNode1767 : ℕ := precomputed% 2280 0xf921abc267e4a93f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1767)
    (fun v ↦ evenKernel.profStage1 v 1767) 1767)

/-- At `β = 1767π/3612`, the stored values `evNode1767` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1767_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1767)
      (fun v ↦ evenKernel.profStage1 v 1767) 1767 evNode1767 = true := by
  decide +kernel

/-- The packed values at the node `1768`. -/
def evNode1768 : ℕ := precomputed% 2280 0x7dca8d6b00d04715
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1768)
    (fun v ↦ evenKernel.profStage1 v 1768) 1768)

/-- At `β = 1768π/3612`, the stored values `evNode1768` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1768_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1768)
      (fun v ↦ evenKernel.profStage1 v 1768) 1768 evNode1768 = true := by
  decide +kernel

/-- The packed values at the node `1769`. -/
def evNode1769 : ℕ := precomputed% 2280 0x021303040b88d100
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1769)
    (fun v ↦ evenKernel.profStage1 v 1769) 1769)

/-- At `β = 1769π/3612`, the stored values `evNode1769` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1769_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1769)
      (fun v ↦ evenKernel.profStage1 v 1769) 1769 evNode1769 = true := by
  decide +kernel

/-- The packed values at the node `1770`. -/
def evNode1770 : ℕ := precomputed% 2280 0xb359e4f048b41b9e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1770)
    (fun v ↦ evenKernel.profStage1 v 1770) 1770)

/-- At `β = 1770π/3612`, the stored values `evNode1770` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1770_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1770)
      (fun v ↦ evenKernel.profStage1 v 1770) 1770 evNode1770 = true := by
  decide +kernel

/-- The packed values at the node `1771`. -/
def evNode1771 : ℕ := precomputed% 2280 0xfeedac194387f83f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1771)
    (fun v ↦ evenKernel.profStage1 v 1771) 1771)

/-- At `β = 1771π/3612`, the stored values `evNode1771` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1771_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1771)
      (fun v ↦ evenKernel.profStage1 v 1771) 1771 evNode1771 = true := by
  decide +kernel

/-- The packed values at the node `1772`. -/
def evNode1772 : ℕ := precomputed% 2280 0x20f8c30bc435541e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1772)
    (fun v ↦ evenKernel.profStage1 v 1772) 1772)

/-- At `β = 1772π/3612`, the stored values `evNode1772` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1772_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1772)
      (fun v ↦ evenKernel.profStage1 v 1772) 1772 evNode1772 = true := by
  decide +kernel

/-- The packed values at the node `1773`. -/
def evNode1773 : ℕ := precomputed% 2280 0x75ab5812f7bbdf5f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1773)
    (fun v ↦ evenKernel.profStage1 v 1773) 1773)

/-- At `β = 1773π/3612`, the stored values `evNode1773` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1773_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1773)
      (fun v ↦ evenKernel.profStage1 v 1773) 1773 evNode1773 = true := by
  decide +kernel

/-- The packed values at the node `1774`. -/
def evNode1774 : ℕ := precomputed% 2280 0x62d6619d1cf5ec96
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1774)
    (fun v ↦ evenKernel.profStage1 v 1774) 1774)

/-- At `β = 1774π/3612`, the stored values `evNode1774` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1774_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1774)
      (fun v ↦ evenKernel.profStage1 v 1774) 1774 evNode1774 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
