/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 1740 to 1769

For every node `j` of this range, `nodeLit1740` to `nodeLit1769` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1740`. -/
def nodeLit1740 : ℕ := precomputed% 26775 0x290850dcf6d1f708
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1740)
    (fun v ↦ residualKernel.profStage1 v 1740) 1740)

/-- The check of the node `1740`. -/
theorem nodeLit1740_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1740)
      (fun v ↦ residualKernel.profStage1 v 1740) 1740 nodeLit1740 = true := by
  decide +kernel

/-- The packed pairings at the node `1741`. -/
def nodeLit1741 : ℕ := precomputed% 26775 0xa4ef1e6540a57b28
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1741)
    (fun v ↦ residualKernel.profStage1 v 1741) 1741)

/-- The check of the node `1741`. -/
theorem nodeLit1741_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1741)
      (fun v ↦ residualKernel.profStage1 v 1741) 1741 nodeLit1741 = true := by
  decide +kernel

/-- The packed pairings at the node `1742`. -/
def nodeLit1742 : ℕ := precomputed% 26775 0xbecc588c9a2214b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1742)
    (fun v ↦ residualKernel.profStage1 v 1742) 1742)

/-- The check of the node `1742`. -/
theorem nodeLit1742_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1742)
      (fun v ↦ residualKernel.profStage1 v 1742) 1742 nodeLit1742 = true := by
  decide +kernel

/-- The packed pairings at the node `1743`. -/
def nodeLit1743 : ℕ := precomputed% 26775 0x97bfee34cf418495
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1743)
    (fun v ↦ residualKernel.profStage1 v 1743) 1743)

/-- The check of the node `1743`. -/
theorem nodeLit1743_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1743)
      (fun v ↦ residualKernel.profStage1 v 1743) 1743 nodeLit1743 = true := by
  decide +kernel

/-- The packed pairings at the node `1744`. -/
def nodeLit1744 : ℕ := precomputed% 26775 0xc69e186547c4d9f8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1744)
    (fun v ↦ residualKernel.profStage1 v 1744) 1744)

/-- The check of the node `1744`. -/
theorem nodeLit1744_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1744)
      (fun v ↦ residualKernel.profStage1 v 1744) 1744 nodeLit1744 = true := by
  decide +kernel

/-- The packed pairings at the node `1745`. -/
def nodeLit1745 : ℕ := precomputed% 26775 0x1fa64c1f823ffccc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1745)
    (fun v ↦ residualKernel.profStage1 v 1745) 1745)

/-- The check of the node `1745`. -/
theorem nodeLit1745_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1745)
      (fun v ↦ residualKernel.profStage1 v 1745) 1745 nodeLit1745 = true := by
  decide +kernel

/-- The packed pairings at the node `1746`. -/
def nodeLit1746 : ℕ := precomputed% 26775 0x61264dd07c1c508c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1746)
    (fun v ↦ residualKernel.profStage1 v 1746) 1746)

/-- The check of the node `1746`. -/
theorem nodeLit1746_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1746)
      (fun v ↦ residualKernel.profStage1 v 1746) 1746 nodeLit1746 = true := by
  decide +kernel

/-- The packed pairings at the node `1747`. -/
def nodeLit1747 : ℕ := precomputed% 26775 0x1527781000333015
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1747)
    (fun v ↦ residualKernel.profStage1 v 1747) 1747)

/-- The check of the node `1747`. -/
theorem nodeLit1747_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1747)
      (fun v ↦ residualKernel.profStage1 v 1747) 1747 nodeLit1747 = true := by
  decide +kernel

/-- The packed pairings at the node `1748`. -/
def nodeLit1748 : ℕ := precomputed% 26775 0xed44256eb257ea04
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1748)
    (fun v ↦ residualKernel.profStage1 v 1748) 1748)

/-- The check of the node `1748`. -/
theorem nodeLit1748_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1748)
      (fun v ↦ residualKernel.profStage1 v 1748) 1748 nodeLit1748 = true := by
  decide +kernel

/-- The packed pairings at the node `1749`. -/
def nodeLit1749 : ℕ := precomputed% 26775 0x7ee3e7dfd89adcb0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1749)
    (fun v ↦ residualKernel.profStage1 v 1749) 1749)

/-- The check of the node `1749`. -/
theorem nodeLit1749_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1749)
      (fun v ↦ residualKernel.profStage1 v 1749) 1749 nodeLit1749 = true := by
  decide +kernel

/-- The packed pairings at the node `1750`. -/
def nodeLit1750 : ℕ := precomputed% 26775 0xa33a394eb9ad99ec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1750)
    (fun v ↦ residualKernel.profStage1 v 1750) 1750)

/-- The check of the node `1750`. -/
theorem nodeLit1750_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1750)
      (fun v ↦ residualKernel.profStage1 v 1750) 1750 nodeLit1750 = true := by
  decide +kernel

/-- The packed pairings at the node `1751`. -/
def nodeLit1751 : ℕ := precomputed% 26775 0x79dc7538ec602824
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1751)
    (fun v ↦ residualKernel.profStage1 v 1751) 1751)

/-- The check of the node `1751`. -/
theorem nodeLit1751_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1751)
      (fun v ↦ residualKernel.profStage1 v 1751) 1751 nodeLit1751 = true := by
  decide +kernel

/-- The packed pairings at the node `1752`. -/
def nodeLit1752 : ℕ := precomputed% 26775 0x22f91ce1260278c5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1752)
    (fun v ↦ residualKernel.profStage1 v 1752) 1752)

/-- The check of the node `1752`. -/
theorem nodeLit1752_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1752)
      (fun v ↦ residualKernel.profStage1 v 1752) 1752 nodeLit1752 = true := by
  decide +kernel

/-- The packed pairings at the node `1753`. -/
def nodeLit1753 : ℕ := precomputed% 26775 0x7a10f6894c168d7e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1753)
    (fun v ↦ residualKernel.profStage1 v 1753) 1753)

/-- The check of the node `1753`. -/
theorem nodeLit1753_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1753)
      (fun v ↦ residualKernel.profStage1 v 1753) 1753 nodeLit1753 = true := by
  decide +kernel

/-- The packed pairings at the node `1754`. -/
def nodeLit1754 : ℕ := precomputed% 26775 0x46e3bf0c3a67a0b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1754)
    (fun v ↦ residualKernel.profStage1 v 1754) 1754)

/-- The check of the node `1754`. -/
theorem nodeLit1754_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1754)
      (fun v ↦ residualKernel.profStage1 v 1754) 1754 nodeLit1754 = true := by
  decide +kernel

/-- The packed pairings at the node `1755`. -/
def nodeLit1755 : ℕ := precomputed% 26775 0x1860222a0a212c88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1755)
    (fun v ↦ residualKernel.profStage1 v 1755) 1755)

/-- The check of the node `1755`. -/
theorem nodeLit1755_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1755)
      (fun v ↦ residualKernel.profStage1 v 1755) 1755 nodeLit1755 = true := by
  decide +kernel

/-- The packed pairings at the node `1756`. -/
def nodeLit1756 : ℕ := precomputed% 26775 0x67fc605ef4ba91cf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1756)
    (fun v ↦ residualKernel.profStage1 v 1756) 1756)

/-- The check of the node `1756`. -/
theorem nodeLit1756_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1756)
      (fun v ↦ residualKernel.profStage1 v 1756) 1756 nodeLit1756 = true := by
  decide +kernel

/-- The packed pairings at the node `1757`. -/
def nodeLit1757 : ℕ := precomputed% 26775 0x7079e235e88d305d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1757)
    (fun v ↦ residualKernel.profStage1 v 1757) 1757)

/-- The check of the node `1757`. -/
theorem nodeLit1757_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1757)
      (fun v ↦ residualKernel.profStage1 v 1757) 1757 nodeLit1757 = true := by
  decide +kernel

/-- The packed pairings at the node `1758`. -/
def nodeLit1758 : ℕ := precomputed% 26775 0x7e990f2d983ad399
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1758)
    (fun v ↦ residualKernel.profStage1 v 1758) 1758)

/-- The check of the node `1758`. -/
theorem nodeLit1758_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1758)
      (fun v ↦ residualKernel.profStage1 v 1758) 1758 nodeLit1758 = true := by
  decide +kernel

/-- The packed pairings at the node `1759`. -/
def nodeLit1759 : ℕ := precomputed% 26775 0xcb4c978a74ec970d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1759)
    (fun v ↦ residualKernel.profStage1 v 1759) 1759)

/-- The check of the node `1759`. -/
theorem nodeLit1759_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1759)
      (fun v ↦ residualKernel.profStage1 v 1759) 1759 nodeLit1759 = true := by
  decide +kernel

/-- The packed pairings at the node `1760`. -/
def nodeLit1760 : ℕ := precomputed% 26775 0x82449f59a793d44b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1760)
    (fun v ↦ residualKernel.profStage1 v 1760) 1760)

/-- The check of the node `1760`. -/
theorem nodeLit1760_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1760)
      (fun v ↦ residualKernel.profStage1 v 1760) 1760 nodeLit1760 = true := by
  decide +kernel

/-- The packed pairings at the node `1761`. -/
def nodeLit1761 : ℕ := precomputed% 26775 0x7396450031470dae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1761)
    (fun v ↦ residualKernel.profStage1 v 1761) 1761)

/-- The check of the node `1761`. -/
theorem nodeLit1761_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1761)
      (fun v ↦ residualKernel.profStage1 v 1761) 1761 nodeLit1761 = true := by
  decide +kernel

/-- The packed pairings at the node `1762`. -/
def nodeLit1762 : ℕ := precomputed% 26775 0xed9d2d4894040af3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1762)
    (fun v ↦ residualKernel.profStage1 v 1762) 1762)

/-- The check of the node `1762`. -/
theorem nodeLit1762_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1762)
      (fun v ↦ residualKernel.profStage1 v 1762) 1762 nodeLit1762 = true := by
  decide +kernel

/-- The packed pairings at the node `1763`. -/
def nodeLit1763 : ℕ := precomputed% 26775 0xfac87e9889640613
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1763)
    (fun v ↦ residualKernel.profStage1 v 1763) 1763)

/-- The check of the node `1763`. -/
theorem nodeLit1763_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1763)
      (fun v ↦ residualKernel.profStage1 v 1763) 1763 nodeLit1763 = true := by
  decide +kernel

/-- The packed pairings at the node `1764`. -/
def nodeLit1764 : ℕ := precomputed% 26775 0xf6c20e5b2f1496e3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1764)
    (fun v ↦ residualKernel.profStage1 v 1764) 1764)

/-- The check of the node `1764`. -/
theorem nodeLit1764_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1764)
      (fun v ↦ residualKernel.profStage1 v 1764) 1764 nodeLit1764 = true := by
  decide +kernel

/-- The packed pairings at the node `1765`. -/
def nodeLit1765 : ℕ := precomputed% 26775 0x90e58c59e7c69638
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1765)
    (fun v ↦ residualKernel.profStage1 v 1765) 1765)

/-- The check of the node `1765`. -/
theorem nodeLit1765_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1765)
      (fun v ↦ residualKernel.profStage1 v 1765) 1765 nodeLit1765 = true := by
  decide +kernel

/-- The packed pairings at the node `1766`. -/
def nodeLit1766 : ℕ := precomputed% 26775 0xcd75d8f994c2b728
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1766)
    (fun v ↦ residualKernel.profStage1 v 1766) 1766)

/-- The check of the node `1766`. -/
theorem nodeLit1766_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1766)
      (fun v ↦ residualKernel.profStage1 v 1766) 1766 nodeLit1766 = true := by
  decide +kernel

/-- The packed pairings at the node `1767`. -/
def nodeLit1767 : ℕ := precomputed% 26775 0x40d0b377e3ac32e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1767)
    (fun v ↦ residualKernel.profStage1 v 1767) 1767)

/-- The check of the node `1767`. -/
theorem nodeLit1767_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1767)
      (fun v ↦ residualKernel.profStage1 v 1767) 1767 nodeLit1767 = true := by
  decide +kernel

/-- The packed pairings at the node `1768`. -/
def nodeLit1768 : ℕ := precomputed% 26775 0x8e7eaa523b51c87d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1768)
    (fun v ↦ residualKernel.profStage1 v 1768) 1768)

/-- The check of the node `1768`. -/
theorem nodeLit1768_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1768)
      (fun v ↦ residualKernel.profStage1 v 1768) 1768 nodeLit1768 = true := by
  decide +kernel

/-- The packed pairings at the node `1769`. -/
def nodeLit1769 : ℕ := precomputed% 26775 0x90758373323c587f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1769)
    (fun v ↦ residualKernel.profStage1 v 1769) 1769)

/-- The check of the node `1769`. -/
theorem nodeLit1769_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1769)
      (fun v ↦ residualKernel.profStage1 v 1769) 1769 nodeLit1769 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
