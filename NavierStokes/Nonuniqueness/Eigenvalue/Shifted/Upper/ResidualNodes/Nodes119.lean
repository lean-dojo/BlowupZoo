/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 1785 to 1799

For every node `j` of this range, `nodeLit1785` to `nodeLit1799` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `1785`. -/
def nodeLit1785 : ℕ := precomputed% 26775 0xf5979058eb01f9fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1785)
    (fun v ↦ residualKernel.profStage1 v 1785) 1785)

/-- The check of the node `1785`. -/
theorem nodeLit1785_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1785)
      (fun v ↦ residualKernel.profStage1 v 1785) 1785 nodeLit1785 = true := by
  decide +kernel

/-- The packed pairings at the node `1786`. -/
def nodeLit1786 : ℕ := precomputed% 26775 0xaeab5a37e6d504ed
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1786)
    (fun v ↦ residualKernel.profStage1 v 1786) 1786)

/-- The check of the node `1786`. -/
theorem nodeLit1786_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1786)
      (fun v ↦ residualKernel.profStage1 v 1786) 1786 nodeLit1786 = true := by
  decide +kernel

/-- The packed pairings at the node `1787`. -/
def nodeLit1787 : ℕ := precomputed% 26775 0x830f2a9c2e9d312f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1787)
    (fun v ↦ residualKernel.profStage1 v 1787) 1787)

/-- The check of the node `1787`. -/
theorem nodeLit1787_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1787)
      (fun v ↦ residualKernel.profStage1 v 1787) 1787 nodeLit1787 = true := by
  decide +kernel

/-- The packed pairings at the node `1788`. -/
def nodeLit1788 : ℕ := precomputed% 26775 0x999858065956a021
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1788)
    (fun v ↦ residualKernel.profStage1 v 1788) 1788)

/-- The check of the node `1788`. -/
theorem nodeLit1788_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1788)
      (fun v ↦ residualKernel.profStage1 v 1788) 1788 nodeLit1788 = true := by
  decide +kernel

/-- The packed pairings at the node `1789`. -/
def nodeLit1789 : ℕ := precomputed% 26775 0x5414ae40e17d56ae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1789)
    (fun v ↦ residualKernel.profStage1 v 1789) 1789)

/-- The check of the node `1789`. -/
theorem nodeLit1789_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1789)
      (fun v ↦ residualKernel.profStage1 v 1789) 1789 nodeLit1789 = true := by
  decide +kernel

/-- The packed pairings at the node `1790`. -/
def nodeLit1790 : ℕ := precomputed% 26775 0xa1001f227ffa5905
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1790)
    (fun v ↦ residualKernel.profStage1 v 1790) 1790)

/-- The check of the node `1790`. -/
theorem nodeLit1790_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1790)
      (fun v ↦ residualKernel.profStage1 v 1790) 1790 nodeLit1790 = true := by
  decide +kernel

/-- The packed pairings at the node `1791`. -/
def nodeLit1791 : ℕ := precomputed% 26775 0x892346e83c8fbf1c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1791)
    (fun v ↦ residualKernel.profStage1 v 1791) 1791)

/-- The check of the node `1791`. -/
theorem nodeLit1791_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1791)
      (fun v ↦ residualKernel.profStage1 v 1791) 1791 nodeLit1791 = true := by
  decide +kernel

/-- The packed pairings at the node `1792`. -/
def nodeLit1792 : ℕ := precomputed% 26775 0xddd22bf0ab25a1c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1792)
    (fun v ↦ residualKernel.profStage1 v 1792) 1792)

/-- The check of the node `1792`. -/
theorem nodeLit1792_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1792)
      (fun v ↦ residualKernel.profStage1 v 1792) 1792 nodeLit1792 = true := by
  decide +kernel

/-- The packed pairings at the node `1793`. -/
def nodeLit1793 : ℕ := precomputed% 26775 0x347000760b7465d5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1793)
    (fun v ↦ residualKernel.profStage1 v 1793) 1793)

/-- The check of the node `1793`. -/
theorem nodeLit1793_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1793)
      (fun v ↦ residualKernel.profStage1 v 1793) 1793 nodeLit1793 = true := by
  decide +kernel

/-- The packed pairings at the node `1794`. -/
def nodeLit1794 : ℕ := precomputed% 26775 0xae3fd664105e2686
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1794)
    (fun v ↦ residualKernel.profStage1 v 1794) 1794)

/-- The check of the node `1794`. -/
theorem nodeLit1794_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1794)
      (fun v ↦ residualKernel.profStage1 v 1794) 1794 nodeLit1794 = true := by
  decide +kernel

/-- The packed pairings at the node `1795`. -/
def nodeLit1795 : ℕ := precomputed% 26775 0x196acd690a5c286f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1795)
    (fun v ↦ residualKernel.profStage1 v 1795) 1795)

/-- The check of the node `1795`. -/
theorem nodeLit1795_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1795)
      (fun v ↦ residualKernel.profStage1 v 1795) 1795 nodeLit1795 = true := by
  decide +kernel

/-- The packed pairings at the node `1796`. -/
def nodeLit1796 : ℕ := precomputed% 26775 0xf017d37fd85f57f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1796)
    (fun v ↦ residualKernel.profStage1 v 1796) 1796)

/-- The check of the node `1796`. -/
theorem nodeLit1796_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1796)
      (fun v ↦ residualKernel.profStage1 v 1796) 1796 nodeLit1796 = true := by
  decide +kernel

/-- The packed pairings at the node `1797`. -/
def nodeLit1797 : ℕ := precomputed% 26775 0x12556604129389d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1797)
    (fun v ↦ residualKernel.profStage1 v 1797) 1797)

/-- The check of the node `1797`. -/
theorem nodeLit1797_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1797)
      (fun v ↦ residualKernel.profStage1 v 1797) 1797 nodeLit1797 = true := by
  decide +kernel

/-- The packed pairings at the node `1798`. -/
def nodeLit1798 : ℕ := precomputed% 26775 0xb133aff2e04740d7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1798)
    (fun v ↦ residualKernel.profStage1 v 1798) 1798)

/-- The check of the node `1798`. -/
theorem nodeLit1798_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1798)
      (fun v ↦ residualKernel.profStage1 v 1798) 1798 nodeLit1798 = true := by
  decide +kernel

/-- The packed pairings at the node `1799`. -/
def nodeLit1799 : ℕ := precomputed% 26775 0x327d9ba359bc12ad
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1799)
    (fun v ↦ residualKernel.profStage1 v 1799) 1799)

/-- The check of the node `1799`. -/
theorem nodeLit1799_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1799)
      (fun v ↦ residualKernel.profStage1 v 1799) 1799 nodeLit1799 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
