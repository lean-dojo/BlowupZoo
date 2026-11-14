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
# The residual pairings of the upper family at the nodes 1770 to 1784

For every node `j` of this range, `nodeLit1770` to `nodeLit1784` store the packed pairings of the 25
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

/-- The packed pairings at the node `1770`. -/
def nodeLit1770 : ℕ := precomputed% 26775 0x7e79ee865d255b9e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1770)
    (fun v ↦ residualKernel.profStage1 v 1770) 1770)

/-- The check of the node `1770`. -/
theorem nodeLit1770_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1770)
      (fun v ↦ residualKernel.profStage1 v 1770) 1770 nodeLit1770 = true := by
  decide +kernel

/-- The packed pairings at the node `1771`. -/
def nodeLit1771 : ℕ := precomputed% 26775 0xe0cebde2608f491d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1771)
    (fun v ↦ residualKernel.profStage1 v 1771) 1771)

/-- The check of the node `1771`. -/
theorem nodeLit1771_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1771)
      (fun v ↦ residualKernel.profStage1 v 1771) 1771 nodeLit1771 = true := by
  decide +kernel

/-- The packed pairings at the node `1772`. -/
def nodeLit1772 : ℕ := precomputed% 26775 0x291ed8563ad85311
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1772)
    (fun v ↦ residualKernel.profStage1 v 1772) 1772)

/-- The check of the node `1772`. -/
theorem nodeLit1772_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1772)
      (fun v ↦ residualKernel.profStage1 v 1772) 1772 nodeLit1772 = true := by
  decide +kernel

/-- The packed pairings at the node `1773`. -/
def nodeLit1773 : ℕ := precomputed% 26775 0x047cb61a2145a09f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1773)
    (fun v ↦ residualKernel.profStage1 v 1773) 1773)

/-- The check of the node `1773`. -/
theorem nodeLit1773_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1773)
      (fun v ↦ residualKernel.profStage1 v 1773) 1773 nodeLit1773 = true := by
  decide +kernel

/-- The packed pairings at the node `1774`. -/
def nodeLit1774 : ℕ := precomputed% 26775 0xd5bd96d72b30c26d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1774)
    (fun v ↦ residualKernel.profStage1 v 1774) 1774)

/-- The check of the node `1774`. -/
theorem nodeLit1774_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1774)
      (fun v ↦ residualKernel.profStage1 v 1774) 1774 nodeLit1774 = true := by
  decide +kernel

/-- The packed pairings at the node `1775`. -/
def nodeLit1775 : ℕ := precomputed% 26775 0xf19735745710566d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1775)
    (fun v ↦ residualKernel.profStage1 v 1775) 1775)

/-- The check of the node `1775`. -/
theorem nodeLit1775_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1775)
      (fun v ↦ residualKernel.profStage1 v 1775) 1775 nodeLit1775 = true := by
  decide +kernel

/-- The packed pairings at the node `1776`. -/
def nodeLit1776 : ℕ := precomputed% 26775 0xa893b45d5ed17158
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1776)
    (fun v ↦ residualKernel.profStage1 v 1776) 1776)

/-- The check of the node `1776`. -/
theorem nodeLit1776_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1776)
      (fun v ↦ residualKernel.profStage1 v 1776) 1776 nodeLit1776 = true := by
  decide +kernel

/-- The packed pairings at the node `1777`. -/
def nodeLit1777 : ℕ := precomputed% 26775 0x3c142fb33e7a6d3e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1777)
    (fun v ↦ residualKernel.profStage1 v 1777) 1777)

/-- The check of the node `1777`. -/
theorem nodeLit1777_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1777)
      (fun v ↦ residualKernel.profStage1 v 1777) 1777 nodeLit1777 = true := by
  decide +kernel

/-- The packed pairings at the node `1778`. -/
def nodeLit1778 : ℕ := precomputed% 26775 0x2f7b5c981a1f2fbb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1778)
    (fun v ↦ residualKernel.profStage1 v 1778) 1778)

/-- The check of the node `1778`. -/
theorem nodeLit1778_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1778)
      (fun v ↦ residualKernel.profStage1 v 1778) 1778 nodeLit1778 = true := by
  decide +kernel

/-- The packed pairings at the node `1779`. -/
def nodeLit1779 : ℕ := precomputed% 26775 0x595165dc1c419fe3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1779)
    (fun v ↦ residualKernel.profStage1 v 1779) 1779)

/-- The check of the node `1779`. -/
theorem nodeLit1779_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1779)
      (fun v ↦ residualKernel.profStage1 v 1779) 1779 nodeLit1779 = true := by
  decide +kernel

/-- The packed pairings at the node `1780`. -/
def nodeLit1780 : ℕ := precomputed% 26775 0x561c29ea5d8dbcbc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1780)
    (fun v ↦ residualKernel.profStage1 v 1780) 1780)

/-- The check of the node `1780`. -/
theorem nodeLit1780_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1780)
      (fun v ↦ residualKernel.profStage1 v 1780) 1780 nodeLit1780 = true := by
  decide +kernel

/-- The packed pairings at the node `1781`. -/
def nodeLit1781 : ℕ := precomputed% 26775 0x78f0779575863d91
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1781)
    (fun v ↦ residualKernel.profStage1 v 1781) 1781)

/-- The check of the node `1781`. -/
theorem nodeLit1781_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1781)
      (fun v ↦ residualKernel.profStage1 v 1781) 1781 nodeLit1781 = true := by
  decide +kernel

/-- The packed pairings at the node `1782`. -/
def nodeLit1782 : ℕ := precomputed% 26775 0xfa8b513ce72db048
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1782)
    (fun v ↦ residualKernel.profStage1 v 1782) 1782)

/-- The check of the node `1782`. -/
theorem nodeLit1782_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1782)
      (fun v ↦ residualKernel.profStage1 v 1782) 1782 nodeLit1782 = true := by
  decide +kernel

/-- The packed pairings at the node `1783`. -/
def nodeLit1783 : ℕ := precomputed% 26775 0x47346df0bb1eaaba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1783)
    (fun v ↦ residualKernel.profStage1 v 1783) 1783)

/-- The check of the node `1783`. -/
theorem nodeLit1783_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1783)
      (fun v ↦ residualKernel.profStage1 v 1783) 1783 nodeLit1783 = true := by
  decide +kernel

/-- The packed pairings at the node `1784`. -/
def nodeLit1784 : ℕ := precomputed% 26775 0xa65b9856a78dca9b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1784)
    (fun v ↦ residualKernel.profStage1 v 1784) 1784)

/-- The check of the node `1784`. -/
theorem nodeLit1784_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1784)
      (fun v ↦ residualKernel.profStage1 v 1784) 1784 nodeLit1784 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
