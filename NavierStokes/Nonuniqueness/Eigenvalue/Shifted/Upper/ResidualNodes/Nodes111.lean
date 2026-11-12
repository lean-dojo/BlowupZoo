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
# The residual pairings of the upper family at the nodes 1665 to 1679

For every node `j` of this range, `nodeLit1665` to `nodeLit1679` store the packed pairings of the 25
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

/-- The packed pairings at the node `1665`. -/
def nodeLit1665 : ℕ := precomputed% 26775 0xc48345749ed58216
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1665)
    (fun v ↦ residualKernel.profStage1 v 1665) 1665)

/-- The check of the node `1665`. -/
theorem nodeLit1665_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1665)
      (fun v ↦ residualKernel.profStage1 v 1665) 1665 nodeLit1665 = true := by
  decide +kernel

/-- The packed pairings at the node `1666`. -/
def nodeLit1666 : ℕ := precomputed% 26775 0x885a24238cc7937f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1666)
    (fun v ↦ residualKernel.profStage1 v 1666) 1666)

/-- The check of the node `1666`. -/
theorem nodeLit1666_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1666)
      (fun v ↦ residualKernel.profStage1 v 1666) 1666 nodeLit1666 = true := by
  decide +kernel

/-- The packed pairings at the node `1667`. -/
def nodeLit1667 : ℕ := precomputed% 26775 0xfcec6938734a5c7a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1667)
    (fun v ↦ residualKernel.profStage1 v 1667) 1667)

/-- The check of the node `1667`. -/
theorem nodeLit1667_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1667)
      (fun v ↦ residualKernel.profStage1 v 1667) 1667 nodeLit1667 = true := by
  decide +kernel

/-- The packed pairings at the node `1668`. -/
def nodeLit1668 : ℕ := precomputed% 26775 0x356c67babd94b4d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1668)
    (fun v ↦ residualKernel.profStage1 v 1668) 1668)

/-- The check of the node `1668`. -/
theorem nodeLit1668_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1668)
      (fun v ↦ residualKernel.profStage1 v 1668) 1668 nodeLit1668 = true := by
  decide +kernel

/-- The packed pairings at the node `1669`. -/
def nodeLit1669 : ℕ := precomputed% 26775 0x3722b5e42e16d650
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1669)
    (fun v ↦ residualKernel.profStage1 v 1669) 1669)

/-- The check of the node `1669`. -/
theorem nodeLit1669_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1669)
      (fun v ↦ residualKernel.profStage1 v 1669) 1669 nodeLit1669 = true := by
  decide +kernel

/-- The packed pairings at the node `1670`. -/
def nodeLit1670 : ℕ := precomputed% 26775 0x3d5c2a031f8ca2e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1670)
    (fun v ↦ residualKernel.profStage1 v 1670) 1670)

/-- The check of the node `1670`. -/
theorem nodeLit1670_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1670)
      (fun v ↦ residualKernel.profStage1 v 1670) 1670 nodeLit1670 = true := by
  decide +kernel

/-- The packed pairings at the node `1671`. -/
def nodeLit1671 : ℕ := precomputed% 26775 0x29e253db9906de24
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1671)
    (fun v ↦ residualKernel.profStage1 v 1671) 1671)

/-- The check of the node `1671`. -/
theorem nodeLit1671_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1671)
      (fun v ↦ residualKernel.profStage1 v 1671) 1671 nodeLit1671 = true := by
  decide +kernel

/-- The packed pairings at the node `1672`. -/
def nodeLit1672 : ℕ := precomputed% 26775 0xf8fb0e79df269513
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1672)
    (fun v ↦ residualKernel.profStage1 v 1672) 1672)

/-- The check of the node `1672`. -/
theorem nodeLit1672_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1672)
      (fun v ↦ residualKernel.profStage1 v 1672) 1672 nodeLit1672 = true := by
  decide +kernel

/-- The packed pairings at the node `1673`. -/
def nodeLit1673 : ℕ := precomputed% 26775 0xeec2f26ffde8e1ba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1673)
    (fun v ↦ residualKernel.profStage1 v 1673) 1673)

/-- The check of the node `1673`. -/
theorem nodeLit1673_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1673)
      (fun v ↦ residualKernel.profStage1 v 1673) 1673 nodeLit1673 = true := by
  decide +kernel

/-- The packed pairings at the node `1674`. -/
def nodeLit1674 : ℕ := precomputed% 26775 0x1777c016b731ab29
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1674)
    (fun v ↦ residualKernel.profStage1 v 1674) 1674)

/-- The check of the node `1674`. -/
theorem nodeLit1674_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1674)
      (fun v ↦ residualKernel.profStage1 v 1674) 1674 nodeLit1674 = true := by
  decide +kernel

/-- The packed pairings at the node `1675`. -/
def nodeLit1675 : ℕ := precomputed% 26775 0x925b3dcc8509ce63
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1675)
    (fun v ↦ residualKernel.profStage1 v 1675) 1675)

/-- The check of the node `1675`. -/
theorem nodeLit1675_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1675)
      (fun v ↦ residualKernel.profStage1 v 1675) 1675 nodeLit1675 = true := by
  decide +kernel

/-- The packed pairings at the node `1676`. -/
def nodeLit1676 : ℕ := precomputed% 26775 0x6b2408c14960c636
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1676)
    (fun v ↦ residualKernel.profStage1 v 1676) 1676)

/-- The check of the node `1676`. -/
theorem nodeLit1676_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1676)
      (fun v ↦ residualKernel.profStage1 v 1676) 1676 nodeLit1676 = true := by
  decide +kernel

/-- The packed pairings at the node `1677`. -/
def nodeLit1677 : ℕ := precomputed% 26775 0xbe4bb684474cf315
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1677)
    (fun v ↦ residualKernel.profStage1 v 1677) 1677)

/-- The check of the node `1677`. -/
theorem nodeLit1677_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1677)
      (fun v ↦ residualKernel.profStage1 v 1677) 1677 nodeLit1677 = true := by
  decide +kernel

/-- The packed pairings at the node `1678`. -/
def nodeLit1678 : ℕ := precomputed% 26775 0x45e91a90309b3ba7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1678)
    (fun v ↦ residualKernel.profStage1 v 1678) 1678)

/-- The check of the node `1678`. -/
theorem nodeLit1678_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1678)
      (fun v ↦ residualKernel.profStage1 v 1678) 1678 nodeLit1678 = true := by
  decide +kernel

/-- The packed pairings at the node `1679`. -/
def nodeLit1679 : ℕ := precomputed% 26775 0x1258fab0d8a25182
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1679)
    (fun v ↦ residualKernel.profStage1 v 1679) 1679)

/-- The check of the node `1679`. -/
theorem nodeLit1679_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1679)
      (fun v ↦ residualKernel.profStage1 v 1679) 1679 nodeLit1679 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
