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
# The residual pairings of the upper family at the nodes 1710 to 1724

For every node `j` of this range, `nodeLit1710` to `nodeLit1724` store the packed pairings of the 25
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

/-- The packed pairings at the node `1710`. -/
def nodeLit1710 : ℕ := precomputed% 26775 0x5a10e69ee6dc4697
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1710)
    (fun v ↦ residualKernel.profStage1 v 1710) 1710)

/-- The check of the node `1710`. -/
theorem nodeLit1710_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1710)
      (fun v ↦ residualKernel.profStage1 v 1710) 1710 nodeLit1710 = true := by
  decide +kernel

/-- The packed pairings at the node `1711`. -/
def nodeLit1711 : ℕ := precomputed% 26775 0xce43595628bc7016
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1711)
    (fun v ↦ residualKernel.profStage1 v 1711) 1711)

/-- The check of the node `1711`. -/
theorem nodeLit1711_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1711)
      (fun v ↦ residualKernel.profStage1 v 1711) 1711 nodeLit1711 = true := by
  decide +kernel

/-- The packed pairings at the node `1712`. -/
def nodeLit1712 : ℕ := precomputed% 26775 0x8829fa0edaf8b272
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1712)
    (fun v ↦ residualKernel.profStage1 v 1712) 1712)

/-- The check of the node `1712`. -/
theorem nodeLit1712_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1712)
      (fun v ↦ residualKernel.profStage1 v 1712) 1712 nodeLit1712 = true := by
  decide +kernel

/-- The packed pairings at the node `1713`. -/
def nodeLit1713 : ℕ := precomputed% 26775 0xaabb669c2d4a69b2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1713)
    (fun v ↦ residualKernel.profStage1 v 1713) 1713)

/-- The check of the node `1713`. -/
theorem nodeLit1713_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1713)
      (fun v ↦ residualKernel.profStage1 v 1713) 1713 nodeLit1713 = true := by
  decide +kernel

/-- The packed pairings at the node `1714`. -/
def nodeLit1714 : ℕ := precomputed% 26775 0x17539f472fe0127d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1714)
    (fun v ↦ residualKernel.profStage1 v 1714) 1714)

/-- The check of the node `1714`. -/
theorem nodeLit1714_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1714)
      (fun v ↦ residualKernel.profStage1 v 1714) 1714 nodeLit1714 = true := by
  decide +kernel

/-- The packed pairings at the node `1715`. -/
def nodeLit1715 : ℕ := precomputed% 26775 0xceccb5d0f4bebf9c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1715)
    (fun v ↦ residualKernel.profStage1 v 1715) 1715)

/-- The check of the node `1715`. -/
theorem nodeLit1715_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1715)
      (fun v ↦ residualKernel.profStage1 v 1715) 1715 nodeLit1715 = true := by
  decide +kernel

/-- The packed pairings at the node `1716`. -/
def nodeLit1716 : ℕ := precomputed% 26775 0x0252c34d384ed798
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1716)
    (fun v ↦ residualKernel.profStage1 v 1716) 1716)

/-- The check of the node `1716`. -/
theorem nodeLit1716_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1716)
      (fun v ↦ residualKernel.profStage1 v 1716) 1716 nodeLit1716 = true := by
  decide +kernel

/-- The packed pairings at the node `1717`. -/
def nodeLit1717 : ℕ := precomputed% 26775 0x8326d8f316aa0f89
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1717)
    (fun v ↦ residualKernel.profStage1 v 1717) 1717)

/-- The check of the node `1717`. -/
theorem nodeLit1717_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1717)
      (fun v ↦ residualKernel.profStage1 v 1717) 1717 nodeLit1717 = true := by
  decide +kernel

/-- The packed pairings at the node `1718`. -/
def nodeLit1718 : ℕ := precomputed% 26775 0xf2935528a3f63054
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1718)
    (fun v ↦ residualKernel.profStage1 v 1718) 1718)

/-- The check of the node `1718`. -/
theorem nodeLit1718_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1718)
      (fun v ↦ residualKernel.profStage1 v 1718) 1718 nodeLit1718 = true := by
  decide +kernel

/-- The packed pairings at the node `1719`. -/
def nodeLit1719 : ℕ := precomputed% 26775 0xfd0e487ae2ea8bba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1719)
    (fun v ↦ residualKernel.profStage1 v 1719) 1719)

/-- The check of the node `1719`. -/
theorem nodeLit1719_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1719)
      (fun v ↦ residualKernel.profStage1 v 1719) 1719 nodeLit1719 = true := by
  decide +kernel

/-- The packed pairings at the node `1720`. -/
def nodeLit1720 : ℕ := precomputed% 26775 0xcbc7a470a955a3de
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1720)
    (fun v ↦ residualKernel.profStage1 v 1720) 1720)

/-- The check of the node `1720`. -/
theorem nodeLit1720_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1720)
      (fun v ↦ residualKernel.profStage1 v 1720) 1720 nodeLit1720 = true := by
  decide +kernel

/-- The packed pairings at the node `1721`. -/
def nodeLit1721 : ℕ := precomputed% 26775 0x3ee133dd47422954
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1721)
    (fun v ↦ residualKernel.profStage1 v 1721) 1721)

/-- The check of the node `1721`. -/
theorem nodeLit1721_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1721)
      (fun v ↦ residualKernel.profStage1 v 1721) 1721 nodeLit1721 = true := by
  decide +kernel

/-- The packed pairings at the node `1722`. -/
def nodeLit1722 : ℕ := precomputed% 26775 0x74f4e5fbbc291d73
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1722)
    (fun v ↦ residualKernel.profStage1 v 1722) 1722)

/-- The check of the node `1722`. -/
theorem nodeLit1722_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1722)
      (fun v ↦ residualKernel.profStage1 v 1722) 1722 nodeLit1722 = true := by
  decide +kernel

/-- The packed pairings at the node `1723`. -/
def nodeLit1723 : ℕ := precomputed% 26775 0x96ea109a2b8b939f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1723)
    (fun v ↦ residualKernel.profStage1 v 1723) 1723)

/-- The check of the node `1723`. -/
theorem nodeLit1723_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1723)
      (fun v ↦ residualKernel.profStage1 v 1723) 1723 nodeLit1723 = true := by
  decide +kernel

/-- The packed pairings at the node `1724`. -/
def nodeLit1724 : ℕ := precomputed% 26775 0xeca4771e7c024404
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1724)
    (fun v ↦ residualKernel.profStage1 v 1724) 1724)

/-- The check of the node `1724`. -/
theorem nodeLit1724_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1724)
      (fun v ↦ residualKernel.profStage1 v 1724) 1724 nodeLit1724 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
