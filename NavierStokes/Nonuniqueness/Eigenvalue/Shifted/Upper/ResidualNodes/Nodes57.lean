/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 1710 to 1739

For every node `j` of this range, `nodeLit1710` to `nodeLit1739` store the packed pairings of the 25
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

/-- The packed pairings at the node `1725`. -/
def nodeLit1725 : ℕ := precomputed% 26775 0x158f7d9d0d84b59d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1725)
    (fun v ↦ residualKernel.profStage1 v 1725) 1725)

/-- The check of the node `1725`. -/
theorem nodeLit1725_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1725)
      (fun v ↦ residualKernel.profStage1 v 1725) 1725 nodeLit1725 = true := by
  decide +kernel

/-- The packed pairings at the node `1726`. -/
def nodeLit1726 : ℕ := precomputed% 26775 0x38d94779d0acc7ee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1726)
    (fun v ↦ residualKernel.profStage1 v 1726) 1726)

/-- The check of the node `1726`. -/
theorem nodeLit1726_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1726)
      (fun v ↦ residualKernel.profStage1 v 1726) 1726 nodeLit1726 = true := by
  decide +kernel

/-- The packed pairings at the node `1727`. -/
def nodeLit1727 : ℕ := precomputed% 26775 0x940345e9024be8b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1727)
    (fun v ↦ residualKernel.profStage1 v 1727) 1727)

/-- The check of the node `1727`. -/
theorem nodeLit1727_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1727)
      (fun v ↦ residualKernel.profStage1 v 1727) 1727 nodeLit1727 = true := by
  decide +kernel

/-- The packed pairings at the node `1728`. -/
def nodeLit1728 : ℕ := precomputed% 26775 0xbb7e28654d80bcc5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1728)
    (fun v ↦ residualKernel.profStage1 v 1728) 1728)

/-- The check of the node `1728`. -/
theorem nodeLit1728_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1728)
      (fun v ↦ residualKernel.profStage1 v 1728) 1728 nodeLit1728 = true := by
  decide +kernel

/-- The packed pairings at the node `1729`. -/
def nodeLit1729 : ℕ := precomputed% 26775 0x976dc0f32271d443
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1729)
    (fun v ↦ residualKernel.profStage1 v 1729) 1729)

/-- The check of the node `1729`. -/
theorem nodeLit1729_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1729)
      (fun v ↦ residualKernel.profStage1 v 1729) 1729 nodeLit1729 = true := by
  decide +kernel

/-- The packed pairings at the node `1730`. -/
def nodeLit1730 : ℕ := precomputed% 26775 0xe9d4356f0b6f9ef6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1730)
    (fun v ↦ residualKernel.profStage1 v 1730) 1730)

/-- The check of the node `1730`. -/
theorem nodeLit1730_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1730)
      (fun v ↦ residualKernel.profStage1 v 1730) 1730 nodeLit1730 = true := by
  decide +kernel

/-- The packed pairings at the node `1731`. -/
def nodeLit1731 : ℕ := precomputed% 26775 0x5661674e9b8d03fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1731)
    (fun v ↦ residualKernel.profStage1 v 1731) 1731)

/-- The check of the node `1731`. -/
theorem nodeLit1731_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1731)
      (fun v ↦ residualKernel.profStage1 v 1731) 1731 nodeLit1731 = true := by
  decide +kernel

/-- The packed pairings at the node `1732`. -/
def nodeLit1732 : ℕ := precomputed% 26775 0x29a8ace021646081
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1732)
    (fun v ↦ residualKernel.profStage1 v 1732) 1732)

/-- The check of the node `1732`. -/
theorem nodeLit1732_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1732)
      (fun v ↦ residualKernel.profStage1 v 1732) 1732 nodeLit1732 = true := by
  decide +kernel

/-- The packed pairings at the node `1733`. -/
def nodeLit1733 : ℕ := precomputed% 26775 0xda5091f81d146973
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1733)
    (fun v ↦ residualKernel.profStage1 v 1733) 1733)

/-- The check of the node `1733`. -/
theorem nodeLit1733_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1733)
      (fun v ↦ residualKernel.profStage1 v 1733) 1733 nodeLit1733 = true := by
  decide +kernel

/-- The packed pairings at the node `1734`. -/
def nodeLit1734 : ℕ := precomputed% 26775 0xfe899e2d76c3c26c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1734)
    (fun v ↦ residualKernel.profStage1 v 1734) 1734)

/-- The check of the node `1734`. -/
theorem nodeLit1734_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1734)
      (fun v ↦ residualKernel.profStage1 v 1734) 1734 nodeLit1734 = true := by
  decide +kernel

/-- The packed pairings at the node `1735`. -/
def nodeLit1735 : ℕ := precomputed% 26775 0x7bcea9b505da4785
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1735)
    (fun v ↦ residualKernel.profStage1 v 1735) 1735)

/-- The check of the node `1735`. -/
theorem nodeLit1735_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1735)
      (fun v ↦ residualKernel.profStage1 v 1735) 1735 nodeLit1735 = true := by
  decide +kernel

/-- The packed pairings at the node `1736`. -/
def nodeLit1736 : ℕ := precomputed% 26775 0x12573fc59b480fc4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1736)
    (fun v ↦ residualKernel.profStage1 v 1736) 1736)

/-- The check of the node `1736`. -/
theorem nodeLit1736_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1736)
      (fun v ↦ residualKernel.profStage1 v 1736) 1736 nodeLit1736 = true := by
  decide +kernel

/-- The packed pairings at the node `1737`. -/
def nodeLit1737 : ℕ := precomputed% 26775 0xac51a0af87ab36b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1737)
    (fun v ↦ residualKernel.profStage1 v 1737) 1737)

/-- The check of the node `1737`. -/
theorem nodeLit1737_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1737)
      (fun v ↦ residualKernel.profStage1 v 1737) 1737 nodeLit1737 = true := by
  decide +kernel

/-- The packed pairings at the node `1738`. -/
def nodeLit1738 : ℕ := precomputed% 26775 0xfaf638d781902497
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1738)
    (fun v ↦ residualKernel.profStage1 v 1738) 1738)

/-- The check of the node `1738`. -/
theorem nodeLit1738_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1738)
      (fun v ↦ residualKernel.profStage1 v 1738) 1738 nodeLit1738 = true := by
  decide +kernel

/-- The packed pairings at the node `1739`. -/
def nodeLit1739 : ℕ := precomputed% 26775 0x7a2171263a314c1b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1739)
    (fun v ↦ residualKernel.profStage1 v 1739) 1739)

/-- The check of the node `1739`. -/
theorem nodeLit1739_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1739)
      (fun v ↦ residualKernel.profStage1 v 1739) 1739 nodeLit1739 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
