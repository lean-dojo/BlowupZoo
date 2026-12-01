/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.ResidualInstance -- shake: keep

/-!
# The residual pairings at the nodes 1750 to 1774

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1750`. -/
def resNode1750 : ℕ := precomputed% 26775 0x6369d534e1ffd989
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1750)
    (fun v ↦ residualKernel.profStage1 v 1750) 1750)

/-- At `β = 1750π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1750`. -/
theorem resNode1750_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1750)
      (fun v ↦ residualKernel.profStage1 v 1750) 1750 resNode1750 = true := by
  decide +kernel

/-- The packed pairings at the node `1751`. -/
def resNode1751 : ℕ := precomputed% 26775 0x6fa7f15939299564
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1751)
    (fun v ↦ residualKernel.profStage1 v 1751) 1751)

/-- At `β = 1751π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1751`. -/
theorem resNode1751_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1751)
      (fun v ↦ residualKernel.profStage1 v 1751) 1751 resNode1751 = true := by
  decide +kernel

/-- The packed pairings at the node `1752`. -/
def resNode1752 : ℕ := precomputed% 26775 0xfa553556532e4d20
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1752)
    (fun v ↦ residualKernel.profStage1 v 1752) 1752)

/-- At `β = 1752π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1752`. -/
theorem resNode1752_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1752)
      (fun v ↦ residualKernel.profStage1 v 1752) 1752 resNode1752 = true := by
  decide +kernel

/-- The packed pairings at the node `1753`. -/
def resNode1753 : ℕ := precomputed% 26775 0x0f00b71074a8f403
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1753)
    (fun v ↦ residualKernel.profStage1 v 1753) 1753)

/-- At `β = 1753π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1753`. -/
theorem resNode1753_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1753)
      (fun v ↦ residualKernel.profStage1 v 1753) 1753 resNode1753 = true := by
  decide +kernel

/-- The packed pairings at the node `1754`. -/
def resNode1754 : ℕ := precomputed% 26775 0xd9b1f2d2f03eebc9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1754)
    (fun v ↦ residualKernel.profStage1 v 1754) 1754)

/-- At `β = 1754π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1754`. -/
theorem resNode1754_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1754)
      (fun v ↦ residualKernel.profStage1 v 1754) 1754 resNode1754 = true := by
  decide +kernel

/-- The packed pairings at the node `1755`. -/
def resNode1755 : ℕ := precomputed% 26775 0xc1171a320be57b8f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1755)
    (fun v ↦ residualKernel.profStage1 v 1755) 1755)

/-- At `β = 1755π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1755`. -/
theorem resNode1755_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1755)
      (fun v ↦ residualKernel.profStage1 v 1755) 1755 resNode1755 = true := by
  decide +kernel

/-- The packed pairings at the node `1756`. -/
def resNode1756 : ℕ := precomputed% 26775 0xe599bad1fab8b432
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1756)
    (fun v ↦ residualKernel.profStage1 v 1756) 1756)

/-- At `β = 1756π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1756`. -/
theorem resNode1756_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1756)
      (fun v ↦ residualKernel.profStage1 v 1756) 1756 resNode1756 = true := by
  decide +kernel

/-- The packed pairings at the node `1757`. -/
def resNode1757 : ℕ := precomputed% 26775 0x3397c89fe4b00939
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1757)
    (fun v ↦ residualKernel.profStage1 v 1757) 1757)

/-- At `β = 1757π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1757`. -/
theorem resNode1757_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1757)
      (fun v ↦ residualKernel.profStage1 v 1757) 1757 resNode1757 = true := by
  decide +kernel

/-- The packed pairings at the node `1758`. -/
def resNode1758 : ℕ := precomputed% 26775 0x5d2c9544f46795ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1758)
    (fun v ↦ residualKernel.profStage1 v 1758) 1758)

/-- At `β = 1758π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1758`. -/
theorem resNode1758_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1758)
      (fun v ↦ residualKernel.profStage1 v 1758) 1758 resNode1758 = true := by
  decide +kernel

/-- The packed pairings at the node `1759`. -/
def resNode1759 : ℕ := precomputed% 26775 0x9f87659f0a8bf3c9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1759)
    (fun v ↦ residualKernel.profStage1 v 1759) 1759)

/-- At `β = 1759π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1759`. -/
theorem resNode1759_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1759)
      (fun v ↦ residualKernel.profStage1 v 1759) 1759 resNode1759 = true := by
  decide +kernel

/-- The packed pairings at the node `1760`. -/
def resNode1760 : ℕ := precomputed% 26775 0xd5119888e530cd93
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1760)
    (fun v ↦ residualKernel.profStage1 v 1760) 1760)

/-- At `β = 1760π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1760`. -/
theorem resNode1760_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1760)
      (fun v ↦ residualKernel.profStage1 v 1760) 1760 resNode1760 = true := by
  decide +kernel

/-- The packed pairings at the node `1761`. -/
def resNode1761 : ℕ := precomputed% 26775 0xdb2a49b2737f8b01
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1761)
    (fun v ↦ residualKernel.profStage1 v 1761) 1761)

/-- At `β = 1761π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1761`. -/
theorem resNode1761_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1761)
      (fun v ↦ residualKernel.profStage1 v 1761) 1761 resNode1761 = true := by
  decide +kernel

/-- The packed pairings at the node `1762`. -/
def resNode1762 : ℕ := precomputed% 26775 0x8cb9dff3e18a1030
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1762)
    (fun v ↦ residualKernel.profStage1 v 1762) 1762)

/-- At `β = 1762π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1762`. -/
theorem resNode1762_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1762)
      (fun v ↦ residualKernel.profStage1 v 1762) 1762 resNode1762 = true := by
  decide +kernel

/-- The packed pairings at the node `1763`. -/
def resNode1763 : ℕ := precomputed% 26775 0xc5060cf5d484d54b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1763)
    (fun v ↦ residualKernel.profStage1 v 1763) 1763)

/-- At `β = 1763π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1763`. -/
theorem resNode1763_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1763)
      (fun v ↦ residualKernel.profStage1 v 1763) 1763 resNode1763 = true := by
  decide +kernel

/-- The packed pairings at the node `1764`. -/
def resNode1764 : ℕ := precomputed% 26775 0xe2dcece624465c19
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1764)
    (fun v ↦ residualKernel.profStage1 v 1764) 1764)

/-- At `β = 1764π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1764`. -/
theorem resNode1764_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1764)
      (fun v ↦ residualKernel.profStage1 v 1764) 1764 resNode1764 = true := by
  decide +kernel

/-- The packed pairings at the node `1765`. -/
def resNode1765 : ℕ := precomputed% 26775 0x527dd6225a8a5ad2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1765)
    (fun v ↦ residualKernel.profStage1 v 1765) 1765)

/-- At `β = 1765π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1765`. -/
theorem resNode1765_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1765)
      (fun v ↦ residualKernel.profStage1 v 1765) 1765 resNode1765 = true := by
  decide +kernel

/-- The packed pairings at the node `1766`. -/
def resNode1766 : ℕ := precomputed% 26775 0xbd228590d5a869f1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1766)
    (fun v ↦ residualKernel.profStage1 v 1766) 1766)

/-- At `β = 1766π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1766`. -/
theorem resNode1766_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1766)
      (fun v ↦ residualKernel.profStage1 v 1766) 1766 resNode1766 = true := by
  decide +kernel

/-- The packed pairings at the node `1767`. -/
def resNode1767 : ℕ := precomputed% 26775 0x229d3ec01ce8ecee
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1767)
    (fun v ↦ residualKernel.profStage1 v 1767) 1767)

/-- At `β = 1767π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1767`. -/
theorem resNode1767_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1767)
      (fun v ↦ residualKernel.profStage1 v 1767) 1767 resNode1767 = true := by
  decide +kernel

/-- The packed pairings at the node `1768`. -/
def resNode1768 : ℕ := precomputed% 26775 0xccee0267d3096903
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1768)
    (fun v ↦ residualKernel.profStage1 v 1768) 1768)

/-- At `β = 1768π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1768`. -/
theorem resNode1768_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1768)
      (fun v ↦ residualKernel.profStage1 v 1768) 1768 resNode1768 = true := by
  decide +kernel

/-- The packed pairings at the node `1769`. -/
def resNode1769 : ℕ := precomputed% 26775 0xeff6ccea3a6d20da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1769)
    (fun v ↦ residualKernel.profStage1 v 1769) 1769)

/-- At `β = 1769π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1769`. -/
theorem resNode1769_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1769)
      (fun v ↦ residualKernel.profStage1 v 1769) 1769 resNode1769 = true := by
  decide +kernel

/-- The packed pairings at the node `1770`. -/
def resNode1770 : ℕ := precomputed% 26775 0x10ea5c6f042ae192
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1770)
    (fun v ↦ residualKernel.profStage1 v 1770) 1770)

/-- At `β = 1770π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1770`. -/
theorem resNode1770_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1770)
      (fun v ↦ residualKernel.profStage1 v 1770) 1770 resNode1770 = true := by
  decide +kernel

/-- The packed pairings at the node `1771`. -/
def resNode1771 : ℕ := precomputed% 26775 0x8a6569cd1b68e799
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1771)
    (fun v ↦ residualKernel.profStage1 v 1771) 1771)

/-- At `β = 1771π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1771`. -/
theorem resNode1771_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1771)
      (fun v ↦ residualKernel.profStage1 v 1771) 1771 resNode1771 = true := by
  decide +kernel

/-- The packed pairings at the node `1772`. -/
def resNode1772 : ℕ := precomputed% 26775 0xf445c4bc15b29197
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1772)
    (fun v ↦ residualKernel.profStage1 v 1772) 1772)

/-- At `β = 1772π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1772`. -/
theorem resNode1772_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1772)
      (fun v ↦ residualKernel.profStage1 v 1772) 1772 resNode1772 = true := by
  decide +kernel

/-- The packed pairings at the node `1773`. -/
def resNode1773 : ℕ := precomputed% 26775 0x0123e6d7086ef7a7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1773)
    (fun v ↦ residualKernel.profStage1 v 1773) 1773)

/-- At `β = 1773π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1773`. -/
theorem resNode1773_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1773)
      (fun v ↦ residualKernel.profStage1 v 1773) 1773 resNode1773 = true := by
  decide +kernel

/-- The packed pairings at the node `1774`. -/
def resNode1774 : ℕ := precomputed% 26775 0x2d74a92b736db1f8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1774)
    (fun v ↦ residualKernel.profStage1 v 1774) 1774)

/-- At `β = 1774π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1774`. -/
theorem resNode1774_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1774)
      (fun v ↦ residualKernel.profStage1 v 1774) 1774 resNode1774 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
