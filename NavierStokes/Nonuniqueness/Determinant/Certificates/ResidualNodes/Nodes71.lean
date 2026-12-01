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
# The residual pairings at the nodes 1775 to 1799

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1775`. -/
def resNode1775 : ℕ := precomputed% 26775 0xb0e465483135dd51
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1775)
    (fun v ↦ residualKernel.profStage1 v 1775) 1775)

/-- At `β = 1775π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1775`. -/
theorem resNode1775_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1775)
      (fun v ↦ residualKernel.profStage1 v 1775) 1775 resNode1775 = true := by
  decide +kernel

/-- The packed pairings at the node `1776`. -/
def resNode1776 : ℕ := precomputed% 26775 0x089875aa4b615afb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1776)
    (fun v ↦ residualKernel.profStage1 v 1776) 1776)

/-- At `β = 1776π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1776`. -/
theorem resNode1776_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1776)
      (fun v ↦ residualKernel.profStage1 v 1776) 1776 resNode1776 = true := by
  decide +kernel

/-- The packed pairings at the node `1777`. -/
def resNode1777 : ℕ := precomputed% 26775 0x2c2153183ad4edc9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1777)
    (fun v ↦ residualKernel.profStage1 v 1777) 1777)

/-- At `β = 1777π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1777`. -/
theorem resNode1777_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1777)
      (fun v ↦ residualKernel.profStage1 v 1777) 1777 resNode1777 = true := by
  decide +kernel

/-- The packed pairings at the node `1778`. -/
def resNode1778 : ℕ := precomputed% 26775 0x5fd042e7bed4d464
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1778)
    (fun v ↦ residualKernel.profStage1 v 1778) 1778)

/-- At `β = 1778π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1778`. -/
theorem resNode1778_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1778)
      (fun v ↦ residualKernel.profStage1 v 1778) 1778 resNode1778 = true := by
  decide +kernel

/-- The packed pairings at the node `1779`. -/
def resNode1779 : ℕ := precomputed% 26775 0xa616fc956f34b489
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1779)
    (fun v ↦ residualKernel.profStage1 v 1779) 1779)

/-- At `β = 1779π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1779`. -/
theorem resNode1779_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1779)
      (fun v ↦ residualKernel.profStage1 v 1779) 1779 resNode1779 = true := by
  decide +kernel

/-- The packed pairings at the node `1780`. -/
def resNode1780 : ℕ := precomputed% 26775 0x6608849dc11e6820
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1780)
    (fun v ↦ residualKernel.profStage1 v 1780) 1780)

/-- At `β = 1780π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1780`. -/
theorem resNode1780_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1780)
      (fun v ↦ residualKernel.profStage1 v 1780) 1780 resNode1780 = true := by
  decide +kernel

/-- The packed pairings at the node `1781`. -/
def resNode1781 : ℕ := precomputed% 26775 0x5d6f443d0aed1cc4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1781)
    (fun v ↦ residualKernel.profStage1 v 1781) 1781)

/-- At `β = 1781π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1781`. -/
theorem resNode1781_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1781)
      (fun v ↦ residualKernel.profStage1 v 1781) 1781 resNode1781 = true := by
  decide +kernel

/-- The packed pairings at the node `1782`. -/
def resNode1782 : ℕ := precomputed% 26775 0xc7f8bf79c170d690
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1782)
    (fun v ↦ residualKernel.profStage1 v 1782) 1782)

/-- At `β = 1782π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1782`. -/
theorem resNode1782_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1782)
      (fun v ↦ residualKernel.profStage1 v 1782) 1782 resNode1782 = true := by
  decide +kernel

/-- The packed pairings at the node `1783`. -/
def resNode1783 : ℕ := precomputed% 26775 0xafe9970a746072ba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1783)
    (fun v ↦ residualKernel.profStage1 v 1783) 1783)

/-- At `β = 1783π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1783`. -/
theorem resNode1783_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1783)
      (fun v ↦ residualKernel.profStage1 v 1783) 1783 resNode1783 = true := by
  decide +kernel

/-- The packed pairings at the node `1784`. -/
def resNode1784 : ℕ := precomputed% 26775 0xc898c218c2bba3d2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1784)
    (fun v ↦ residualKernel.profStage1 v 1784) 1784)

/-- At `β = 1784π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1784`. -/
theorem resNode1784_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1784)
      (fun v ↦ residualKernel.profStage1 v 1784) 1784 resNode1784 = true := by
  decide +kernel

/-- The packed pairings at the node `1785`. -/
def resNode1785 : ℕ := precomputed% 26775 0x87526a6eee47f2ab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1785)
    (fun v ↦ residualKernel.profStage1 v 1785) 1785)

/-- At `β = 1785π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1785`. -/
theorem resNode1785_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1785)
      (fun v ↦ residualKernel.profStage1 v 1785) 1785 resNode1785 = true := by
  decide +kernel

/-- The packed pairings at the node `1786`. -/
def resNode1786 : ℕ := precomputed% 26775 0x5dfe7c1d72a1deef
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1786)
    (fun v ↦ residualKernel.profStage1 v 1786) 1786)

/-- At `β = 1786π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1786`. -/
theorem resNode1786_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1786)
      (fun v ↦ residualKernel.profStage1 v 1786) 1786 resNode1786 = true := by
  decide +kernel

/-- The packed pairings at the node `1787`. -/
def resNode1787 : ℕ := precomputed% 26775 0x827c9ca09a8749c7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1787)
    (fun v ↦ residualKernel.profStage1 v 1787) 1787)

/-- At `β = 1787π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1787`. -/
theorem resNode1787_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1787)
      (fun v ↦ residualKernel.profStage1 v 1787) 1787 resNode1787 = true := by
  decide +kernel

/-- The packed pairings at the node `1788`. -/
def resNode1788 : ℕ := precomputed% 26775 0x894d136b568e8653
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1788)
    (fun v ↦ residualKernel.profStage1 v 1788) 1788)

/-- At `β = 1788π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1788`. -/
theorem resNode1788_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1788)
      (fun v ↦ residualKernel.profStage1 v 1788) 1788 resNode1788 = true := by
  decide +kernel

/-- The packed pairings at the node `1789`. -/
def resNode1789 : ℕ := precomputed% 26775 0xc24f31ce83d3ca87
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1789)
    (fun v ↦ residualKernel.profStage1 v 1789) 1789)

/-- At `β = 1789π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1789`. -/
theorem resNode1789_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1789)
      (fun v ↦ residualKernel.profStage1 v 1789) 1789 resNode1789 = true := by
  decide +kernel

/-- The packed pairings at the node `1790`. -/
def resNode1790 : ℕ := precomputed% 26775 0xa492821bf42a41b2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1790)
    (fun v ↦ residualKernel.profStage1 v 1790) 1790)

/-- At `β = 1790π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1790`. -/
theorem resNode1790_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1790)
      (fun v ↦ residualKernel.profStage1 v 1790) 1790 resNode1790 = true := by
  decide +kernel

/-- The packed pairings at the node `1791`. -/
def resNode1791 : ℕ := precomputed% 26775 0x18b7d633023a511b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1791)
    (fun v ↦ residualKernel.profStage1 v 1791) 1791)

/-- At `β = 1791π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1791`. -/
theorem resNode1791_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1791)
      (fun v ↦ residualKernel.profStage1 v 1791) 1791 resNode1791 = true := by
  decide +kernel

/-- The packed pairings at the node `1792`. -/
def resNode1792 : ℕ := precomputed% 26775 0xb9b6059ab856575b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1792)
    (fun v ↦ residualKernel.profStage1 v 1792) 1792)

/-- At `β = 1792π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1792`. -/
theorem resNode1792_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1792)
      (fun v ↦ residualKernel.profStage1 v 1792) 1792 resNode1792 = true := by
  decide +kernel

/-- The packed pairings at the node `1793`. -/
def resNode1793 : ℕ := precomputed% 26775 0xdcb0badb2d823bb9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1793)
    (fun v ↦ residualKernel.profStage1 v 1793) 1793)

/-- At `β = 1793π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1793`. -/
theorem resNode1793_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1793)
      (fun v ↦ residualKernel.profStage1 v 1793) 1793 resNode1793 = true := by
  decide +kernel

/-- The packed pairings at the node `1794`. -/
def resNode1794 : ℕ := precomputed% 26775 0xc01bd172b7540396
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1794)
    (fun v ↦ residualKernel.profStage1 v 1794) 1794)

/-- At `β = 1794π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1794`. -/
theorem resNode1794_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1794)
      (fun v ↦ residualKernel.profStage1 v 1794) 1794 resNode1794 = true := by
  decide +kernel

/-- The packed pairings at the node `1795`. -/
def resNode1795 : ℕ := precomputed% 26775 0x062a53bcb460574d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1795)
    (fun v ↦ residualKernel.profStage1 v 1795) 1795)

/-- At `β = 1795π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1795`. -/
theorem resNode1795_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1795)
      (fun v ↦ residualKernel.profStage1 v 1795) 1795 resNode1795 = true := by
  decide +kernel

/-- The packed pairings at the node `1796`. -/
def resNode1796 : ℕ := precomputed% 26775 0x34f7d63949a57b84
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1796)
    (fun v ↦ residualKernel.profStage1 v 1796) 1796)

/-- At `β = 1796π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1796`. -/
theorem resNode1796_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1796)
      (fun v ↦ residualKernel.profStage1 v 1796) 1796 resNode1796 = true := by
  decide +kernel

/-- The packed pairings at the node `1797`. -/
def resNode1797 : ℕ := precomputed% 26775 0x94904dcc75df132a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1797)
    (fun v ↦ residualKernel.profStage1 v 1797) 1797)

/-- At `β = 1797π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1797`. -/
theorem resNode1797_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1797)
      (fun v ↦ residualKernel.profStage1 v 1797) 1797 resNode1797 = true := by
  decide +kernel

/-- The packed pairings at the node `1798`. -/
def resNode1798 : ℕ := precomputed% 26775 0xbfd8551a80a6c067
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1798)
    (fun v ↦ residualKernel.profStage1 v 1798) 1798)

/-- At `β = 1798π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1798`. -/
theorem resNode1798_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1798)
      (fun v ↦ residualKernel.profStage1 v 1798) 1798 resNode1798 = true := by
  decide +kernel

/-- The packed pairings at the node `1799`. -/
def resNode1799 : ℕ := precomputed% 26775 0x1f1d55f06ad6a516
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1799)
    (fun v ↦ residualKernel.profStage1 v 1799) 1799)

/-- At `β = 1799π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1799`. -/
theorem resNode1799_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1799)
      (fun v ↦ residualKernel.profStage1 v 1799) 1799 resNode1799 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
