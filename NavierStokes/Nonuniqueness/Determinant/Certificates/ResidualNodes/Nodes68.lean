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
# The residual pairings at the nodes 1700 to 1724

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1700`. -/
def resNode1700 : ℕ := precomputed% 26775 0x8c0a64151358ddbb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1700)
    (fun v ↦ residualKernel.profStage1 v 1700) 1700)

/-- At `β = 1700π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1700`. -/
theorem resNode1700_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1700)
      (fun v ↦ residualKernel.profStage1 v 1700) 1700 resNode1700 = true := by
  decide +kernel

/-- The packed pairings at the node `1701`. -/
def resNode1701 : ℕ := precomputed% 26775 0x3b2f7634b518ca80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1701)
    (fun v ↦ residualKernel.profStage1 v 1701) 1701)

/-- At `β = 1701π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1701`. -/
theorem resNode1701_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1701)
      (fun v ↦ residualKernel.profStage1 v 1701) 1701 resNode1701 = true := by
  decide +kernel

/-- The packed pairings at the node `1702`. -/
def resNode1702 : ℕ := precomputed% 26775 0x32c3a8cfe6721840
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1702)
    (fun v ↦ residualKernel.profStage1 v 1702) 1702)

/-- At `β = 1702π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1702`. -/
theorem resNode1702_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1702)
      (fun v ↦ residualKernel.profStage1 v 1702) 1702 resNode1702 = true := by
  decide +kernel

/-- The packed pairings at the node `1703`. -/
def resNode1703 : ℕ := precomputed% 26775 0x9de34dac65987d6a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1703)
    (fun v ↦ residualKernel.profStage1 v 1703) 1703)

/-- At `β = 1703π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1703`. -/
theorem resNode1703_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1703)
      (fun v ↦ residualKernel.profStage1 v 1703) 1703 resNode1703 = true := by
  decide +kernel

/-- The packed pairings at the node `1704`. -/
def resNode1704 : ℕ := precomputed% 26775 0xa662a68fd11f7cac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1704)
    (fun v ↦ residualKernel.profStage1 v 1704) 1704)

/-- At `β = 1704π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1704`. -/
theorem resNode1704_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1704)
      (fun v ↦ residualKernel.profStage1 v 1704) 1704 resNode1704 = true := by
  decide +kernel

/-- The packed pairings at the node `1705`. -/
def resNode1705 : ℕ := precomputed% 26775 0xc3aa4c4bfd344e3a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1705)
    (fun v ↦ residualKernel.profStage1 v 1705) 1705)

/-- At `β = 1705π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1705`. -/
theorem resNode1705_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1705)
      (fun v ↦ residualKernel.profStage1 v 1705) 1705 resNode1705 = true := by
  decide +kernel

/-- The packed pairings at the node `1706`. -/
def resNode1706 : ℕ := precomputed% 26775 0xd9873a6a0d70c4b6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1706)
    (fun v ↦ residualKernel.profStage1 v 1706) 1706)

/-- At `β = 1706π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1706`. -/
theorem resNode1706_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1706)
      (fun v ↦ residualKernel.profStage1 v 1706) 1706 resNode1706 = true := by
  decide +kernel

/-- The packed pairings at the node `1707`. -/
def resNode1707 : ℕ := precomputed% 26775 0xb50351fb7dba063a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1707)
    (fun v ↦ residualKernel.profStage1 v 1707) 1707)

/-- At `β = 1707π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1707`. -/
theorem resNode1707_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1707)
      (fun v ↦ residualKernel.profStage1 v 1707) 1707 resNode1707 = true := by
  decide +kernel

/-- The packed pairings at the node `1708`. -/
def resNode1708 : ℕ := precomputed% 26775 0x4f7356a7b4217d7a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1708)
    (fun v ↦ residualKernel.profStage1 v 1708) 1708)

/-- At `β = 1708π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1708`. -/
theorem resNode1708_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1708)
      (fun v ↦ residualKernel.profStage1 v 1708) 1708 resNode1708 = true := by
  decide +kernel

/-- The packed pairings at the node `1709`. -/
def resNode1709 : ℕ := precomputed% 26775 0x0b5cee6cfe684815
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1709)
    (fun v ↦ residualKernel.profStage1 v 1709) 1709)

/-- At `β = 1709π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1709`. -/
theorem resNode1709_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1709)
      (fun v ↦ residualKernel.profStage1 v 1709) 1709 resNode1709 = true := by
  decide +kernel

/-- The packed pairings at the node `1710`. -/
def resNode1710 : ℕ := precomputed% 26775 0x1baafce31c5dccc9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1710)
    (fun v ↦ residualKernel.profStage1 v 1710) 1710)

/-- At `β = 1710π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1710`. -/
theorem resNode1710_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1710)
      (fun v ↦ residualKernel.profStage1 v 1710) 1710 resNode1710 = true := by
  decide +kernel

/-- The packed pairings at the node `1711`. -/
def resNode1711 : ℕ := precomputed% 26775 0xf66093aaab3591e6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1711)
    (fun v ↦ residualKernel.profStage1 v 1711) 1711)

/-- At `β = 1711π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1711`. -/
theorem resNode1711_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1711)
      (fun v ↦ residualKernel.profStage1 v 1711) 1711 resNode1711 = true := by
  decide +kernel

/-- The packed pairings at the node `1712`. -/
def resNode1712 : ℕ := precomputed% 26775 0x03fbefbee8fdeff6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1712)
    (fun v ↦ residualKernel.profStage1 v 1712) 1712)

/-- At `β = 1712π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1712`. -/
theorem resNode1712_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1712)
      (fun v ↦ residualKernel.profStage1 v 1712) 1712 resNode1712 = true := by
  decide +kernel

/-- The packed pairings at the node `1713`. -/
def resNode1713 : ℕ := precomputed% 26775 0xe99289337efd5710
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1713)
    (fun v ↦ residualKernel.profStage1 v 1713) 1713)

/-- At `β = 1713π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1713`. -/
theorem resNode1713_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1713)
      (fun v ↦ residualKernel.profStage1 v 1713) 1713 resNode1713 = true := by
  decide +kernel

/-- The packed pairings at the node `1714`. -/
def resNode1714 : ℕ := precomputed% 26775 0x6295dc1f41fd6e8c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1714)
    (fun v ↦ residualKernel.profStage1 v 1714) 1714)

/-- At `β = 1714π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1714`. -/
theorem resNode1714_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1714)
      (fun v ↦ residualKernel.profStage1 v 1714) 1714 resNode1714 = true := by
  decide +kernel

/-- The packed pairings at the node `1715`. -/
def resNode1715 : ℕ := precomputed% 26775 0xcb865d897c10397c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1715)
    (fun v ↦ residualKernel.profStage1 v 1715) 1715)

/-- At `β = 1715π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1715`. -/
theorem resNode1715_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1715)
      (fun v ↦ residualKernel.profStage1 v 1715) 1715 resNode1715 = true := by
  decide +kernel

/-- The packed pairings at the node `1716`. -/
def resNode1716 : ℕ := precomputed% 26775 0x3bc927f92b192970
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1716)
    (fun v ↦ residualKernel.profStage1 v 1716) 1716)

/-- At `β = 1716π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1716`. -/
theorem resNode1716_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1716)
      (fun v ↦ residualKernel.profStage1 v 1716) 1716 resNode1716 = true := by
  decide +kernel

/-- The packed pairings at the node `1717`. -/
def resNode1717 : ℕ := precomputed% 26775 0x932015c33379d95c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1717)
    (fun v ↦ residualKernel.profStage1 v 1717) 1717)

/-- At `β = 1717π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1717`. -/
theorem resNode1717_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1717)
      (fun v ↦ residualKernel.profStage1 v 1717) 1717 resNode1717 = true := by
  decide +kernel

/-- The packed pairings at the node `1718`. -/
def resNode1718 : ℕ := precomputed% 26775 0x01a897ed0c03446b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1718)
    (fun v ↦ residualKernel.profStage1 v 1718) 1718)

/-- At `β = 1718π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1718`. -/
theorem resNode1718_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1718)
      (fun v ↦ residualKernel.profStage1 v 1718) 1718 resNode1718 = true := by
  decide +kernel

/-- The packed pairings at the node `1719`. -/
def resNode1719 : ℕ := precomputed% 26775 0x29e90724c1014ec3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1719)
    (fun v ↦ residualKernel.profStage1 v 1719) 1719)

/-- At `β = 1719π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1719`. -/
theorem resNode1719_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1719)
      (fun v ↦ residualKernel.profStage1 v 1719) 1719 resNode1719 = true := by
  decide +kernel

/-- The packed pairings at the node `1720`. -/
def resNode1720 : ℕ := precomputed% 26775 0x36be4d7b4e5474f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1720)
    (fun v ↦ residualKernel.profStage1 v 1720) 1720)

/-- At `β = 1720π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1720`. -/
theorem resNode1720_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1720)
      (fun v ↦ residualKernel.profStage1 v 1720) 1720 resNode1720 = true := by
  decide +kernel

/-- The packed pairings at the node `1721`. -/
def resNode1721 : ℕ := precomputed% 26775 0xf5407c633d336f68
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1721)
    (fun v ↦ residualKernel.profStage1 v 1721) 1721)

/-- At `β = 1721π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1721`. -/
theorem resNode1721_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1721)
      (fun v ↦ residualKernel.profStage1 v 1721) 1721 resNode1721 = true := by
  decide +kernel

/-- The packed pairings at the node `1722`. -/
def resNode1722 : ℕ := precomputed% 26775 0x759fe65360124b1e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1722)
    (fun v ↦ residualKernel.profStage1 v 1722) 1722)

/-- At `β = 1722π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1722`. -/
theorem resNode1722_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1722)
      (fun v ↦ residualKernel.profStage1 v 1722) 1722 resNode1722 = true := by
  decide +kernel

/-- The packed pairings at the node `1723`. -/
def resNode1723 : ℕ := precomputed% 26775 0xa16cef41f04e8dc4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1723)
    (fun v ↦ residualKernel.profStage1 v 1723) 1723)

/-- At `β = 1723π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1723`. -/
theorem resNode1723_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1723)
      (fun v ↦ residualKernel.profStage1 v 1723) 1723 resNode1723 = true := by
  decide +kernel

/-- The packed pairings at the node `1724`. -/
def resNode1724 : ℕ := precomputed% 26775 0x66f3e437bf7e44a7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1724)
    (fun v ↦ residualKernel.profStage1 v 1724) 1724)

/-- At `β = 1724π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1724`. -/
theorem resNode1724_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1724)
      (fun v ↦ residualKernel.profStage1 v 1724) 1724 resNode1724 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
