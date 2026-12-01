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
# The residual pairings at the nodes 1675 to 1699

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1675`. -/
def resNode1675 : ℕ := precomputed% 26775 0x8ccb7352b7e54c4e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1675)
    (fun v ↦ residualKernel.profStage1 v 1675) 1675)

/-- At `β = 1675π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1675`. -/
theorem resNode1675_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1675)
      (fun v ↦ residualKernel.profStage1 v 1675) 1675 resNode1675 = true := by
  decide +kernel

/-- The packed pairings at the node `1676`. -/
def resNode1676 : ℕ := precomputed% 26775 0xc001f3b44a0c3843
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1676)
    (fun v ↦ residualKernel.profStage1 v 1676) 1676)

/-- At `β = 1676π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1676`. -/
theorem resNode1676_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1676)
      (fun v ↦ residualKernel.profStage1 v 1676) 1676 resNode1676 = true := by
  decide +kernel

/-- The packed pairings at the node `1677`. -/
def resNode1677 : ℕ := precomputed% 26775 0x7601838c44347c57
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1677)
    (fun v ↦ residualKernel.profStage1 v 1677) 1677)

/-- At `β = 1677π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1677`. -/
theorem resNode1677_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1677)
      (fun v ↦ residualKernel.profStage1 v 1677) 1677 resNode1677 = true := by
  decide +kernel

/-- The packed pairings at the node `1678`. -/
def resNode1678 : ℕ := precomputed% 26775 0xbc88447085637aab
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1678)
    (fun v ↦ residualKernel.profStage1 v 1678) 1678)

/-- At `β = 1678π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1678`. -/
theorem resNode1678_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1678)
      (fun v ↦ residualKernel.profStage1 v 1678) 1678 resNode1678 = true := by
  decide +kernel

/-- The packed pairings at the node `1679`. -/
def resNode1679 : ℕ := precomputed% 26775 0x01d6053b3e05cccd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1679)
    (fun v ↦ residualKernel.profStage1 v 1679) 1679)

/-- At `β = 1679π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1679`. -/
theorem resNode1679_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1679)
      (fun v ↦ residualKernel.profStage1 v 1679) 1679 resNode1679 = true := by
  decide +kernel

/-- The packed pairings at the node `1680`. -/
def resNode1680 : ℕ := precomputed% 26775 0xccf43a2f1097800c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1680)
    (fun v ↦ residualKernel.profStage1 v 1680) 1680)

/-- At `β = 1680π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1680`. -/
theorem resNode1680_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1680)
      (fun v ↦ residualKernel.profStage1 v 1680) 1680 resNode1680 = true := by
  decide +kernel

/-- The packed pairings at the node `1681`. -/
def resNode1681 : ℕ := precomputed% 26775 0xda1b38bd4b2b4002
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1681)
    (fun v ↦ residualKernel.profStage1 v 1681) 1681)

/-- At `β = 1681π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1681`. -/
theorem resNode1681_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1681)
      (fun v ↦ residualKernel.profStage1 v 1681) 1681 resNode1681 = true := by
  decide +kernel

/-- The packed pairings at the node `1682`. -/
def resNode1682 : ℕ := precomputed% 26775 0xbf713653635b8874
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1682)
    (fun v ↦ residualKernel.profStage1 v 1682) 1682)

/-- At `β = 1682π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1682`. -/
theorem resNode1682_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1682)
      (fun v ↦ residualKernel.profStage1 v 1682) 1682 resNode1682 = true := by
  decide +kernel

/-- The packed pairings at the node `1683`. -/
def resNode1683 : ℕ := precomputed% 26775 0xdd172cd0bd02949a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1683)
    (fun v ↦ residualKernel.profStage1 v 1683) 1683)

/-- At `β = 1683π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1683`. -/
theorem resNode1683_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1683)
      (fun v ↦ residualKernel.profStage1 v 1683) 1683 resNode1683 = true := by
  decide +kernel

/-- The packed pairings at the node `1684`. -/
def resNode1684 : ℕ := precomputed% 26775 0x240c0e051cd3c843
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1684)
    (fun v ↦ residualKernel.profStage1 v 1684) 1684)

/-- At `β = 1684π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1684`. -/
theorem resNode1684_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1684)
      (fun v ↦ residualKernel.profStage1 v 1684) 1684 resNode1684 = true := by
  decide +kernel

/-- The packed pairings at the node `1685`. -/
def resNode1685 : ℕ := precomputed% 26775 0xe5623a3572ec71be
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1685)
    (fun v ↦ residualKernel.profStage1 v 1685) 1685)

/-- At `β = 1685π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1685`. -/
theorem resNode1685_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1685)
      (fun v ↦ residualKernel.profStage1 v 1685) 1685 resNode1685 = true := by
  decide +kernel

/-- The packed pairings at the node `1686`. -/
def resNode1686 : ℕ := precomputed% 26775 0xa044721a8a269098
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1686)
    (fun v ↦ residualKernel.profStage1 v 1686) 1686)

/-- At `β = 1686π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1686`. -/
theorem resNode1686_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1686)
      (fun v ↦ residualKernel.profStage1 v 1686) 1686 resNode1686 = true := by
  decide +kernel

/-- The packed pairings at the node `1687`. -/
def resNode1687 : ℕ := precomputed% 26775 0x8a624ed381e2918e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1687)
    (fun v ↦ residualKernel.profStage1 v 1687) 1687)

/-- At `β = 1687π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1687`. -/
theorem resNode1687_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1687)
      (fun v ↦ residualKernel.profStage1 v 1687) 1687 resNode1687 = true := by
  decide +kernel

/-- The packed pairings at the node `1688`. -/
def resNode1688 : ℕ := precomputed% 26775 0x5dc841d77de0b2fe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1688)
    (fun v ↦ residualKernel.profStage1 v 1688) 1688)

/-- At `β = 1688π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1688`. -/
theorem resNode1688_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1688)
      (fun v ↦ residualKernel.profStage1 v 1688) 1688 resNode1688 = true := by
  decide +kernel

/-- The packed pairings at the node `1689`. -/
def resNode1689 : ℕ := precomputed% 26775 0x1cf4f0d0cf785892
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1689)
    (fun v ↦ residualKernel.profStage1 v 1689) 1689)

/-- At `β = 1689π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1689`. -/
theorem resNode1689_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1689)
      (fun v ↦ residualKernel.profStage1 v 1689) 1689 resNode1689 = true := by
  decide +kernel

/-- The packed pairings at the node `1690`. -/
def resNode1690 : ℕ := precomputed% 26775 0xf7c7e431aa3f7be4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1690)
    (fun v ↦ residualKernel.profStage1 v 1690) 1690)

/-- At `β = 1690π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1690`. -/
theorem resNode1690_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1690)
      (fun v ↦ residualKernel.profStage1 v 1690) 1690 resNode1690 = true := by
  decide +kernel

/-- The packed pairings at the node `1691`. -/
def resNode1691 : ℕ := precomputed% 26775 0x96f3659d33f10149
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1691)
    (fun v ↦ residualKernel.profStage1 v 1691) 1691)

/-- At `β = 1691π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1691`. -/
theorem resNode1691_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1691)
      (fun v ↦ residualKernel.profStage1 v 1691) 1691 resNode1691 = true := by
  decide +kernel

/-- The packed pairings at the node `1692`. -/
def resNode1692 : ℕ := precomputed% 26775 0x34a1225bd184138e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1692)
    (fun v ↦ residualKernel.profStage1 v 1692) 1692)

/-- At `β = 1692π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1692`. -/
theorem resNode1692_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1692)
      (fun v ↦ residualKernel.profStage1 v 1692) 1692 resNode1692 = true := by
  decide +kernel

/-- The packed pairings at the node `1693`. -/
def resNode1693 : ℕ := precomputed% 26775 0xaa40cc2d9b33d3e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1693)
    (fun v ↦ residualKernel.profStage1 v 1693) 1693)

/-- At `β = 1693π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1693`. -/
theorem resNode1693_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1693)
      (fun v ↦ residualKernel.profStage1 v 1693) 1693 resNode1693 = true := by
  decide +kernel

/-- The packed pairings at the node `1694`. -/
def resNode1694 : ℕ := precomputed% 26775 0xe71c33f001759bfe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1694)
    (fun v ↦ residualKernel.profStage1 v 1694) 1694)

/-- At `β = 1694π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1694`. -/
theorem resNode1694_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1694)
      (fun v ↦ residualKernel.profStage1 v 1694) 1694 resNode1694 = true := by
  decide +kernel

/-- The packed pairings at the node `1695`. -/
def resNode1695 : ℕ := precomputed% 26775 0xfacecf1310c9d91e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1695)
    (fun v ↦ residualKernel.profStage1 v 1695) 1695)

/-- At `β = 1695π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1695`. -/
theorem resNode1695_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1695)
      (fun v ↦ residualKernel.profStage1 v 1695) 1695 resNode1695 = true := by
  decide +kernel

/-- The packed pairings at the node `1696`. -/
def resNode1696 : ℕ := precomputed% 26775 0xd7d40e214398a806
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1696)
    (fun v ↦ residualKernel.profStage1 v 1696) 1696)

/-- At `β = 1696π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1696`. -/
theorem resNode1696_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1696)
      (fun v ↦ residualKernel.profStage1 v 1696) 1696 resNode1696 = true := by
  decide +kernel

/-- The packed pairings at the node `1697`. -/
def resNode1697 : ℕ := precomputed% 26775 0xec4a4856936a6c2e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1697)
    (fun v ↦ residualKernel.profStage1 v 1697) 1697)

/-- At `β = 1697π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1697`. -/
theorem resNode1697_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1697)
      (fun v ↦ residualKernel.profStage1 v 1697) 1697 resNode1697 = true := by
  decide +kernel

/-- The packed pairings at the node `1698`. -/
def resNode1698 : ℕ := precomputed% 26775 0x1680b633f0c3ef3f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1698)
    (fun v ↦ residualKernel.profStage1 v 1698) 1698)

/-- At `β = 1698π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1698`. -/
theorem resNode1698_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1698)
      (fun v ↦ residualKernel.profStage1 v 1698) 1698 resNode1698 = true := by
  decide +kernel

/-- The packed pairings at the node `1699`. -/
def resNode1699 : ℕ := precomputed% 26775 0xf2d30fb278604275
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1699)
    (fun v ↦ residualKernel.profStage1 v 1699) 1699)

/-- At `β = 1699π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1699`. -/
theorem resNode1699_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1699)
      (fun v ↦ residualKernel.profStage1 v 1699) 1699 resNode1699 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
