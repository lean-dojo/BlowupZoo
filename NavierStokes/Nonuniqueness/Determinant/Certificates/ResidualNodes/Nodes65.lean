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
# The residual pairings at the nodes 1625 to 1649

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1625`. -/
def resNode1625 : ℕ := precomputed% 26775 0x81463905ee3ab2ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1625)
    (fun v ↦ residualKernel.profStage1 v 1625) 1625)

/-- At `β = 1625π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1625`. -/
theorem resNode1625_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1625)
      (fun v ↦ residualKernel.profStage1 v 1625) 1625 resNode1625 = true := by
  decide +kernel

/-- The packed pairings at the node `1626`. -/
def resNode1626 : ℕ := precomputed% 26775 0xeecec116398d7127
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1626)
    (fun v ↦ residualKernel.profStage1 v 1626) 1626)

/-- At `β = 1626π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1626`. -/
theorem resNode1626_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1626)
      (fun v ↦ residualKernel.profStage1 v 1626) 1626 resNode1626 = true := by
  decide +kernel

/-- The packed pairings at the node `1627`. -/
def resNode1627 : ℕ := precomputed% 26775 0x48c5644e52833eb1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1627)
    (fun v ↦ residualKernel.profStage1 v 1627) 1627)

/-- At `β = 1627π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1627`. -/
theorem resNode1627_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1627)
      (fun v ↦ residualKernel.profStage1 v 1627) 1627 resNode1627 = true := by
  decide +kernel

/-- The packed pairings at the node `1628`. -/
def resNode1628 : ℕ := precomputed% 26775 0x498297f7fa42a91e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1628)
    (fun v ↦ residualKernel.profStage1 v 1628) 1628)

/-- At `β = 1628π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1628`. -/
theorem resNode1628_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1628)
      (fun v ↦ residualKernel.profStage1 v 1628) 1628 resNode1628 = true := by
  decide +kernel

/-- The packed pairings at the node `1629`. -/
def resNode1629 : ℕ := precomputed% 26775 0xf71855654b1d7feb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1629)
    (fun v ↦ residualKernel.profStage1 v 1629) 1629)

/-- At `β = 1629π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1629`. -/
theorem resNode1629_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1629)
      (fun v ↦ residualKernel.profStage1 v 1629) 1629 resNode1629 = true := by
  decide +kernel

/-- The packed pairings at the node `1630`. -/
def resNode1630 : ℕ := precomputed% 26775 0x6f0e63edca14cb77
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1630)
    (fun v ↦ residualKernel.profStage1 v 1630) 1630)

/-- At `β = 1630π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1630`. -/
theorem resNode1630_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1630)
      (fun v ↦ residualKernel.profStage1 v 1630) 1630 resNode1630 = true := by
  decide +kernel

/-- The packed pairings at the node `1631`. -/
def resNode1631 : ℕ := precomputed% 26775 0xf305d748761794ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1631)
    (fun v ↦ residualKernel.profStage1 v 1631) 1631)

/-- At `β = 1631π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1631`. -/
theorem resNode1631_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1631)
      (fun v ↦ residualKernel.profStage1 v 1631) 1631 resNode1631 = true := by
  decide +kernel

/-- The packed pairings at the node `1632`. -/
def resNode1632 : ℕ := precomputed% 26775 0x1995a5a669b2f753
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1632)
    (fun v ↦ residualKernel.profStage1 v 1632) 1632)

/-- At `β = 1632π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1632`. -/
theorem resNode1632_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1632)
      (fun v ↦ residualKernel.profStage1 v 1632) 1632 resNode1632 = true := by
  decide +kernel

/-- The packed pairings at the node `1633`. -/
def resNode1633 : ℕ := precomputed% 26775 0x770b6c40c508108e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1633)
    (fun v ↦ residualKernel.profStage1 v 1633) 1633)

/-- At `β = 1633π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1633`. -/
theorem resNode1633_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1633)
      (fun v ↦ residualKernel.profStage1 v 1633) 1633 resNode1633 = true := by
  decide +kernel

/-- The packed pairings at the node `1634`. -/
def resNode1634 : ℕ := precomputed% 26775 0x59c7f75ea2db3b51
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1634)
    (fun v ↦ residualKernel.profStage1 v 1634) 1634)

/-- At `β = 1634π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1634`. -/
theorem resNode1634_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1634)
      (fun v ↦ residualKernel.profStage1 v 1634) 1634 resNode1634 = true := by
  decide +kernel

/-- The packed pairings at the node `1635`. -/
def resNode1635 : ℕ := precomputed% 26775 0x9e0f209fba096ff7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1635)
    (fun v ↦ residualKernel.profStage1 v 1635) 1635)

/-- At `β = 1635π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1635`. -/
theorem resNode1635_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1635)
      (fun v ↦ residualKernel.profStage1 v 1635) 1635 resNode1635 = true := by
  decide +kernel

/-- The packed pairings at the node `1636`. -/
def resNode1636 : ℕ := precomputed% 26775 0x2f47d2e7c069879b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1636)
    (fun v ↦ residualKernel.profStage1 v 1636) 1636)

/-- At `β = 1636π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1636`. -/
theorem resNode1636_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1636)
      (fun v ↦ residualKernel.profStage1 v 1636) 1636 resNode1636 = true := by
  decide +kernel

/-- The packed pairings at the node `1637`. -/
def resNode1637 : ℕ := precomputed% 26775 0xb78293ac072c31ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1637)
    (fun v ↦ residualKernel.profStage1 v 1637) 1637)

/-- At `β = 1637π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1637`. -/
theorem resNode1637_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1637)
      (fun v ↦ residualKernel.profStage1 v 1637) 1637 resNode1637 = true := by
  decide +kernel

/-- The packed pairings at the node `1638`. -/
def resNode1638 : ℕ := precomputed% 26775 0x468144d2b1a1e3f8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1638)
    (fun v ↦ residualKernel.profStage1 v 1638) 1638)

/-- At `β = 1638π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1638`. -/
theorem resNode1638_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1638)
      (fun v ↦ residualKernel.profStage1 v 1638) 1638 resNode1638 = true := by
  decide +kernel

/-- The packed pairings at the node `1639`. -/
def resNode1639 : ℕ := precomputed% 26775 0x81f37878623d9c75
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1639)
    (fun v ↦ residualKernel.profStage1 v 1639) 1639)

/-- At `β = 1639π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1639`. -/
theorem resNode1639_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1639)
      (fun v ↦ residualKernel.profStage1 v 1639) 1639 resNode1639 = true := by
  decide +kernel

/-- The packed pairings at the node `1640`. -/
def resNode1640 : ℕ := precomputed% 26775 0x445c0ec7937de31d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1640)
    (fun v ↦ residualKernel.profStage1 v 1640) 1640)

/-- At `β = 1640π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1640`. -/
theorem resNode1640_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1640)
      (fun v ↦ residualKernel.profStage1 v 1640) 1640 resNode1640 = true := by
  decide +kernel

/-- The packed pairings at the node `1641`. -/
def resNode1641 : ℕ := precomputed% 26775 0x3f1b38f61c077f44
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1641)
    (fun v ↦ residualKernel.profStage1 v 1641) 1641)

/-- At `β = 1641π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1641`. -/
theorem resNode1641_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1641)
      (fun v ↦ residualKernel.profStage1 v 1641) 1641 resNode1641 = true := by
  decide +kernel

/-- The packed pairings at the node `1642`. -/
def resNode1642 : ℕ := precomputed% 26775 0x8aef55f380dedf89
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1642)
    (fun v ↦ residualKernel.profStage1 v 1642) 1642)

/-- At `β = 1642π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1642`. -/
theorem resNode1642_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1642)
      (fun v ↦ residualKernel.profStage1 v 1642) 1642 resNode1642 = true := by
  decide +kernel

/-- The packed pairings at the node `1643`. -/
def resNode1643 : ℕ := precomputed% 26775 0x7ba68c7e50d181e6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1643)
    (fun v ↦ residualKernel.profStage1 v 1643) 1643)

/-- At `β = 1643π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1643`. -/
theorem resNode1643_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1643)
      (fun v ↦ residualKernel.profStage1 v 1643) 1643 resNode1643 = true := by
  decide +kernel

/-- The packed pairings at the node `1644`. -/
def resNode1644 : ℕ := precomputed% 26775 0xe5f209dd310a894e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1644)
    (fun v ↦ residualKernel.profStage1 v 1644) 1644)

/-- At `β = 1644π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1644`. -/
theorem resNode1644_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1644)
      (fun v ↦ residualKernel.profStage1 v 1644) 1644 resNode1644 = true := by
  decide +kernel

/-- The packed pairings at the node `1645`. -/
def resNode1645 : ℕ := precomputed% 26775 0xad1476f7edd2bf58
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1645)
    (fun v ↦ residualKernel.profStage1 v 1645) 1645)

/-- At `β = 1645π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1645`. -/
theorem resNode1645_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1645)
      (fun v ↦ residualKernel.profStage1 v 1645) 1645 resNode1645 = true := by
  decide +kernel

/-- The packed pairings at the node `1646`. -/
def resNode1646 : ℕ := precomputed% 26775 0xa7f6accfccfffe0b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1646)
    (fun v ↦ residualKernel.profStage1 v 1646) 1646)

/-- At `β = 1646π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1646`. -/
theorem resNode1646_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1646)
      (fun v ↦ residualKernel.profStage1 v 1646) 1646 resNode1646 = true := by
  decide +kernel

/-- The packed pairings at the node `1647`. -/
def resNode1647 : ℕ := precomputed% 26775 0xdfe440bed271c938
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1647)
    (fun v ↦ residualKernel.profStage1 v 1647) 1647)

/-- At `β = 1647π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1647`. -/
theorem resNode1647_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1647)
      (fun v ↦ residualKernel.profStage1 v 1647) 1647 resNode1647 = true := by
  decide +kernel

/-- The packed pairings at the node `1648`. -/
def resNode1648 : ℕ := precomputed% 26775 0x92b368a18215a2f0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1648)
    (fun v ↦ residualKernel.profStage1 v 1648) 1648)

/-- At `β = 1648π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1648`. -/
theorem resNode1648_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1648)
      (fun v ↦ residualKernel.profStage1 v 1648) 1648 resNode1648 = true := by
  decide +kernel

/-- The packed pairings at the node `1649`. -/
def resNode1649 : ℕ := precomputed% 26775 0x31b2f19e8ce4e302
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1649)
    (fun v ↦ residualKernel.profStage1 v 1649) 1649)

/-- At `β = 1649π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1649`. -/
theorem resNode1649_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1649)
      (fun v ↦ residualKernel.profStage1 v 1649) 1649 resNode1649 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
