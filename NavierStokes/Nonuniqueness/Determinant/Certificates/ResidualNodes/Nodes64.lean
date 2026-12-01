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
# The residual pairings at the nodes 1600 to 1624

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1600`. -/
def resNode1600 : ℕ := precomputed% 26775 0x4771f9deb3092551
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1600)
    (fun v ↦ residualKernel.profStage1 v 1600) 1600)

/-- At `β = 1600π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1600`. -/
theorem resNode1600_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1600)
      (fun v ↦ residualKernel.profStage1 v 1600) 1600 resNode1600 = true := by
  decide +kernel

/-- The packed pairings at the node `1601`. -/
def resNode1601 : ℕ := precomputed% 26775 0x3bad22c478ae2f34
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1601)
    (fun v ↦ residualKernel.profStage1 v 1601) 1601)

/-- At `β = 1601π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1601`. -/
theorem resNode1601_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1601)
      (fun v ↦ residualKernel.profStage1 v 1601) 1601 resNode1601 = true := by
  decide +kernel

/-- The packed pairings at the node `1602`. -/
def resNode1602 : ℕ := precomputed% 26775 0xf34da341af8980fb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1602)
    (fun v ↦ residualKernel.profStage1 v 1602) 1602)

/-- At `β = 1602π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1602`. -/
theorem resNode1602_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1602)
      (fun v ↦ residualKernel.profStage1 v 1602) 1602 resNode1602 = true := by
  decide +kernel

/-- The packed pairings at the node `1603`. -/
def resNode1603 : ℕ := precomputed% 26775 0x1a21a5e8eef5dcc2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1603)
    (fun v ↦ residualKernel.profStage1 v 1603) 1603)

/-- At `β = 1603π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1603`. -/
theorem resNode1603_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1603)
      (fun v ↦ residualKernel.profStage1 v 1603) 1603 resNode1603 = true := by
  decide +kernel

/-- The packed pairings at the node `1604`. -/
def resNode1604 : ℕ := precomputed% 26775 0x8ceef5d769a1ecd1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1604)
    (fun v ↦ residualKernel.profStage1 v 1604) 1604)

/-- At `β = 1604π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1604`. -/
theorem resNode1604_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1604)
      (fun v ↦ residualKernel.profStage1 v 1604) 1604 resNode1604 = true := by
  decide +kernel

/-- The packed pairings at the node `1605`. -/
def resNode1605 : ℕ := precomputed% 26775 0xb192804269523b65
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1605)
    (fun v ↦ residualKernel.profStage1 v 1605) 1605)

/-- At `β = 1605π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1605`. -/
theorem resNode1605_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1605)
      (fun v ↦ residualKernel.profStage1 v 1605) 1605 resNode1605 = true := by
  decide +kernel

/-- The packed pairings at the node `1606`. -/
def resNode1606 : ℕ := precomputed% 26775 0x42d94e9378d10948
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1606)
    (fun v ↦ residualKernel.profStage1 v 1606) 1606)

/-- At `β = 1606π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1606`. -/
theorem resNode1606_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1606)
      (fun v ↦ residualKernel.profStage1 v 1606) 1606 resNode1606 = true := by
  decide +kernel

/-- The packed pairings at the node `1607`. -/
def resNode1607 : ℕ := precomputed% 26775 0x738757d9d0e31e8b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1607)
    (fun v ↦ residualKernel.profStage1 v 1607) 1607)

/-- At `β = 1607π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1607`. -/
theorem resNode1607_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1607)
      (fun v ↦ residualKernel.profStage1 v 1607) 1607 resNode1607 = true := by
  decide +kernel

/-- The packed pairings at the node `1608`. -/
def resNode1608 : ℕ := precomputed% 26775 0x27490729b00469e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1608)
    (fun v ↦ residualKernel.profStage1 v 1608) 1608)

/-- At `β = 1608π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1608`. -/
theorem resNode1608_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1608)
      (fun v ↦ residualKernel.profStage1 v 1608) 1608 resNode1608 = true := by
  decide +kernel

/-- The packed pairings at the node `1609`. -/
def resNode1609 : ℕ := precomputed% 26775 0x53e3ea5ed595f766
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1609)
    (fun v ↦ residualKernel.profStage1 v 1609) 1609)

/-- At `β = 1609π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1609`. -/
theorem resNode1609_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1609)
      (fun v ↦ residualKernel.profStage1 v 1609) 1609 resNode1609 = true := by
  decide +kernel

/-- The packed pairings at the node `1610`. -/
def resNode1610 : ℕ := precomputed% 26775 0x5c5c98cc9022cd95
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1610)
    (fun v ↦ residualKernel.profStage1 v 1610) 1610)

/-- At `β = 1610π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1610`. -/
theorem resNode1610_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1610)
      (fun v ↦ residualKernel.profStage1 v 1610) 1610 resNode1610 = true := by
  decide +kernel

/-- The packed pairings at the node `1611`. -/
def resNode1611 : ℕ := precomputed% 26775 0xf94785b9bedee9f3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1611)
    (fun v ↦ residualKernel.profStage1 v 1611) 1611)

/-- At `β = 1611π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1611`. -/
theorem resNode1611_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1611)
      (fun v ↦ residualKernel.profStage1 v 1611) 1611 resNode1611 = true := by
  decide +kernel

/-- The packed pairings at the node `1612`. -/
def resNode1612 : ℕ := precomputed% 26775 0x204926a1d84abd57
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1612)
    (fun v ↦ residualKernel.profStage1 v 1612) 1612)

/-- At `β = 1612π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1612`. -/
theorem resNode1612_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1612)
      (fun v ↦ residualKernel.profStage1 v 1612) 1612 resNode1612 = true := by
  decide +kernel

/-- The packed pairings at the node `1613`. -/
def resNode1613 : ℕ := precomputed% 26775 0xce4365b22ae7ff3a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1613)
    (fun v ↦ residualKernel.profStage1 v 1613) 1613)

/-- At `β = 1613π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1613`. -/
theorem resNode1613_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1613)
      (fun v ↦ residualKernel.profStage1 v 1613) 1613 resNode1613 = true := by
  decide +kernel

/-- The packed pairings at the node `1614`. -/
def resNode1614 : ℕ := precomputed% 26775 0xd5b66201ecdc1f10
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1614)
    (fun v ↦ residualKernel.profStage1 v 1614) 1614)

/-- At `β = 1614π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1614`. -/
theorem resNode1614_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1614)
      (fun v ↦ residualKernel.profStage1 v 1614) 1614 resNode1614 = true := by
  decide +kernel

/-- The packed pairings at the node `1615`. -/
def resNode1615 : ℕ := precomputed% 26775 0x08a77a4af6ea635d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1615)
    (fun v ↦ residualKernel.profStage1 v 1615) 1615)

/-- At `β = 1615π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1615`. -/
theorem resNode1615_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1615)
      (fun v ↦ residualKernel.profStage1 v 1615) 1615 resNode1615 = true := by
  decide +kernel

/-- The packed pairings at the node `1616`. -/
def resNode1616 : ℕ := precomputed% 26775 0x658f1ff726dd4bb8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1616)
    (fun v ↦ residualKernel.profStage1 v 1616) 1616)

/-- At `β = 1616π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1616`. -/
theorem resNode1616_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1616)
      (fun v ↦ residualKernel.profStage1 v 1616) 1616 resNode1616 = true := by
  decide +kernel

/-- The packed pairings at the node `1617`. -/
def resNode1617 : ℕ := precomputed% 26775 0xe23358bba9d20fe2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1617)
    (fun v ↦ residualKernel.profStage1 v 1617) 1617)

/-- At `β = 1617π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1617`. -/
theorem resNode1617_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1617)
      (fun v ↦ residualKernel.profStage1 v 1617) 1617 resNode1617 = true := by
  decide +kernel

/-- The packed pairings at the node `1618`. -/
def resNode1618 : ℕ := precomputed% 26775 0x2c3f91785f07846b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1618)
    (fun v ↦ residualKernel.profStage1 v 1618) 1618)

/-- At `β = 1618π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1618`. -/
theorem resNode1618_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1618)
      (fun v ↦ residualKernel.profStage1 v 1618) 1618 resNode1618 = true := by
  decide +kernel

/-- The packed pairings at the node `1619`. -/
def resNode1619 : ℕ := precomputed% 26775 0x980dbf63f4d43d73
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1619)
    (fun v ↦ residualKernel.profStage1 v 1619) 1619)

/-- At `β = 1619π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1619`. -/
theorem resNode1619_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1619)
      (fun v ↦ residualKernel.profStage1 v 1619) 1619 resNode1619 = true := by
  decide +kernel

/-- The packed pairings at the node `1620`. -/
def resNode1620 : ℕ := precomputed% 26775 0xfb61e23a11d897e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1620)
    (fun v ↦ residualKernel.profStage1 v 1620) 1620)

/-- At `β = 1620π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1620`. -/
theorem resNode1620_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1620)
      (fun v ↦ residualKernel.profStage1 v 1620) 1620 resNode1620 = true := by
  decide +kernel

/-- The packed pairings at the node `1621`. -/
def resNode1621 : ℕ := precomputed% 26775 0x12c1f098a66f0768
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1621)
    (fun v ↦ residualKernel.profStage1 v 1621) 1621)

/-- At `β = 1621π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1621`. -/
theorem resNode1621_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1621)
      (fun v ↦ residualKernel.profStage1 v 1621) 1621 resNode1621 = true := by
  decide +kernel

/-- The packed pairings at the node `1622`. -/
def resNode1622 : ℕ := precomputed% 26775 0x5ed40269e8c33553
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1622)
    (fun v ↦ residualKernel.profStage1 v 1622) 1622)

/-- At `β = 1622π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1622`. -/
theorem resNode1622_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1622)
      (fun v ↦ residualKernel.profStage1 v 1622) 1622 resNode1622 = true := by
  decide +kernel

/-- The packed pairings at the node `1623`. -/
def resNode1623 : ℕ := precomputed% 26775 0x2fd57c06e8db8079
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1623)
    (fun v ↦ residualKernel.profStage1 v 1623) 1623)

/-- At `β = 1623π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1623`. -/
theorem resNode1623_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1623)
      (fun v ↦ residualKernel.profStage1 v 1623) 1623 resNode1623 = true := by
  decide +kernel

/-- The packed pairings at the node `1624`. -/
def resNode1624 : ℕ := precomputed% 26775 0x2afb8f5f2e0406cb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1624)
    (fun v ↦ residualKernel.profStage1 v 1624) 1624)

/-- At `β = 1624π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1624`. -/
theorem resNode1624_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1624)
      (fun v ↦ residualKernel.profStage1 v 1624) 1624 resNode1624 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
