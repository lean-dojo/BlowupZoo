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
# The residual pairings at the nodes 1725 to 1749

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1725`. -/
def resNode1725 : ℕ := precomputed% 26775 0x74dff305baa68c74
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1725)
    (fun v ↦ residualKernel.profStage1 v 1725) 1725)

/-- At `β = 1725π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1725`. -/
theorem resNode1725_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1725)
      (fun v ↦ residualKernel.profStage1 v 1725) 1725 resNode1725 = true := by
  decide +kernel

/-- The packed pairings at the node `1726`. -/
def resNode1726 : ℕ := precomputed% 26775 0x7ede4319da6396c9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1726)
    (fun v ↦ residualKernel.profStage1 v 1726) 1726)

/-- At `β = 1726π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1726`. -/
theorem resNode1726_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1726)
      (fun v ↦ residualKernel.profStage1 v 1726) 1726 resNode1726 = true := by
  decide +kernel

/-- The packed pairings at the node `1727`. -/
def resNode1727 : ℕ := precomputed% 26775 0xe6af6a31476cf7de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1727)
    (fun v ↦ residualKernel.profStage1 v 1727) 1727)

/-- At `β = 1727π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1727`. -/
theorem resNode1727_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1727)
      (fun v ↦ residualKernel.profStage1 v 1727) 1727 resNode1727 = true := by
  decide +kernel

/-- The packed pairings at the node `1728`. -/
def resNode1728 : ℕ := precomputed% 26775 0x5150a668c8640b2d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1728)
    (fun v ↦ residualKernel.profStage1 v 1728) 1728)

/-- At `β = 1728π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1728`. -/
theorem resNode1728_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1728)
      (fun v ↦ residualKernel.profStage1 v 1728) 1728 resNode1728 = true := by
  decide +kernel

/-- The packed pairings at the node `1729`. -/
def resNode1729 : ℕ := precomputed% 26775 0x5d91ffe3c9ac33d8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1729)
    (fun v ↦ residualKernel.profStage1 v 1729) 1729)

/-- At `β = 1729π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1729`. -/
theorem resNode1729_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1729)
      (fun v ↦ residualKernel.profStage1 v 1729) 1729 resNode1729 = true := by
  decide +kernel

/-- The packed pairings at the node `1730`. -/
def resNode1730 : ℕ := precomputed% 26775 0x1fca61b9886d9a8e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1730)
    (fun v ↦ residualKernel.profStage1 v 1730) 1730)

/-- At `β = 1730π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1730`. -/
theorem resNode1730_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1730)
      (fun v ↦ residualKernel.profStage1 v 1730) 1730 resNode1730 = true := by
  decide +kernel

/-- The packed pairings at the node `1731`. -/
def resNode1731 : ℕ := precomputed% 26775 0xc5306f617bae6919
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1731)
    (fun v ↦ residualKernel.profStage1 v 1731) 1731)

/-- At `β = 1731π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1731`. -/
theorem resNode1731_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1731)
      (fun v ↦ residualKernel.profStage1 v 1731) 1731 resNode1731 = true := by
  decide +kernel

/-- The packed pairings at the node `1732`. -/
def resNode1732 : ℕ := precomputed% 26775 0xa764775270575e76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1732)
    (fun v ↦ residualKernel.profStage1 v 1732) 1732)

/-- At `β = 1732π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1732`. -/
theorem resNode1732_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1732)
      (fun v ↦ residualKernel.profStage1 v 1732) 1732 resNode1732 = true := by
  decide +kernel

/-- The packed pairings at the node `1733`. -/
def resNode1733 : ℕ := precomputed% 26775 0x571cb36cb49674ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1733)
    (fun v ↦ residualKernel.profStage1 v 1733) 1733)

/-- At `β = 1733π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1733`. -/
theorem resNode1733_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1733)
      (fun v ↦ residualKernel.profStage1 v 1733) 1733 resNode1733 = true := by
  decide +kernel

/-- The packed pairings at the node `1734`. -/
def resNode1734 : ℕ := precomputed% 26775 0xeb6624c47d3f9e96
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1734)
    (fun v ↦ residualKernel.profStage1 v 1734) 1734)

/-- At `β = 1734π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1734`. -/
theorem resNode1734_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1734)
      (fun v ↦ residualKernel.profStage1 v 1734) 1734 resNode1734 = true := by
  decide +kernel

/-- The packed pairings at the node `1735`. -/
def resNode1735 : ℕ := precomputed% 26775 0x41c54b07bb3b97f4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1735)
    (fun v ↦ residualKernel.profStage1 v 1735) 1735)

/-- At `β = 1735π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1735`. -/
theorem resNode1735_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1735)
      (fun v ↦ residualKernel.profStage1 v 1735) 1735 resNode1735 = true := by
  decide +kernel

/-- The packed pairings at the node `1736`. -/
def resNode1736 : ℕ := precomputed% 26775 0x4a345994c2920a0a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1736)
    (fun v ↦ residualKernel.profStage1 v 1736) 1736)

/-- At `β = 1736π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1736`. -/
theorem resNode1736_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1736)
      (fun v ↦ residualKernel.profStage1 v 1736) 1736 resNode1736 = true := by
  decide +kernel

/-- The packed pairings at the node `1737`. -/
def resNode1737 : ℕ := precomputed% 26775 0xb47bd77658c5bff3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1737)
    (fun v ↦ residualKernel.profStage1 v 1737) 1737)

/-- At `β = 1737π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1737`. -/
theorem resNode1737_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1737)
      (fun v ↦ residualKernel.profStage1 v 1737) 1737 resNode1737 = true := by
  decide +kernel

/-- The packed pairings at the node `1738`. -/
def resNode1738 : ℕ := precomputed% 26775 0x403a18dc5183e977
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1738)
    (fun v ↦ residualKernel.profStage1 v 1738) 1738)

/-- At `β = 1738π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1738`. -/
theorem resNode1738_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1738)
      (fun v ↦ residualKernel.profStage1 v 1738) 1738 resNode1738 = true := by
  decide +kernel

/-- The packed pairings at the node `1739`. -/
def resNode1739 : ℕ := precomputed% 26775 0x7306413c22929665
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1739)
    (fun v ↦ residualKernel.profStage1 v 1739) 1739)

/-- At `β = 1739π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1739`. -/
theorem resNode1739_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1739)
      (fun v ↦ residualKernel.profStage1 v 1739) 1739 resNode1739 = true := by
  decide +kernel

/-- The packed pairings at the node `1740`. -/
def resNode1740 : ℕ := precomputed% 26775 0xd6e41596baedda1b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1740)
    (fun v ↦ residualKernel.profStage1 v 1740) 1740)

/-- At `β = 1740π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1740`. -/
theorem resNode1740_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1740)
      (fun v ↦ residualKernel.profStage1 v 1740) 1740 resNode1740 = true := by
  decide +kernel

/-- The packed pairings at the node `1741`. -/
def resNode1741 : ℕ := precomputed% 26775 0x9925046a2eb40c7e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1741)
    (fun v ↦ residualKernel.profStage1 v 1741) 1741)

/-- At `β = 1741π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1741`. -/
theorem resNode1741_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1741)
      (fun v ↦ residualKernel.profStage1 v 1741) 1741 resNode1741 = true := by
  decide +kernel

/-- The packed pairings at the node `1742`. -/
def resNode1742 : ℕ := precomputed% 26775 0x56620fd29cc4121e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1742)
    (fun v ↦ residualKernel.profStage1 v 1742) 1742)

/-- At `β = 1742π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1742`. -/
theorem resNode1742_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1742)
      (fun v ↦ residualKernel.profStage1 v 1742) 1742 resNode1742 = true := by
  decide +kernel

/-- The packed pairings at the node `1743`. -/
def resNode1743 : ℕ := precomputed% 26775 0x1c1be60b87e8d53a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1743)
    (fun v ↦ residualKernel.profStage1 v 1743) 1743)

/-- At `β = 1743π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1743`. -/
theorem resNode1743_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1743)
      (fun v ↦ residualKernel.profStage1 v 1743) 1743 resNode1743 = true := by
  decide +kernel

/-- The packed pairings at the node `1744`. -/
def resNode1744 : ℕ := precomputed% 26775 0x661d280a59b7befe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1744)
    (fun v ↦ residualKernel.profStage1 v 1744) 1744)

/-- At `β = 1744π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1744`. -/
theorem resNode1744_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1744)
      (fun v ↦ residualKernel.profStage1 v 1744) 1744 resNode1744 = true := by
  decide +kernel

/-- The packed pairings at the node `1745`. -/
def resNode1745 : ℕ := precomputed% 26775 0x5b3d6c2602a7cf5e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1745)
    (fun v ↦ residualKernel.profStage1 v 1745) 1745)

/-- At `β = 1745π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1745`. -/
theorem resNode1745_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1745)
      (fun v ↦ residualKernel.profStage1 v 1745) 1745 resNode1745 = true := by
  decide +kernel

/-- The packed pairings at the node `1746`. -/
def resNode1746 : ℕ := precomputed% 26775 0x622013141f9da4ca
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1746)
    (fun v ↦ residualKernel.profStage1 v 1746) 1746)

/-- At `β = 1746π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1746`. -/
theorem resNode1746_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1746)
      (fun v ↦ residualKernel.profStage1 v 1746) 1746 resNode1746 = true := by
  decide +kernel

/-- The packed pairings at the node `1747`. -/
def resNode1747 : ℕ := precomputed% 26775 0x34db5ac9d2afeae5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1747)
    (fun v ↦ residualKernel.profStage1 v 1747) 1747)

/-- At `β = 1747π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1747`. -/
theorem resNode1747_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1747)
      (fun v ↦ residualKernel.profStage1 v 1747) 1747 resNode1747 = true := by
  decide +kernel

/-- The packed pairings at the node `1748`. -/
def resNode1748 : ℕ := precomputed% 26775 0x966a13d115b142b8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1748)
    (fun v ↦ residualKernel.profStage1 v 1748) 1748)

/-- At `β = 1748π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1748`. -/
theorem resNode1748_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1748)
      (fun v ↦ residualKernel.profStage1 v 1748) 1748 resNode1748 = true := by
  decide +kernel

/-- The packed pairings at the node `1749`. -/
def resNode1749 : ℕ := precomputed% 26775 0xa2e6c42571ae5c83
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1749)
    (fun v ↦ residualKernel.profStage1 v 1749) 1749)

/-- At `β = 1749π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1749`. -/
theorem resNode1749_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1749)
      (fun v ↦ residualKernel.profStage1 v 1749) 1749 resNode1749 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
