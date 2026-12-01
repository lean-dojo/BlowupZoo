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
# The residual pairings at the nodes 725 to 749

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `725`. -/
def resNode725 : ℕ := precomputed% 26775 0x079444da1db08f76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 725)
    (fun v ↦ residualKernel.profStage1 v 725) 725)

/-- At `β = 725π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode725`. -/
theorem resNode725_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 725)
      (fun v ↦ residualKernel.profStage1 v 725) 725 resNode725 = true := by
  decide +kernel

/-- The packed pairings at the node `726`. -/
def resNode726 : ℕ := precomputed% 26775 0x79b9d18a2f20fc1f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 726)
    (fun v ↦ residualKernel.profStage1 v 726) 726)

/-- At `β = 726π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode726`. -/
theorem resNode726_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 726)
      (fun v ↦ residualKernel.profStage1 v 726) 726 resNode726 = true := by
  decide +kernel

/-- The packed pairings at the node `727`. -/
def resNode727 : ℕ := precomputed% 26775 0x21ba0377f7fc294e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 727)
    (fun v ↦ residualKernel.profStage1 v 727) 727)

/-- At `β = 727π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode727`. -/
theorem resNode727_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 727)
      (fun v ↦ residualKernel.profStage1 v 727) 727 resNode727 = true := by
  decide +kernel

/-- The packed pairings at the node `728`. -/
def resNode728 : ℕ := precomputed% 26775 0x19b6217a2d7630eb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 728)
    (fun v ↦ residualKernel.profStage1 v 728) 728)

/-- At `β = 728π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode728`. -/
theorem resNode728_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 728)
      (fun v ↦ residualKernel.profStage1 v 728) 728 resNode728 = true := by
  decide +kernel

/-- The packed pairings at the node `729`. -/
def resNode729 : ℕ := precomputed% 26775 0xa3e689170bb00671
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 729)
    (fun v ↦ residualKernel.profStage1 v 729) 729)

/-- At `β = 729π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode729`. -/
theorem resNode729_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 729)
      (fun v ↦ residualKernel.profStage1 v 729) 729 resNode729 = true := by
  decide +kernel

/-- The packed pairings at the node `730`. -/
def resNode730 : ℕ := precomputed% 26775 0x02079f5f0013edb3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 730)
    (fun v ↦ residualKernel.profStage1 v 730) 730)

/-- At `β = 730π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode730`. -/
theorem resNode730_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 730)
      (fun v ↦ residualKernel.profStage1 v 730) 730 resNode730 = true := by
  decide +kernel

/-- The packed pairings at the node `731`. -/
def resNode731 : ℕ := precomputed% 26775 0x52ff883c26445319
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 731)
    (fun v ↦ residualKernel.profStage1 v 731) 731)

/-- At `β = 731π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode731`. -/
theorem resNode731_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 731)
      (fun v ↦ residualKernel.profStage1 v 731) 731 resNode731 = true := by
  decide +kernel

/-- The packed pairings at the node `732`. -/
def resNode732 : ℕ := precomputed% 26775 0x57c65d94a8b788dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 732)
    (fun v ↦ residualKernel.profStage1 v 732) 732)

/-- At `β = 732π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode732`. -/
theorem resNode732_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 732)
      (fun v ↦ residualKernel.profStage1 v 732) 732 resNode732 = true := by
  decide +kernel

/-- The packed pairings at the node `733`. -/
def resNode733 : ℕ := precomputed% 26775 0x018d415f3c8c504e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 733)
    (fun v ↦ residualKernel.profStage1 v 733) 733)

/-- At `β = 733π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode733`. -/
theorem resNode733_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 733)
      (fun v ↦ residualKernel.profStage1 v 733) 733 resNode733 = true := by
  decide +kernel

/-- The packed pairings at the node `734`. -/
def resNode734 : ℕ := precomputed% 26775 0xd0de145c930320dd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 734)
    (fun v ↦ residualKernel.profStage1 v 734) 734)

/-- At `β = 734π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode734`. -/
theorem resNode734_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 734)
      (fun v ↦ residualKernel.profStage1 v 734) 734 resNode734 = true := by
  decide +kernel

/-- The packed pairings at the node `735`. -/
def resNode735 : ℕ := precomputed% 26775 0x65349a0621d01d0f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 735)
    (fun v ↦ residualKernel.profStage1 v 735) 735)

/-- At `β = 735π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode735`. -/
theorem resNode735_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 735)
      (fun v ↦ residualKernel.profStage1 v 735) 735 resNode735 = true := by
  decide +kernel

/-- The packed pairings at the node `736`. -/
def resNode736 : ℕ := precomputed% 26775 0xb4d7144b2626dc32
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 736)
    (fun v ↦ residualKernel.profStage1 v 736) 736)

/-- At `β = 736π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode736`. -/
theorem resNode736_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 736)
      (fun v ↦ residualKernel.profStage1 v 736) 736 resNode736 = true := by
  decide +kernel

/-- The packed pairings at the node `737`. -/
def resNode737 : ℕ := precomputed% 26775 0xda117d311aa8552a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 737)
    (fun v ↦ residualKernel.profStage1 v 737) 737)

/-- At `β = 737π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode737`. -/
theorem resNode737_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 737)
      (fun v ↦ residualKernel.profStage1 v 737) 737 resNode737 = true := by
  decide +kernel

/-- The packed pairings at the node `738`. -/
def resNode738 : ℕ := precomputed% 26775 0x0ff1045d7a7a1e1b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 738)
    (fun v ↦ residualKernel.profStage1 v 738) 738)

/-- At `β = 738π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode738`. -/
theorem resNode738_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 738)
      (fun v ↦ residualKernel.profStage1 v 738) 738 resNode738 = true := by
  decide +kernel

/-- The packed pairings at the node `739`. -/
def resNode739 : ℕ := precomputed% 26775 0x92c0f96b15039d5a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 739)
    (fun v ↦ residualKernel.profStage1 v 739) 739)

/-- At `β = 739π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode739`. -/
theorem resNode739_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 739)
      (fun v ↦ residualKernel.profStage1 v 739) 739 resNode739 = true := by
  decide +kernel

/-- The packed pairings at the node `740`. -/
def resNode740 : ℕ := precomputed% 26775 0xcdc855700baa857e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 740)
    (fun v ↦ residualKernel.profStage1 v 740) 740)

/-- At `β = 740π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode740`. -/
theorem resNode740_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 740)
      (fun v ↦ residualKernel.profStage1 v 740) 740 resNode740 = true := by
  decide +kernel

/-- The packed pairings at the node `741`. -/
def resNode741 : ℕ := precomputed% 26775 0x2ef1c88d7fb7c332
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 741)
    (fun v ↦ residualKernel.profStage1 v 741) 741)

/-- At `β = 741π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode741`. -/
theorem resNode741_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 741)
      (fun v ↦ residualKernel.profStage1 v 741) 741 resNode741 = true := by
  decide +kernel

/-- The packed pairings at the node `742`. -/
def resNode742 : ℕ := precomputed% 26775 0xa93540bee3d58386
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 742)
    (fun v ↦ residualKernel.profStage1 v 742) 742)

/-- At `β = 742π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode742`. -/
theorem resNode742_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 742)
      (fun v ↦ residualKernel.profStage1 v 742) 742 resNode742 = true := by
  decide +kernel

/-- The packed pairings at the node `743`. -/
def resNode743 : ℕ := precomputed% 26775 0x89a8a07b61370850
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 743)
    (fun v ↦ residualKernel.profStage1 v 743) 743)

/-- At `β = 743π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode743`. -/
theorem resNode743_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 743)
      (fun v ↦ residualKernel.profStage1 v 743) 743 resNode743 = true := by
  decide +kernel

/-- The packed pairings at the node `744`. -/
def resNode744 : ℕ := precomputed% 26775 0x11456ed04ec76b85
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 744)
    (fun v ↦ residualKernel.profStage1 v 744) 744)

/-- At `β = 744π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode744`. -/
theorem resNode744_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 744)
      (fun v ↦ residualKernel.profStage1 v 744) 744 resNode744 = true := by
  decide +kernel

/-- The packed pairings at the node `745`. -/
def resNode745 : ℕ := precomputed% 26775 0x98eae9238ae2be27
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 745)
    (fun v ↦ residualKernel.profStage1 v 745) 745)

/-- At `β = 745π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode745`. -/
theorem resNode745_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 745)
      (fun v ↦ residualKernel.profStage1 v 745) 745 resNode745 = true := by
  decide +kernel

/-- The packed pairings at the node `746`. -/
def resNode746 : ℕ := precomputed% 26775 0xe550a7e1a7709f01
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 746)
    (fun v ↦ residualKernel.profStage1 v 746) 746)

/-- At `β = 746π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode746`. -/
theorem resNode746_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 746)
      (fun v ↦ residualKernel.profStage1 v 746) 746 resNode746 = true := by
  decide +kernel

/-- The packed pairings at the node `747`. -/
def resNode747 : ℕ := precomputed% 26775 0xee055b56aebfc114
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 747)
    (fun v ↦ residualKernel.profStage1 v 747) 747)

/-- At `β = 747π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode747`. -/
theorem resNode747_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 747)
      (fun v ↦ residualKernel.profStage1 v 747) 747 resNode747 = true := by
  decide +kernel

/-- The packed pairings at the node `748`. -/
def resNode748 : ℕ := precomputed% 26775 0x4957c5245b87fe70
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 748)
    (fun v ↦ residualKernel.profStage1 v 748) 748)

/-- At `β = 748π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode748`. -/
theorem resNode748_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 748)
      (fun v ↦ residualKernel.profStage1 v 748) 748 resNode748 = true := by
  decide +kernel

/-- The packed pairings at the node `749`. -/
def resNode749 : ℕ := precomputed% 26775 0x0add6a777c530140
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 749)
    (fun v ↦ residualKernel.profStage1 v 749) 749)

/-- At `β = 749π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode749`. -/
theorem resNode749_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 749)
      (fun v ↦ residualKernel.profStage1 v 749) 749 resNode749 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
