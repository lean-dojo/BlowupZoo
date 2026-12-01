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
# The residual pairings at the nodes 775 to 799

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `775`. -/
def resNode775 : ℕ := precomputed% 26775 0x827115dfab8f5c46
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 775)
    (fun v ↦ residualKernel.profStage1 v 775) 775)

/-- At `β = 775π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode775`. -/
theorem resNode775_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 775)
      (fun v ↦ residualKernel.profStage1 v 775) 775 resNode775 = true := by
  decide +kernel

/-- The packed pairings at the node `776`. -/
def resNode776 : ℕ := precomputed% 26775 0x1810e8f557ed98b6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 776)
    (fun v ↦ residualKernel.profStage1 v 776) 776)

/-- At `β = 776π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode776`. -/
theorem resNode776_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 776)
      (fun v ↦ residualKernel.profStage1 v 776) 776 resNode776 = true := by
  decide +kernel

/-- The packed pairings at the node `777`. -/
def resNode777 : ℕ := precomputed% 26775 0x148ffacdff96b6fa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 777)
    (fun v ↦ residualKernel.profStage1 v 777) 777)

/-- At `β = 777π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode777`. -/
theorem resNode777_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 777)
      (fun v ↦ residualKernel.profStage1 v 777) 777 resNode777 = true := by
  decide +kernel

/-- The packed pairings at the node `778`. -/
def resNode778 : ℕ := precomputed% 26775 0xfab556b5e082d541
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 778)
    (fun v ↦ residualKernel.profStage1 v 778) 778)

/-- At `β = 778π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode778`. -/
theorem resNode778_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 778)
      (fun v ↦ residualKernel.profStage1 v 778) 778 resNode778 = true := by
  decide +kernel

/-- The packed pairings at the node `779`. -/
def resNode779 : ℕ := precomputed% 26775 0xada7fa2420557666
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 779)
    (fun v ↦ residualKernel.profStage1 v 779) 779)

/-- At `β = 779π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode779`. -/
theorem resNode779_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 779)
      (fun v ↦ residualKernel.profStage1 v 779) 779 resNode779 = true := by
  decide +kernel

/-- The packed pairings at the node `780`. -/
def resNode780 : ℕ := precomputed% 26775 0x34a9260521e4556c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 780)
    (fun v ↦ residualKernel.profStage1 v 780) 780)

/-- At `β = 780π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode780`. -/
theorem resNode780_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 780)
      (fun v ↦ residualKernel.profStage1 v 780) 780 resNode780 = true := by
  decide +kernel

/-- The packed pairings at the node `781`. -/
def resNode781 : ℕ := precomputed% 26775 0x97b4a1b63cc01a85
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 781)
    (fun v ↦ residualKernel.profStage1 v 781) 781)

/-- At `β = 781π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode781`. -/
theorem resNode781_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 781)
      (fun v ↦ residualKernel.profStage1 v 781) 781 resNode781 = true := by
  decide +kernel

/-- The packed pairings at the node `782`. -/
def resNode782 : ℕ := precomputed% 26775 0x0fa6ac7ed41622c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 782)
    (fun v ↦ residualKernel.profStage1 v 782) 782)

/-- At `β = 782π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode782`. -/
theorem resNode782_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 782)
      (fun v ↦ residualKernel.profStage1 v 782) 782 resNode782 = true := by
  decide +kernel

/-- The packed pairings at the node `783`. -/
def resNode783 : ℕ := precomputed% 26775 0x43a07eb857785b8b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 783)
    (fun v ↦ residualKernel.profStage1 v 783) 783)

/-- At `β = 783π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode783`. -/
theorem resNode783_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 783)
      (fun v ↦ residualKernel.profStage1 v 783) 783 resNode783 = true := by
  decide +kernel

/-- The packed pairings at the node `784`. -/
def resNode784 : ℕ := precomputed% 26775 0x0a85871431797776
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 784)
    (fun v ↦ residualKernel.profStage1 v 784) 784)

/-- At `β = 784π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode784`. -/
theorem resNode784_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 784)
      (fun v ↦ residualKernel.profStage1 v 784) 784 resNode784 = true := by
  decide +kernel

/-- The packed pairings at the node `785`. -/
def resNode785 : ℕ := precomputed% 26775 0xece1def1d773e012
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 785)
    (fun v ↦ residualKernel.profStage1 v 785) 785)

/-- At `β = 785π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode785`. -/
theorem resNode785_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 785)
      (fun v ↦ residualKernel.profStage1 v 785) 785 resNode785 = true := by
  decide +kernel

/-- The packed pairings at the node `786`. -/
def resNode786 : ℕ := precomputed% 26775 0xcb622813eb681b37
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 786)
    (fun v ↦ residualKernel.profStage1 v 786) 786)

/-- At `β = 786π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode786`. -/
theorem resNode786_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 786)
      (fun v ↦ residualKernel.profStage1 v 786) 786 resNode786 = true := by
  decide +kernel

/-- The packed pairings at the node `787`. -/
def resNode787 : ℕ := precomputed% 26775 0x5f2ee81fbecb34f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 787)
    (fun v ↦ residualKernel.profStage1 v 787) 787)

/-- At `β = 787π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode787`. -/
theorem resNode787_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 787)
      (fun v ↦ residualKernel.profStage1 v 787) 787 resNode787 = true := by
  decide +kernel

/-- The packed pairings at the node `788`. -/
def resNode788 : ℕ := precomputed% 26775 0x12623639a573e4c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 788)
    (fun v ↦ residualKernel.profStage1 v 788) 788)

/-- At `β = 788π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode788`. -/
theorem resNode788_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 788)
      (fun v ↦ residualKernel.profStage1 v 788) 788 resNode788 = true := by
  decide +kernel

/-- The packed pairings at the node `789`. -/
def resNode789 : ℕ := precomputed% 26775 0xd63a509055ea3dc6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 789)
    (fun v ↦ residualKernel.profStage1 v 789) 789)

/-- At `β = 789π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode789`. -/
theorem resNode789_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 789)
      (fun v ↦ residualKernel.profStage1 v 789) 789 resNode789 = true := by
  decide +kernel

/-- The packed pairings at the node `790`. -/
def resNode790 : ℕ := precomputed% 26775 0xec708e35bb1935a9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 790)
    (fun v ↦ residualKernel.profStage1 v 790) 790)

/-- At `β = 790π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode790`. -/
theorem resNode790_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 790)
      (fun v ↦ residualKernel.profStage1 v 790) 790 resNode790 = true := by
  decide +kernel

/-- The packed pairings at the node `791`. -/
def resNode791 : ℕ := precomputed% 26775 0x287c069e5b3c9a11
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 791)
    (fun v ↦ residualKernel.profStage1 v 791) 791)

/-- At `β = 791π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode791`. -/
theorem resNode791_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 791)
      (fun v ↦ residualKernel.profStage1 v 791) 791 resNode791 = true := by
  decide +kernel

/-- The packed pairings at the node `792`. -/
def resNode792 : ℕ := precomputed% 26775 0xf2c5b6b340611937
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 792)
    (fun v ↦ residualKernel.profStage1 v 792) 792)

/-- At `β = 792π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode792`. -/
theorem resNode792_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 792)
      (fun v ↦ residualKernel.profStage1 v 792) 792 resNode792 = true := by
  decide +kernel

/-- The packed pairings at the node `793`. -/
def resNode793 : ℕ := precomputed% 26775 0x75bb9dc6fc8aace6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 793)
    (fun v ↦ residualKernel.profStage1 v 793) 793)

/-- At `β = 793π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode793`. -/
theorem resNode793_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 793)
      (fun v ↦ residualKernel.profStage1 v 793) 793 resNode793 = true := by
  decide +kernel

/-- The packed pairings at the node `794`. -/
def resNode794 : ℕ := precomputed% 26775 0x727215452acea4d4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 794)
    (fun v ↦ residualKernel.profStage1 v 794) 794)

/-- At `β = 794π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode794`. -/
theorem resNode794_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 794)
      (fun v ↦ residualKernel.profStage1 v 794) 794 resNode794 = true := by
  decide +kernel

/-- The packed pairings at the node `795`. -/
def resNode795 : ℕ := precomputed% 26775 0x68a936671323dc0c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 795)
    (fun v ↦ residualKernel.profStage1 v 795) 795)

/-- At `β = 795π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode795`. -/
theorem resNode795_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 795)
      (fun v ↦ residualKernel.profStage1 v 795) 795 resNode795 = true := by
  decide +kernel

/-- The packed pairings at the node `796`. -/
def resNode796 : ℕ := precomputed% 26775 0x471f3d848b4e16b9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 796)
    (fun v ↦ residualKernel.profStage1 v 796) 796)

/-- At `β = 796π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode796`. -/
theorem resNode796_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 796)
      (fun v ↦ residualKernel.profStage1 v 796) 796 resNode796 = true := by
  decide +kernel

/-- The packed pairings at the node `797`. -/
def resNode797 : ℕ := precomputed% 26775 0x85aa2af6e935cf01
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 797)
    (fun v ↦ residualKernel.profStage1 v 797) 797)

/-- At `β = 797π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode797`. -/
theorem resNode797_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 797)
      (fun v ↦ residualKernel.profStage1 v 797) 797 resNode797 = true := by
  decide +kernel

/-- The packed pairings at the node `798`. -/
def resNode798 : ℕ := precomputed% 26775 0xe5f71cea9a261eb7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 798)
    (fun v ↦ residualKernel.profStage1 v 798) 798)

/-- At `β = 798π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode798`. -/
theorem resNode798_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 798)
      (fun v ↦ residualKernel.profStage1 v 798) 798 resNode798 = true := by
  decide +kernel

/-- The packed pairings at the node `799`. -/
def resNode799 : ℕ := precomputed% 26775 0xcee5d8aadb030a79
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 799)
    (fun v ↦ residualKernel.profStage1 v 799) 799)

/-- At `β = 799π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode799`. -/
theorem resNode799_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 799)
      (fun v ↦ residualKernel.profStage1 v 799) 799 resNode799 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
