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
# The residual pairings at the nodes 750 to 774

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `750`. -/
def resNode750 : ℕ := precomputed% 26775 0xd9255f96172cf2da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 750)
    (fun v ↦ residualKernel.profStage1 v 750) 750)

/-- At `β = 750π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode750`. -/
theorem resNode750_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 750)
      (fun v ↦ residualKernel.profStage1 v 750) 750 resNode750 = true := by
  decide +kernel

/-- The packed pairings at the node `751`. -/
def resNode751 : ℕ := precomputed% 26775 0xdfd8c2f19055eac4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 751)
    (fun v ↦ residualKernel.profStage1 v 751) 751)

/-- At `β = 751π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode751`. -/
theorem resNode751_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 751)
      (fun v ↦ residualKernel.profStage1 v 751) 751 resNode751 = true := by
  decide +kernel

/-- The packed pairings at the node `752`. -/
def resNode752 : ℕ := precomputed% 26775 0x7ea178b66ab4ea5d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 752)
    (fun v ↦ residualKernel.profStage1 v 752) 752)

/-- At `β = 752π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode752`. -/
theorem resNode752_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 752)
      (fun v ↦ residualKernel.profStage1 v 752) 752 resNode752 = true := by
  decide +kernel

/-- The packed pairings at the node `753`. -/
def resNode753 : ℕ := precomputed% 26775 0x311217c4002289ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 753)
    (fun v ↦ residualKernel.profStage1 v 753) 753)

/-- At `β = 753π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode753`. -/
theorem resNode753_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 753)
      (fun v ↦ residualKernel.profStage1 v 753) 753 resNode753 = true := by
  decide +kernel

/-- The packed pairings at the node `754`. -/
def resNode754 : ℕ := precomputed% 26775 0xdc83ee4050e2fa4f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 754)
    (fun v ↦ residualKernel.profStage1 v 754) 754)

/-- At `β = 754π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode754`. -/
theorem resNode754_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 754)
      (fun v ↦ residualKernel.profStage1 v 754) 754 resNode754 = true := by
  decide +kernel

/-- The packed pairings at the node `755`. -/
def resNode755 : ℕ := precomputed% 26775 0xd47c8488992b6765
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 755)
    (fun v ↦ residualKernel.profStage1 v 755) 755)

/-- At `β = 755π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode755`. -/
theorem resNode755_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 755)
      (fun v ↦ residualKernel.profStage1 v 755) 755 resNode755 = true := by
  decide +kernel

/-- The packed pairings at the node `756`. -/
def resNode756 : ℕ := precomputed% 26775 0x45d173dc494e5f9a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 756)
    (fun v ↦ residualKernel.profStage1 v 756) 756)

/-- At `β = 756π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode756`. -/
theorem resNode756_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 756)
      (fun v ↦ residualKernel.profStage1 v 756) 756 resNode756 = true := by
  decide +kernel

/-- The packed pairings at the node `757`. -/
def resNode757 : ℕ := precomputed% 26775 0x0548c7922f9a8752
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 757)
    (fun v ↦ residualKernel.profStage1 v 757) 757)

/-- At `β = 757π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode757`. -/
theorem resNode757_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 757)
      (fun v ↦ residualKernel.profStage1 v 757) 757 resNode757 = true := by
  decide +kernel

/-- The packed pairings at the node `758`. -/
def resNode758 : ℕ := precomputed% 26775 0x830905e87faa1174
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 758)
    (fun v ↦ residualKernel.profStage1 v 758) 758)

/-- At `β = 758π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode758`. -/
theorem resNode758_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 758)
      (fun v ↦ residualKernel.profStage1 v 758) 758 resNode758 = true := by
  decide +kernel

/-- The packed pairings at the node `759`. -/
def resNode759 : ℕ := precomputed% 26775 0x27a0656931c0e09d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 759)
    (fun v ↦ residualKernel.profStage1 v 759) 759)

/-- At `β = 759π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode759`. -/
theorem resNode759_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 759)
      (fun v ↦ residualKernel.profStage1 v 759) 759 resNode759 = true := by
  decide +kernel

/-- The packed pairings at the node `760`. -/
def resNode760 : ℕ := precomputed% 26775 0xfa293893305231af
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 760)
    (fun v ↦ residualKernel.profStage1 v 760) 760)

/-- At `β = 760π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode760`. -/
theorem resNode760_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 760)
      (fun v ↦ residualKernel.profStage1 v 760) 760 resNode760 = true := by
  decide +kernel

/-- The packed pairings at the node `761`. -/
def resNode761 : ℕ := precomputed% 26775 0x2559a01c18449131
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 761)
    (fun v ↦ residualKernel.profStage1 v 761) 761)

/-- At `β = 761π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode761`. -/
theorem resNode761_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 761)
      (fun v ↦ residualKernel.profStage1 v 761) 761 resNode761 = true := by
  decide +kernel

/-- The packed pairings at the node `762`. -/
def resNode762 : ℕ := precomputed% 26775 0xe76a738d1c9e8573
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 762)
    (fun v ↦ residualKernel.profStage1 v 762) 762)

/-- At `β = 762π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode762`. -/
theorem resNode762_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 762)
      (fun v ↦ residualKernel.profStage1 v 762) 762 resNode762 = true := by
  decide +kernel

/-- The packed pairings at the node `763`. -/
def resNode763 : ℕ := precomputed% 26775 0x3e426cb7945539bd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 763)
    (fun v ↦ residualKernel.profStage1 v 763) 763)

/-- At `β = 763π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode763`. -/
theorem resNode763_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 763)
      (fun v ↦ residualKernel.profStage1 v 763) 763 resNode763 = true := by
  decide +kernel

/-- The packed pairings at the node `764`. -/
def resNode764 : ℕ := precomputed% 26775 0x5773b2bd30516834
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 764)
    (fun v ↦ residualKernel.profStage1 v 764) 764)

/-- At `β = 764π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode764`. -/
theorem resNode764_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 764)
      (fun v ↦ residualKernel.profStage1 v 764) 764 resNode764 = true := by
  decide +kernel

/-- The packed pairings at the node `765`. -/
def resNode765 : ℕ := precomputed% 26775 0x09579409dd762922
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 765)
    (fun v ↦ residualKernel.profStage1 v 765) 765)

/-- At `β = 765π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode765`. -/
theorem resNode765_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 765)
      (fun v ↦ residualKernel.profStage1 v 765) 765 resNode765 = true := by
  decide +kernel

/-- The packed pairings at the node `766`. -/
def resNode766 : ℕ := precomputed% 26775 0x3336ebee8958f701
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 766)
    (fun v ↦ residualKernel.profStage1 v 766) 766)

/-- At `β = 766π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode766`. -/
theorem resNode766_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 766)
      (fun v ↦ residualKernel.profStage1 v 766) 766 resNode766 = true := by
  decide +kernel

/-- The packed pairings at the node `767`. -/
def resNode767 : ℕ := precomputed% 26775 0xb066cfb883e2f159
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 767)
    (fun v ↦ residualKernel.profStage1 v 767) 767)

/-- At `β = 767π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode767`. -/
theorem resNode767_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 767)
      (fun v ↦ residualKernel.profStage1 v 767) 767 resNode767 = true := by
  decide +kernel

/-- The packed pairings at the node `768`. -/
def resNode768 : ℕ := precomputed% 26775 0x24c19d8036150787
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 768)
    (fun v ↦ residualKernel.profStage1 v 768) 768)

/-- At `β = 768π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode768`. -/
theorem resNode768_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 768)
      (fun v ↦ residualKernel.profStage1 v 768) 768 resNode768 = true := by
  decide +kernel

/-- The packed pairings at the node `769`. -/
def resNode769 : ℕ := precomputed% 26775 0x5ffc30065346aa51
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 769)
    (fun v ↦ residualKernel.profStage1 v 769) 769)

/-- At `β = 769π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode769`. -/
theorem resNode769_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 769)
      (fun v ↦ residualKernel.profStage1 v 769) 769 resNode769 = true := by
  decide +kernel

/-- The packed pairings at the node `770`. -/
def resNode770 : ℕ := precomputed% 26775 0x053821f85205effc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 770)
    (fun v ↦ residualKernel.profStage1 v 770) 770)

/-- At `β = 770π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode770`. -/
theorem resNode770_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 770)
      (fun v ↦ residualKernel.profStage1 v 770) 770 resNode770 = true := by
  decide +kernel

/-- The packed pairings at the node `771`. -/
def resNode771 : ℕ := precomputed% 26775 0xa54197773908cafc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 771)
    (fun v ↦ residualKernel.profStage1 v 771) 771)

/-- At `β = 771π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode771`. -/
theorem resNode771_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 771)
      (fun v ↦ residualKernel.profStage1 v 771) 771 resNode771 = true := by
  decide +kernel

/-- The packed pairings at the node `772`. -/
def resNode772 : ℕ := precomputed% 26775 0xaeb95dc62667bc26
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 772)
    (fun v ↦ residualKernel.profStage1 v 772) 772)

/-- At `β = 772π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode772`. -/
theorem resNode772_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 772)
      (fun v ↦ residualKernel.profStage1 v 772) 772 resNode772 = true := by
  decide +kernel

/-- The packed pairings at the node `773`. -/
def resNode773 : ℕ := precomputed% 26775 0xe664288512b18c73
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 773)
    (fun v ↦ residualKernel.profStage1 v 773) 773)

/-- At `β = 773π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode773`. -/
theorem resNode773_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 773)
      (fun v ↦ residualKernel.profStage1 v 773) 773 resNode773 = true := by
  decide +kernel

/-- The packed pairings at the node `774`. -/
def resNode774 : ℕ := precomputed% 26775 0x35349df0ac1098e4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 774)
    (fun v ↦ residualKernel.profStage1 v 774) 774)

/-- At `β = 774π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode774`. -/
theorem resNode774_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 774)
      (fun v ↦ residualKernel.profStage1 v 774) 774 resNode774 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
