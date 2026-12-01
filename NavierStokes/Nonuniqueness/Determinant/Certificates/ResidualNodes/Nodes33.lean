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
# The residual pairings at the nodes 825 to 849

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `825`. -/
def resNode825 : ℕ := precomputed% 26775 0xc7057ea506cebabe
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 825)
    (fun v ↦ residualKernel.profStage1 v 825) 825)

/-- At `β = 825π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode825`. -/
theorem resNode825_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 825)
      (fun v ↦ residualKernel.profStage1 v 825) 825 resNode825 = true := by
  decide +kernel

/-- The packed pairings at the node `826`. -/
def resNode826 : ℕ := precomputed% 26775 0x42de35cde5a98caa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 826)
    (fun v ↦ residualKernel.profStage1 v 826) 826)

/-- At `β = 826π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode826`. -/
theorem resNode826_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 826)
      (fun v ↦ residualKernel.profStage1 v 826) 826 resNode826 = true := by
  decide +kernel

/-- The packed pairings at the node `827`. -/
def resNode827 : ℕ := precomputed% 26775 0x84832649c0b1084e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 827)
    (fun v ↦ residualKernel.profStage1 v 827) 827)

/-- At `β = 827π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode827`. -/
theorem resNode827_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 827)
      (fun v ↦ residualKernel.profStage1 v 827) 827 resNode827 = true := by
  decide +kernel

/-- The packed pairings at the node `828`. -/
def resNode828 : ℕ := precomputed% 26775 0x7805a079edd6db1f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 828)
    (fun v ↦ residualKernel.profStage1 v 828) 828)

/-- At `β = 828π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode828`. -/
theorem resNode828_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 828)
      (fun v ↦ residualKernel.profStage1 v 828) 828 resNode828 = true := by
  decide +kernel

/-- The packed pairings at the node `829`. -/
def resNode829 : ℕ := precomputed% 26775 0xd87425521fa26c1e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 829)
    (fun v ↦ residualKernel.profStage1 v 829) 829)

/-- At `β = 829π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode829`. -/
theorem resNode829_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 829)
      (fun v ↦ residualKernel.profStage1 v 829) 829 resNode829 = true := by
  decide +kernel

/-- The packed pairings at the node `830`. -/
def resNode830 : ℕ := precomputed% 26775 0xa06d6cec793cd69c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 830)
    (fun v ↦ residualKernel.profStage1 v 830) 830)

/-- At `β = 830π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode830`. -/
theorem resNode830_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 830)
      (fun v ↦ residualKernel.profStage1 v 830) 830 resNode830 = true := by
  decide +kernel

/-- The packed pairings at the node `831`. -/
def resNode831 : ℕ := precomputed% 26775 0xa6d274747e744deb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 831)
    (fun v ↦ residualKernel.profStage1 v 831) 831)

/-- At `β = 831π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode831`. -/
theorem resNode831_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 831)
      (fun v ↦ residualKernel.profStage1 v 831) 831 resNode831 = true := by
  decide +kernel

/-- The packed pairings at the node `832`. -/
def resNode832 : ℕ := precomputed% 26775 0x7cfac49019c0afa0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 832)
    (fun v ↦ residualKernel.profStage1 v 832) 832)

/-- At `β = 832π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode832`. -/
theorem resNode832_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 832)
      (fun v ↦ residualKernel.profStage1 v 832) 832 resNode832 = true := by
  decide +kernel

/-- The packed pairings at the node `833`. -/
def resNode833 : ℕ := precomputed% 26775 0x2c7917c856816150
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 833)
    (fun v ↦ residualKernel.profStage1 v 833) 833)

/-- At `β = 833π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode833`. -/
theorem resNode833_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 833)
      (fun v ↦ residualKernel.profStage1 v 833) 833 resNode833 = true := by
  decide +kernel

/-- The packed pairings at the node `834`. -/
def resNode834 : ℕ := precomputed% 26775 0xbed08dde8a3c9d9d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 834)
    (fun v ↦ residualKernel.profStage1 v 834) 834)

/-- At `β = 834π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode834`. -/
theorem resNode834_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 834)
      (fun v ↦ residualKernel.profStage1 v 834) 834 resNode834 = true := by
  decide +kernel

/-- The packed pairings at the node `835`. -/
def resNode835 : ℕ := precomputed% 26775 0x3fa0b20bc1702ccc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 835)
    (fun v ↦ residualKernel.profStage1 v 835) 835)

/-- At `β = 835π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode835`. -/
theorem resNode835_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 835)
      (fun v ↦ residualKernel.profStage1 v 835) 835 resNode835 = true := by
  decide +kernel

/-- The packed pairings at the node `836`. -/
def resNode836 : ℕ := precomputed% 26775 0x6b607c83fda614c5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 836)
    (fun v ↦ residualKernel.profStage1 v 836) 836)

/-- At `β = 836π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode836`. -/
theorem resNode836_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 836)
      (fun v ↦ residualKernel.profStage1 v 836) 836 resNode836 = true := by
  decide +kernel

/-- The packed pairings at the node `837`. -/
def resNode837 : ℕ := precomputed% 26775 0x9f404fd38c47792e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 837)
    (fun v ↦ residualKernel.profStage1 v 837) 837)

/-- At `β = 837π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode837`. -/
theorem resNode837_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 837)
      (fun v ↦ residualKernel.profStage1 v 837) 837 resNode837 = true := by
  decide +kernel

/-- The packed pairings at the node `838`. -/
def resNode838 : ℕ := precomputed% 26775 0xccb989b2c032bbf7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 838)
    (fun v ↦ residualKernel.profStage1 v 838) 838)

/-- At `β = 838π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode838`. -/
theorem resNode838_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 838)
      (fun v ↦ residualKernel.profStage1 v 838) 838 resNode838 = true := by
  decide +kernel

/-- The packed pairings at the node `839`. -/
def resNode839 : ℕ := precomputed% 26775 0xc302ee135385d335
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 839)
    (fun v ↦ residualKernel.profStage1 v 839) 839)

/-- At `β = 839π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode839`. -/
theorem resNode839_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 839)
      (fun v ↦ residualKernel.profStage1 v 839) 839 resNode839 = true := by
  decide +kernel

/-- The packed pairings at the node `840`. -/
def resNode840 : ℕ := precomputed% 26775 0xaa34c968373d429d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 840)
    (fun v ↦ residualKernel.profStage1 v 840) 840)

/-- At `β = 840π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode840`. -/
theorem resNode840_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 840)
      (fun v ↦ residualKernel.profStage1 v 840) 840 resNode840 = true := by
  decide +kernel

/-- The packed pairings at the node `841`. -/
def resNode841 : ℕ := precomputed% 26775 0x07164f219f03383c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 841)
    (fun v ↦ residualKernel.profStage1 v 841) 841)

/-- At `β = 841π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode841`. -/
theorem resNode841_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 841)
      (fun v ↦ residualKernel.profStage1 v 841) 841 resNode841 = true := by
  decide +kernel

/-- The packed pairings at the node `842`. -/
def resNode842 : ℕ := precomputed% 26775 0x981441a4de41c627
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 842)
    (fun v ↦ residualKernel.profStage1 v 842) 842)

/-- At `β = 842π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode842`. -/
theorem resNode842_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 842)
      (fun v ↦ residualKernel.profStage1 v 842) 842 resNode842 = true := by
  decide +kernel

/-- The packed pairings at the node `843`. -/
def resNode843 : ℕ := precomputed% 26775 0x28fe9babd480e46a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 843)
    (fun v ↦ residualKernel.profStage1 v 843) 843)

/-- At `β = 843π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode843`. -/
theorem resNode843_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 843)
      (fun v ↦ residualKernel.profStage1 v 843) 843 resNode843 = true := by
  decide +kernel

/-- The packed pairings at the node `844`. -/
def resNode844 : ℕ := precomputed% 26775 0xdf7f903363081da9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 844)
    (fun v ↦ residualKernel.profStage1 v 844) 844)

/-- At `β = 844π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode844`. -/
theorem resNode844_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 844)
      (fun v ↦ residualKernel.profStage1 v 844) 844 resNode844 = true := by
  decide +kernel

/-- The packed pairings at the node `845`. -/
def resNode845 : ℕ := precomputed% 26775 0x36f09aa5a560962f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 845)
    (fun v ↦ residualKernel.profStage1 v 845) 845)

/-- At `β = 845π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode845`. -/
theorem resNode845_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 845)
      (fun v ↦ residualKernel.profStage1 v 845) 845 resNode845 = true := by
  decide +kernel

/-- The packed pairings at the node `846`. -/
def resNode846 : ℕ := precomputed% 26775 0x413e1793a527ced2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 846)
    (fun v ↦ residualKernel.profStage1 v 846) 846)

/-- At `β = 846π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode846`. -/
theorem resNode846_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 846)
      (fun v ↦ residualKernel.profStage1 v 846) 846 resNode846 = true := by
  decide +kernel

/-- The packed pairings at the node `847`. -/
def resNode847 : ℕ := precomputed% 26775 0x7797f17e16df8776
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 847)
    (fun v ↦ residualKernel.profStage1 v 847) 847)

/-- At `β = 847π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode847`. -/
theorem resNode847_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 847)
      (fun v ↦ residualKernel.profStage1 v 847) 847 resNode847 = true := by
  decide +kernel

/-- The packed pairings at the node `848`. -/
def resNode848 : ℕ := precomputed% 26775 0xc5e542676532e8e3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 848)
    (fun v ↦ residualKernel.profStage1 v 848) 848)

/-- At `β = 848π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode848`. -/
theorem resNode848_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 848)
      (fun v ↦ residualKernel.profStage1 v 848) 848 resNode848 = true := by
  decide +kernel

/-- The packed pairings at the node `849`. -/
def resNode849 : ℕ := precomputed% 26775 0x4f2f50987030a999
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 849)
    (fun v ↦ residualKernel.profStage1 v 849) 849)

/-- At `β = 849π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode849`. -/
theorem resNode849_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 849)
      (fun v ↦ residualKernel.profStage1 v 849) 849 resNode849 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
