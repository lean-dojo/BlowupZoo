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
# The residual pairings at the nodes 800 to 824

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `800`. -/
def resNode800 : ℕ := precomputed% 26775 0x1071f6f3e59b3105
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 800)
    (fun v ↦ residualKernel.profStage1 v 800) 800)

/-- At `β = 800π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode800`. -/
theorem resNode800_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 800)
      (fun v ↦ residualKernel.profStage1 v 800) 800 resNode800 = true := by
  decide +kernel

/-- The packed pairings at the node `801`. -/
def resNode801 : ℕ := precomputed% 26775 0xf287fd5b48183b99
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 801)
    (fun v ↦ residualKernel.profStage1 v 801) 801)

/-- At `β = 801π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode801`. -/
theorem resNode801_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 801)
      (fun v ↦ residualKernel.profStage1 v 801) 801 resNode801 = true := by
  decide +kernel

/-- The packed pairings at the node `802`. -/
def resNode802 : ℕ := precomputed% 26775 0x6f2beba95e2c0aad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 802)
    (fun v ↦ residualKernel.profStage1 v 802) 802)

/-- At `β = 802π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode802`. -/
theorem resNode802_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 802)
      (fun v ↦ residualKernel.profStage1 v 802) 802 resNode802 = true := by
  decide +kernel

/-- The packed pairings at the node `803`. -/
def resNode803 : ℕ := precomputed% 26775 0x315556822f230742
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 803)
    (fun v ↦ residualKernel.profStage1 v 803) 803)

/-- At `β = 803π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode803`. -/
theorem resNode803_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 803)
      (fun v ↦ residualKernel.profStage1 v 803) 803 resNode803 = true := by
  decide +kernel

/-- The packed pairings at the node `804`. -/
def resNode804 : ℕ := precomputed% 26775 0x5356489f29b0d77b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 804)
    (fun v ↦ residualKernel.profStage1 v 804) 804)

/-- At `β = 804π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode804`. -/
theorem resNode804_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 804)
      (fun v ↦ residualKernel.profStage1 v 804) 804 resNode804 = true := by
  decide +kernel

/-- The packed pairings at the node `805`. -/
def resNode805 : ℕ := precomputed% 26775 0x929c71ee91790548
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 805)
    (fun v ↦ residualKernel.profStage1 v 805) 805)

/-- At `β = 805π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode805`. -/
theorem resNode805_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 805)
      (fun v ↦ residualKernel.profStage1 v 805) 805 resNode805 = true := by
  decide +kernel

/-- The packed pairings at the node `806`. -/
def resNode806 : ℕ := precomputed% 26775 0x660550738d643d49
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 806)
    (fun v ↦ residualKernel.profStage1 v 806) 806)

/-- At `β = 806π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode806`. -/
theorem resNode806_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 806)
      (fun v ↦ residualKernel.profStage1 v 806) 806 resNode806 = true := by
  decide +kernel

/-- The packed pairings at the node `807`. -/
def resNode807 : ℕ := precomputed% 26775 0x2bceff5979a64279
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 807)
    (fun v ↦ residualKernel.profStage1 v 807) 807)

/-- At `β = 807π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode807`. -/
theorem resNode807_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 807)
      (fun v ↦ residualKernel.profStage1 v 807) 807 resNode807 = true := by
  decide +kernel

/-- The packed pairings at the node `808`. -/
def resNode808 : ℕ := precomputed% 26775 0xbd521ecb2329bbfc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 808)
    (fun v ↦ residualKernel.profStage1 v 808) 808)

/-- At `β = 808π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode808`. -/
theorem resNode808_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 808)
      (fun v ↦ residualKernel.profStage1 v 808) 808 resNode808 = true := by
  decide +kernel

/-- The packed pairings at the node `809`. -/
def resNode809 : ℕ := precomputed% 26775 0x8584cf014c60a40c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 809)
    (fun v ↦ residualKernel.profStage1 v 809) 809)

/-- At `β = 809π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode809`. -/
theorem resNode809_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 809)
      (fun v ↦ residualKernel.profStage1 v 809) 809 resNode809 = true := by
  decide +kernel

/-- The packed pairings at the node `810`. -/
def resNode810 : ℕ := precomputed% 26775 0x83111b5d23d30986
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 810)
    (fun v ↦ residualKernel.profStage1 v 810) 810)

/-- At `β = 810π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode810`. -/
theorem resNode810_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 810)
      (fun v ↦ residualKernel.profStage1 v 810) 810 resNode810 = true := by
  decide +kernel

/-- The packed pairings at the node `811`. -/
def resNode811 : ℕ := precomputed% 26775 0xb85876f8301d41f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 811)
    (fun v ↦ residualKernel.profStage1 v 811) 811)

/-- At `β = 811π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode811`. -/
theorem resNode811_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 811)
      (fun v ↦ residualKernel.profStage1 v 811) 811 resNode811 = true := by
  decide +kernel

/-- The packed pairings at the node `812`. -/
def resNode812 : ℕ := precomputed% 26775 0x8864558ef930f5f1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 812)
    (fun v ↦ residualKernel.profStage1 v 812) 812)

/-- At `β = 812π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode812`. -/
theorem resNode812_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 812)
      (fun v ↦ residualKernel.profStage1 v 812) 812 resNode812 = true := by
  decide +kernel

/-- The packed pairings at the node `813`. -/
def resNode813 : ℕ := precomputed% 26775 0x6d8e7e505ad14be6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 813)
    (fun v ↦ residualKernel.profStage1 v 813) 813)

/-- At `β = 813π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode813`. -/
theorem resNode813_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 813)
      (fun v ↦ residualKernel.profStage1 v 813) 813 resNode813 = true := by
  decide +kernel

/-- The packed pairings at the node `814`. -/
def resNode814 : ℕ := precomputed% 26775 0xd1e6b1757d081d7e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 814)
    (fun v ↦ residualKernel.profStage1 v 814) 814)

/-- At `β = 814π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode814`. -/
theorem resNode814_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 814)
      (fun v ↦ residualKernel.profStage1 v 814) 814 resNode814 = true := by
  decide +kernel

/-- The packed pairings at the node `815`. -/
def resNode815 : ℕ := precomputed% 26775 0xc7de6756a7800d7d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 815)
    (fun v ↦ residualKernel.profStage1 v 815) 815)

/-- At `β = 815π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode815`. -/
theorem resNode815_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 815)
      (fun v ↦ residualKernel.profStage1 v 815) 815 resNode815 = true := by
  decide +kernel

/-- The packed pairings at the node `816`. -/
def resNode816 : ℕ := precomputed% 26775 0xd1d0fa57578ae657
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 816)
    (fun v ↦ residualKernel.profStage1 v 816) 816)

/-- At `β = 816π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode816`. -/
theorem resNode816_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 816)
      (fun v ↦ residualKernel.profStage1 v 816) 816 resNode816 = true := by
  decide +kernel

/-- The packed pairings at the node `817`. -/
def resNode817 : ℕ := precomputed% 26775 0x13190cadb9e0a58e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 817)
    (fun v ↦ residualKernel.profStage1 v 817) 817)

/-- At `β = 817π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode817`. -/
theorem resNode817_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 817)
      (fun v ↦ residualKernel.profStage1 v 817) 817 resNode817 = true := by
  decide +kernel

/-- The packed pairings at the node `818`. -/
def resNode818 : ℕ := precomputed% 26775 0xebc85e7130bb33c1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 818)
    (fun v ↦ residualKernel.profStage1 v 818) 818)

/-- At `β = 818π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode818`. -/
theorem resNode818_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 818)
      (fun v ↦ residualKernel.profStage1 v 818) 818 resNode818 = true := by
  decide +kernel

/-- The packed pairings at the node `819`. -/
def resNode819 : ℕ := precomputed% 26775 0x6a987b0823a6532a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 819)
    (fun v ↦ residualKernel.profStage1 v 819) 819)

/-- At `β = 819π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode819`. -/
theorem resNode819_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 819)
      (fun v ↦ residualKernel.profStage1 v 819) 819 resNode819 = true := by
  decide +kernel

/-- The packed pairings at the node `820`. -/
def resNode820 : ℕ := precomputed% 26775 0x73aeb30dad6d4f34
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 820)
    (fun v ↦ residualKernel.profStage1 v 820) 820)

/-- At `β = 820π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode820`. -/
theorem resNode820_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 820)
      (fun v ↦ residualKernel.profStage1 v 820) 820 resNode820 = true := by
  decide +kernel

/-- The packed pairings at the node `821`. -/
def resNode821 : ℕ := precomputed% 26775 0xb88c74252876214b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 821)
    (fun v ↦ residualKernel.profStage1 v 821) 821)

/-- At `β = 821π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode821`. -/
theorem resNode821_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 821)
      (fun v ↦ residualKernel.profStage1 v 821) 821 resNode821 = true := by
  decide +kernel

/-- The packed pairings at the node `822`. -/
def resNode822 : ℕ := precomputed% 26775 0xc7f7a3315d20d1f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 822)
    (fun v ↦ residualKernel.profStage1 v 822) 822)

/-- At `β = 822π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode822`. -/
theorem resNode822_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 822)
      (fun v ↦ residualKernel.profStage1 v 822) 822 resNode822 = true := by
  decide +kernel

/-- The packed pairings at the node `823`. -/
def resNode823 : ℕ := precomputed% 26775 0x7d924657451f353f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 823)
    (fun v ↦ residualKernel.profStage1 v 823) 823)

/-- At `β = 823π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode823`. -/
theorem resNode823_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 823)
      (fun v ↦ residualKernel.profStage1 v 823) 823 resNode823 = true := by
  decide +kernel

/-- The packed pairings at the node `824`. -/
def resNode824 : ℕ := precomputed% 26775 0x166f1a7f27bab895
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 824)
    (fun v ↦ residualKernel.profStage1 v 824) 824)

/-- At `β = 824π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode824`. -/
theorem resNode824_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 824)
      (fun v ↦ residualKernel.profStage1 v 824) 824 resNode824 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
