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
# The residual pairings at the nodes 0 to 24

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `0`. -/
def resNode0 : ℕ := precomputed% 26775 0x8fbec37e26069fb2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 0)
    (fun v ↦ residualKernel.profStage1 v 0) 0)

/-- At `β = 0π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode0`. -/
theorem resNode0_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 0)
      (fun v ↦ residualKernel.profStage1 v 0) 0 resNode0 = true := by
  decide +kernel

/-- The packed pairings at the node `1`. -/
def resNode1 : ℕ := precomputed% 26775 0x3c90f9f7f15a7e79
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1)
    (fun v ↦ residualKernel.profStage1 v 1) 1)

/-- At `β = 1π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1`. -/
theorem resNode1_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1)
      (fun v ↦ residualKernel.profStage1 v 1) 1 resNode1 = true := by
  decide +kernel

/-- The packed pairings at the node `2`. -/
def resNode2 : ℕ := precomputed% 26775 0x9abe6f07e1cf11e2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 2)
    (fun v ↦ residualKernel.profStage1 v 2) 2)

/-- At `β = 2π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode2`. -/
theorem resNode2_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 2)
      (fun v ↦ residualKernel.profStage1 v 2) 2 resNode2 = true := by
  decide +kernel

/-- The packed pairings at the node `3`. -/
def resNode3 : ℕ := precomputed% 26775 0x4e2a383585d1b95b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 3)
    (fun v ↦ residualKernel.profStage1 v 3) 3)

/-- At `β = 3π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode3`. -/
theorem resNode3_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 3)
      (fun v ↦ residualKernel.profStage1 v 3) 3 resNode3 = true := by
  decide +kernel

/-- The packed pairings at the node `4`. -/
def resNode4 : ℕ := precomputed% 26775 0xd440c39837e99349
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 4)
    (fun v ↦ residualKernel.profStage1 v 4) 4)

/-- At `β = 4π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode4`. -/
theorem resNode4_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 4)
      (fun v ↦ residualKernel.profStage1 v 4) 4 resNode4 = true := by
  decide +kernel

/-- The packed pairings at the node `5`. -/
def resNode5 : ℕ := precomputed% 26775 0x3f9db3838aa32032
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 5)
    (fun v ↦ residualKernel.profStage1 v 5) 5)

/-- At `β = 5π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode5`. -/
theorem resNode5_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 5)
      (fun v ↦ residualKernel.profStage1 v 5) 5 resNode5 = true := by
  decide +kernel

/-- The packed pairings at the node `6`. -/
def resNode6 : ℕ := precomputed% 26775 0x63dc7889374861f7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 6)
    (fun v ↦ residualKernel.profStage1 v 6) 6)

/-- At `β = 6π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode6`. -/
theorem resNode6_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 6)
      (fun v ↦ residualKernel.profStage1 v 6) 6 resNode6 = true := by
  decide +kernel

/-- The packed pairings at the node `7`. -/
def resNode7 : ℕ := precomputed% 26775 0xbd6bb4a31a126ec5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 7)
    (fun v ↦ residualKernel.profStage1 v 7) 7)

/-- At `β = 7π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode7`. -/
theorem resNode7_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 7)
      (fun v ↦ residualKernel.profStage1 v 7) 7 resNode7 = true := by
  decide +kernel

/-- The packed pairings at the node `8`. -/
def resNode8 : ℕ := precomputed% 26775 0x5f6875890ade8f90
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 8)
    (fun v ↦ residualKernel.profStage1 v 8) 8)

/-- At `β = 8π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode8`. -/
theorem resNode8_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 8)
      (fun v ↦ residualKernel.profStage1 v 8) 8 resNode8 = true := by
  decide +kernel

/-- The packed pairings at the node `9`. -/
def resNode9 : ℕ := precomputed% 26775 0x66d918e2622ef781
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 9)
    (fun v ↦ residualKernel.profStage1 v 9) 9)

/-- At `β = 9π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode9`. -/
theorem resNode9_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 9)
      (fun v ↦ residualKernel.profStage1 v 9) 9 resNode9 = true := by
  decide +kernel

/-- The packed pairings at the node `10`. -/
def resNode10 : ℕ := precomputed% 26775 0x2cc3f9be37ab3c64
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 10)
    (fun v ↦ residualKernel.profStage1 v 10) 10)

/-- At `β = 10π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode10`. -/
theorem resNode10_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 10)
      (fun v ↦ residualKernel.profStage1 v 10) 10 resNode10 = true := by
  decide +kernel

/-- The packed pairings at the node `11`. -/
def resNode11 : ℕ := precomputed% 26775 0x9c478577569e0092
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 11)
    (fun v ↦ residualKernel.profStage1 v 11) 11)

/-- At `β = 11π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode11`. -/
theorem resNode11_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 11)
      (fun v ↦ residualKernel.profStage1 v 11) 11 resNode11 = true := by
  decide +kernel

/-- The packed pairings at the node `12`. -/
def resNode12 : ℕ := precomputed% 26775 0x43f3a7643c5b5b2a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 12)
    (fun v ↦ residualKernel.profStage1 v 12) 12)

/-- At `β = 12π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode12`. -/
theorem resNode12_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 12)
      (fun v ↦ residualKernel.profStage1 v 12) 12 resNode12 = true := by
  decide +kernel

/-- The packed pairings at the node `13`. -/
def resNode13 : ℕ := precomputed% 26775 0x11462c6e5770a835
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 13)
    (fun v ↦ residualKernel.profStage1 v 13) 13)

/-- At `β = 13π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode13`. -/
theorem resNode13_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 13)
      (fun v ↦ residualKernel.profStage1 v 13) 13 resNode13 = true := by
  decide +kernel

/-- The packed pairings at the node `14`. -/
def resNode14 : ℕ := precomputed% 26775 0x479faa0864d9cc80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 14)
    (fun v ↦ residualKernel.profStage1 v 14) 14)

/-- At `β = 14π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode14`. -/
theorem resNode14_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 14)
      (fun v ↦ residualKernel.profStage1 v 14) 14 resNode14 = true := by
  decide +kernel

/-- The packed pairings at the node `15`. -/
def resNode15 : ℕ := precomputed% 26775 0x503ddfb98e6e20a4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 15)
    (fun v ↦ residualKernel.profStage1 v 15) 15)

/-- At `β = 15π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode15`. -/
theorem resNode15_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 15)
      (fun v ↦ residualKernel.profStage1 v 15) 15 resNode15 = true := by
  decide +kernel

/-- The packed pairings at the node `16`. -/
def resNode16 : ℕ := precomputed% 26775 0x88981b81fda5f468
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 16)
    (fun v ↦ residualKernel.profStage1 v 16) 16)

/-- At `β = 16π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode16`. -/
theorem resNode16_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 16)
      (fun v ↦ residualKernel.profStage1 v 16) 16 resNode16 = true := by
  decide +kernel

/-- The packed pairings at the node `17`. -/
def resNode17 : ℕ := precomputed% 26775 0x748627b37b69770d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 17)
    (fun v ↦ residualKernel.profStage1 v 17) 17)

/-- At `β = 17π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode17`. -/
theorem resNode17_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 17)
      (fun v ↦ residualKernel.profStage1 v 17) 17 resNode17 = true := by
  decide +kernel

/-- The packed pairings at the node `18`. -/
def resNode18 : ℕ := precomputed% 26775 0xa837a861ce545ea6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 18)
    (fun v ↦ residualKernel.profStage1 v 18) 18)

/-- At `β = 18π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode18`. -/
theorem resNode18_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 18)
      (fun v ↦ residualKernel.profStage1 v 18) 18 resNode18 = true := by
  decide +kernel

/-- The packed pairings at the node `19`. -/
def resNode19 : ℕ := precomputed% 26775 0xf6c9dd99b0a88345
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 19)
    (fun v ↦ residualKernel.profStage1 v 19) 19)

/-- At `β = 19π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode19`. -/
theorem resNode19_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 19)
      (fun v ↦ residualKernel.profStage1 v 19) 19 resNode19 = true := by
  decide +kernel

/-- The packed pairings at the node `20`. -/
def resNode20 : ℕ := precomputed% 26775 0xd713f899fe80a664
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 20)
    (fun v ↦ residualKernel.profStage1 v 20) 20)

/-- At `β = 20π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode20`. -/
theorem resNode20_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 20)
      (fun v ↦ residualKernel.profStage1 v 20) 20 resNode20 = true := by
  decide +kernel

/-- The packed pairings at the node `21`. -/
def resNode21 : ℕ := precomputed% 26775 0x8f2ff4de33595526
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 21)
    (fun v ↦ residualKernel.profStage1 v 21) 21)

/-- At `β = 21π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode21`. -/
theorem resNode21_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 21)
      (fun v ↦ residualKernel.profStage1 v 21) 21 resNode21 = true := by
  decide +kernel

/-- The packed pairings at the node `22`. -/
def resNode22 : ℕ := precomputed% 26775 0xd1abc555d34a80de
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 22)
    (fun v ↦ residualKernel.profStage1 v 22) 22)

/-- At `β = 22π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode22`. -/
theorem resNode22_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 22)
      (fun v ↦ residualKernel.profStage1 v 22) 22 resNode22 = true := by
  decide +kernel

/-- The packed pairings at the node `23`. -/
def resNode23 : ℕ := precomputed% 26775 0xa994a1f3075b459a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 23)
    (fun v ↦ residualKernel.profStage1 v 23) 23)

/-- At `β = 23π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode23`. -/
theorem resNode23_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 23)
      (fun v ↦ residualKernel.profStage1 v 23) 23 resNode23 = true := by
  decide +kernel

/-- The packed pairings at the node `24`. -/
def resNode24 : ℕ := precomputed% 26775 0xc9cf6edd47175e5d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 24)
    (fun v ↦ residualKernel.profStage1 v 24) 24)

/-- At `β = 24π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode24`. -/
theorem resNode24_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 24)
      (fun v ↦ residualKernel.profStage1 v 24) 24 resNode24 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
