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
# The residual pairings at the nodes 50 to 74

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `50`. -/
def resNode50 : ℕ := precomputed% 26775 0x41e7243010291c0b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 50)
    (fun v ↦ residualKernel.profStage1 v 50) 50)

/-- At `β = 50π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode50`. -/
theorem resNode50_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 50)
      (fun v ↦ residualKernel.profStage1 v 50) 50 resNode50 = true := by
  decide +kernel

/-- The packed pairings at the node `51`. -/
def resNode51 : ℕ := precomputed% 26775 0xb890b1d89c049ae9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 51)
    (fun v ↦ residualKernel.profStage1 v 51) 51)

/-- At `β = 51π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode51`. -/
theorem resNode51_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 51)
      (fun v ↦ residualKernel.profStage1 v 51) 51 resNode51 = true := by
  decide +kernel

/-- The packed pairings at the node `52`. -/
def resNode52 : ℕ := precomputed% 26775 0x2b6a9c511640bfba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 52)
    (fun v ↦ residualKernel.profStage1 v 52) 52)

/-- At `β = 52π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode52`. -/
theorem resNode52_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 52)
      (fun v ↦ residualKernel.profStage1 v 52) 52 resNode52 = true := by
  decide +kernel

/-- The packed pairings at the node `53`. -/
def resNode53 : ℕ := precomputed% 26775 0x0a1af143da7cc5cf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 53)
    (fun v ↦ residualKernel.profStage1 v 53) 53)

/-- At `β = 53π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode53`. -/
theorem resNode53_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 53)
      (fun v ↦ residualKernel.profStage1 v 53) 53 resNode53 = true := by
  decide +kernel

/-- The packed pairings at the node `54`. -/
def resNode54 : ℕ := precomputed% 26775 0x287eac3481a2a962
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 54)
    (fun v ↦ residualKernel.profStage1 v 54) 54)

/-- At `β = 54π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode54`. -/
theorem resNode54_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 54)
      (fun v ↦ residualKernel.profStage1 v 54) 54 resNode54 = true := by
  decide +kernel

/-- The packed pairings at the node `55`. -/
def resNode55 : ℕ := precomputed% 26775 0x495348a4cd1be6c9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 55)
    (fun v ↦ residualKernel.profStage1 v 55) 55)

/-- At `β = 55π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode55`. -/
theorem resNode55_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 55)
      (fun v ↦ residualKernel.profStage1 v 55) 55 resNode55 = true := by
  decide +kernel

/-- The packed pairings at the node `56`. -/
def resNode56 : ℕ := precomputed% 26775 0x8de373560782bd34
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 56)
    (fun v ↦ residualKernel.profStage1 v 56) 56)

/-- At `β = 56π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode56`. -/
theorem resNode56_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 56)
      (fun v ↦ residualKernel.profStage1 v 56) 56 resNode56 = true := by
  decide +kernel

/-- The packed pairings at the node `57`. -/
def resNode57 : ℕ := precomputed% 26775 0xe91c9260efe9b49a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 57)
    (fun v ↦ residualKernel.profStage1 v 57) 57)

/-- At `β = 57π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode57`. -/
theorem resNode57_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 57)
      (fun v ↦ residualKernel.profStage1 v 57) 57 resNode57 = true := by
  decide +kernel

/-- The packed pairings at the node `58`. -/
def resNode58 : ℕ := precomputed% 26775 0x82caf67970d01016
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 58)
    (fun v ↦ residualKernel.profStage1 v 58) 58)

/-- At `β = 58π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode58`. -/
theorem resNode58_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 58)
      (fun v ↦ residualKernel.profStage1 v 58) 58 resNode58 = true := by
  decide +kernel

/-- The packed pairings at the node `59`. -/
def resNode59 : ℕ := precomputed% 26775 0x0e78001df1ad8b77
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 59)
    (fun v ↦ residualKernel.profStage1 v 59) 59)

/-- At `β = 59π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode59`. -/
theorem resNode59_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 59)
      (fun v ↦ residualKernel.profStage1 v 59) 59 resNode59 = true := by
  decide +kernel

/-- The packed pairings at the node `60`. -/
def resNode60 : ℕ := precomputed% 26775 0x0dd5934ddceb1a4b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 60)
    (fun v ↦ residualKernel.profStage1 v 60) 60)

/-- At `β = 60π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode60`. -/
theorem resNode60_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 60)
      (fun v ↦ residualKernel.profStage1 v 60) 60 resNode60 = true := by
  decide +kernel

/-- The packed pairings at the node `61`. -/
def resNode61 : ℕ := precomputed% 26775 0x3608f7cd9f1a0d3e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 61)
    (fun v ↦ residualKernel.profStage1 v 61) 61)

/-- At `β = 61π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode61`. -/
theorem resNode61_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 61)
      (fun v ↦ residualKernel.profStage1 v 61) 61 resNode61 = true := by
  decide +kernel

/-- The packed pairings at the node `62`. -/
def resNode62 : ℕ := precomputed% 26775 0x6920ecbea8d83eb0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 62)
    (fun v ↦ residualKernel.profStage1 v 62) 62)

/-- At `β = 62π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode62`. -/
theorem resNode62_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 62)
      (fun v ↦ residualKernel.profStage1 v 62) 62 resNode62 = true := by
  decide +kernel

/-- The packed pairings at the node `63`. -/
def resNode63 : ℕ := precomputed% 26775 0x54db8b7b6524a80c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 63)
    (fun v ↦ residualKernel.profStage1 v 63) 63)

/-- At `β = 63π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode63`. -/
theorem resNode63_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 63)
      (fun v ↦ residualKernel.profStage1 v 63) 63 resNode63 = true := by
  decide +kernel

/-- The packed pairings at the node `64`. -/
def resNode64 : ℕ := precomputed% 26775 0x02193ee93f007acd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 64)
    (fun v ↦ residualKernel.profStage1 v 64) 64)

/-- At `β = 64π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode64`. -/
theorem resNode64_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 64)
      (fun v ↦ residualKernel.profStage1 v 64) 64 resNode64 = true := by
  decide +kernel

/-- The packed pairings at the node `65`. -/
def resNode65 : ℕ := precomputed% 26775 0x27fac390914b87e3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 65)
    (fun v ↦ residualKernel.profStage1 v 65) 65)

/-- At `β = 65π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode65`. -/
theorem resNode65_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 65)
      (fun v ↦ residualKernel.profStage1 v 65) 65 resNode65 = true := by
  decide +kernel

/-- The packed pairings at the node `66`. -/
def resNode66 : ℕ := precomputed% 26775 0x776a21a2ee7cc0ad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 66)
    (fun v ↦ residualKernel.profStage1 v 66) 66)

/-- At `β = 66π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode66`. -/
theorem resNode66_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 66)
      (fun v ↦ residualKernel.profStage1 v 66) 66 resNode66 = true := by
  decide +kernel

/-- The packed pairings at the node `67`. -/
def resNode67 : ℕ := precomputed% 26775 0xbd92391c76ed672f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 67)
    (fun v ↦ residualKernel.profStage1 v 67) 67)

/-- At `β = 67π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode67`. -/
theorem resNode67_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 67)
      (fun v ↦ residualKernel.profStage1 v 67) 67 resNode67 = true := by
  decide +kernel

/-- The packed pairings at the node `68`. -/
def resNode68 : ℕ := precomputed% 26775 0x6830b2b0efefe504
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 68)
    (fun v ↦ residualKernel.profStage1 v 68) 68)

/-- At `β = 68π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode68`. -/
theorem resNode68_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 68)
      (fun v ↦ residualKernel.profStage1 v 68) 68 resNode68 = true := by
  decide +kernel

/-- The packed pairings at the node `69`. -/
def resNode69 : ℕ := precomputed% 26775 0x13ba052012dc050f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 69)
    (fun v ↦ residualKernel.profStage1 v 69) 69)

/-- At `β = 69π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode69`. -/
theorem resNode69_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 69)
      (fun v ↦ residualKernel.profStage1 v 69) 69 resNode69 = true := by
  decide +kernel

/-- The packed pairings at the node `70`. -/
def resNode70 : ℕ := precomputed% 26775 0xa53f37dbc16be31a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 70)
    (fun v ↦ residualKernel.profStage1 v 70) 70)

/-- At `β = 70π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode70`. -/
theorem resNode70_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 70)
      (fun v ↦ residualKernel.profStage1 v 70) 70 resNode70 = true := by
  decide +kernel

/-- The packed pairings at the node `71`. -/
def resNode71 : ℕ := precomputed% 26775 0x6e0c9cec13e25b24
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 71)
    (fun v ↦ residualKernel.profStage1 v 71) 71)

/-- At `β = 71π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode71`. -/
theorem resNode71_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 71)
      (fun v ↦ residualKernel.profStage1 v 71) 71 resNode71 = true := by
  decide +kernel

/-- The packed pairings at the node `72`. -/
def resNode72 : ℕ := precomputed% 26775 0x7e445756c3374478
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 72)
    (fun v ↦ residualKernel.profStage1 v 72) 72)

/-- At `β = 72π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode72`. -/
theorem resNode72_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 72)
      (fun v ↦ residualKernel.profStage1 v 72) 72 resNode72 = true := by
  decide +kernel

/-- The packed pairings at the node `73`. -/
def resNode73 : ℕ := precomputed% 26775 0x6489054a981d07cf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 73)
    (fun v ↦ residualKernel.profStage1 v 73) 73)

/-- At `β = 73π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode73`. -/
theorem resNode73_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 73)
      (fun v ↦ residualKernel.profStage1 v 73) 73 resNode73 = true := by
  decide +kernel

/-- The packed pairings at the node `74`. -/
def resNode74 : ℕ := precomputed% 26775 0x65cbb57752dce089
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 74)
    (fun v ↦ residualKernel.profStage1 v 74) 74)

/-- At `β = 74π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode74`. -/
theorem resNode74_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 74)
      (fun v ↦ residualKernel.profStage1 v 74) 74 resNode74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
