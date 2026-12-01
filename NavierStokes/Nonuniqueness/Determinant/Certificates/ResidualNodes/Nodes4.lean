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
# The residual pairings at the nodes 100 to 124

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `100`. -/
def resNode100 : ℕ := precomputed% 26775 0x6f46ec3ed2f7ec00
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 100)
    (fun v ↦ residualKernel.profStage1 v 100) 100)

/-- At `β = 100π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode100`. -/
theorem resNode100_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 100)
      (fun v ↦ residualKernel.profStage1 v 100) 100 resNode100 = true := by
  decide +kernel

/-- The packed pairings at the node `101`. -/
def resNode101 : ℕ := precomputed% 26775 0xb901e048d9d84631
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 101)
    (fun v ↦ residualKernel.profStage1 v 101) 101)

/-- At `β = 101π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode101`. -/
theorem resNode101_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 101)
      (fun v ↦ residualKernel.profStage1 v 101) 101 resNode101 = true := by
  decide +kernel

/-- The packed pairings at the node `102`. -/
def resNode102 : ℕ := precomputed% 26775 0xbae1df37de6512b5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 102)
    (fun v ↦ residualKernel.profStage1 v 102) 102)

/-- At `β = 102π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode102`. -/
theorem resNode102_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 102)
      (fun v ↦ residualKernel.profStage1 v 102) 102 resNode102 = true := by
  decide +kernel

/-- The packed pairings at the node `103`. -/
def resNode103 : ℕ := precomputed% 26775 0xc92f86a77213ec41
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 103)
    (fun v ↦ residualKernel.profStage1 v 103) 103)

/-- At `β = 103π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode103`. -/
theorem resNode103_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 103)
      (fun v ↦ residualKernel.profStage1 v 103) 103 resNode103 = true := by
  decide +kernel

/-- The packed pairings at the node `104`. -/
def resNode104 : ℕ := precomputed% 26775 0x25eb0e2d5a22b303
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 104)
    (fun v ↦ residualKernel.profStage1 v 104) 104)

/-- At `β = 104π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode104`. -/
theorem resNode104_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 104)
      (fun v ↦ residualKernel.profStage1 v 104) 104 resNode104 = true := by
  decide +kernel

/-- The packed pairings at the node `105`. -/
def resNode105 : ℕ := precomputed% 26775 0xa20011d284ea30f9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 105)
    (fun v ↦ residualKernel.profStage1 v 105) 105)

/-- At `β = 105π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode105`. -/
theorem resNode105_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 105)
      (fun v ↦ residualKernel.profStage1 v 105) 105 resNode105 = true := by
  decide +kernel

/-- The packed pairings at the node `106`. -/
def resNode106 : ℕ := precomputed% 26775 0xfe7d253def138e03
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 106)
    (fun v ↦ residualKernel.profStage1 v 106) 106)

/-- At `β = 106π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode106`. -/
theorem resNode106_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 106)
      (fun v ↦ residualKernel.profStage1 v 106) 106 resNode106 = true := by
  decide +kernel

/-- The packed pairings at the node `107`. -/
def resNode107 : ℕ := precomputed% 26775 0x2284ea6cb53b5256
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 107)
    (fun v ↦ residualKernel.profStage1 v 107) 107)

/-- At `β = 107π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode107`. -/
theorem resNode107_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 107)
      (fun v ↦ residualKernel.profStage1 v 107) 107 resNode107 = true := by
  decide +kernel

/-- The packed pairings at the node `108`. -/
def resNode108 : ℕ := precomputed% 26775 0x4473cd28ddb290e6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 108)
    (fun v ↦ residualKernel.profStage1 v 108) 108)

/-- At `β = 108π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode108`. -/
theorem resNode108_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 108)
      (fun v ↦ residualKernel.profStage1 v 108) 108 resNode108 = true := by
  decide +kernel

/-- The packed pairings at the node `109`. -/
def resNode109 : ℕ := precomputed% 26775 0x317c12e2579233d4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 109)
    (fun v ↦ residualKernel.profStage1 v 109) 109)

/-- At `β = 109π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode109`. -/
theorem resNode109_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 109)
      (fun v ↦ residualKernel.profStage1 v 109) 109 resNode109 = true := by
  decide +kernel

/-- The packed pairings at the node `110`. -/
def resNode110 : ℕ := precomputed% 26775 0x09f43a3e916a8aae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 110)
    (fun v ↦ residualKernel.profStage1 v 110) 110)

/-- At `β = 110π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode110`. -/
theorem resNode110_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 110)
      (fun v ↦ residualKernel.profStage1 v 110) 110 resNode110 = true := by
  decide +kernel

/-- The packed pairings at the node `111`. -/
def resNode111 : ℕ := precomputed% 26775 0xbcf981ba97656675
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 111)
    (fun v ↦ residualKernel.profStage1 v 111) 111)

/-- At `β = 111π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode111`. -/
theorem resNode111_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 111)
      (fun v ↦ residualKernel.profStage1 v 111) 111 resNode111 = true := by
  decide +kernel

/-- The packed pairings at the node `112`. -/
def resNode112 : ℕ := precomputed% 26775 0x823fb7df857a7261
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 112)
    (fun v ↦ residualKernel.profStage1 v 112) 112)

/-- At `β = 112π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode112`. -/
theorem resNode112_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 112)
      (fun v ↦ residualKernel.profStage1 v 112) 112 resNode112 = true := by
  decide +kernel

/-- The packed pairings at the node `113`. -/
def resNode113 : ℕ := precomputed% 26775 0xd5e489e6f72d9b43
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 113)
    (fun v ↦ residualKernel.profStage1 v 113) 113)

/-- At `β = 113π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode113`. -/
theorem resNode113_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 113)
      (fun v ↦ residualKernel.profStage1 v 113) 113 resNode113 = true := by
  decide +kernel

/-- The packed pairings at the node `114`. -/
def resNode114 : ℕ := precomputed% 26775 0x4af1affe47ca7d71
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 114)
    (fun v ↦ residualKernel.profStage1 v 114) 114)

/-- At `β = 114π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode114`. -/
theorem resNode114_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 114)
      (fun v ↦ residualKernel.profStage1 v 114) 114 resNode114 = true := by
  decide +kernel

/-- The packed pairings at the node `115`. -/
def resNode115 : ℕ := precomputed% 26775 0xa219df3d58020fb0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 115)
    (fun v ↦ residualKernel.profStage1 v 115) 115)

/-- At `β = 115π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode115`. -/
theorem resNode115_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 115)
      (fun v ↦ residualKernel.profStage1 v 115) 115 resNode115 = true := by
  decide +kernel

/-- The packed pairings at the node `116`. -/
def resNode116 : ℕ := precomputed% 26775 0x2e4426cf18d3809d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 116)
    (fun v ↦ residualKernel.profStage1 v 116) 116)

/-- At `β = 116π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode116`. -/
theorem resNode116_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 116)
      (fun v ↦ residualKernel.profStage1 v 116) 116 resNode116 = true := by
  decide +kernel

/-- The packed pairings at the node `117`. -/
def resNode117 : ℕ := precomputed% 26775 0x2908f73f9438a397
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 117)
    (fun v ↦ residualKernel.profStage1 v 117) 117)

/-- At `β = 117π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode117`. -/
theorem resNode117_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 117)
      (fun v ↦ residualKernel.profStage1 v 117) 117 resNode117 = true := by
  decide +kernel

/-- The packed pairings at the node `118`. -/
def resNode118 : ℕ := precomputed% 26775 0xf9c16ee5af1003a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 118)
    (fun v ↦ residualKernel.profStage1 v 118) 118)

/-- At `β = 118π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode118`. -/
theorem resNode118_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 118)
      (fun v ↦ residualKernel.profStage1 v 118) 118 resNode118 = true := by
  decide +kernel

/-- The packed pairings at the node `119`. -/
def resNode119 : ℕ := precomputed% 26775 0xb51e952d48304962
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 119)
    (fun v ↦ residualKernel.profStage1 v 119) 119)

/-- At `β = 119π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode119`. -/
theorem resNode119_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 119)
      (fun v ↦ residualKernel.profStage1 v 119) 119 resNode119 = true := by
  decide +kernel

/-- The packed pairings at the node `120`. -/
def resNode120 : ℕ := precomputed% 26775 0xac40793a8323ea10
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 120)
    (fun v ↦ residualKernel.profStage1 v 120) 120)

/-- At `β = 120π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode120`. -/
theorem resNode120_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 120)
      (fun v ↦ residualKernel.profStage1 v 120) 120 resNode120 = true := by
  decide +kernel

/-- The packed pairings at the node `121`. -/
def resNode121 : ℕ := precomputed% 26775 0x4ab22864df23c152
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 121)
    (fun v ↦ residualKernel.profStage1 v 121) 121)

/-- At `β = 121π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode121`. -/
theorem resNode121_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 121)
      (fun v ↦ residualKernel.profStage1 v 121) 121 resNode121 = true := by
  decide +kernel

/-- The packed pairings at the node `122`. -/
def resNode122 : ℕ := precomputed% 26775 0x0ec41bbcbfd22939
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 122)
    (fun v ↦ residualKernel.profStage1 v 122) 122)

/-- At `β = 122π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode122`. -/
theorem resNode122_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 122)
      (fun v ↦ residualKernel.profStage1 v 122) 122 resNode122 = true := by
  decide +kernel

/-- The packed pairings at the node `123`. -/
def resNode123 : ℕ := precomputed% 26775 0x0f09c99757b21161
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 123)
    (fun v ↦ residualKernel.profStage1 v 123) 123)

/-- At `β = 123π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode123`. -/
theorem resNode123_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 123)
      (fun v ↦ residualKernel.profStage1 v 123) 123 resNode123 = true := by
  decide +kernel

/-- The packed pairings at the node `124`. -/
def resNode124 : ℕ := precomputed% 26775 0xcb4ec6c58f65a839
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 124)
    (fun v ↦ residualKernel.profStage1 v 124) 124)

/-- At `β = 124π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode124`. -/
theorem resNode124_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 124)
      (fun v ↦ residualKernel.profStage1 v 124) 124 resNode124 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
