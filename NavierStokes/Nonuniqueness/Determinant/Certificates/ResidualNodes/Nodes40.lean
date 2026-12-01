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
# The residual pairings at the nodes 1000 to 1024

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1000`. -/
def resNode1000 : ℕ := precomputed% 26775 0xa539d75f1efadd01
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1000)
    (fun v ↦ residualKernel.profStage1 v 1000) 1000)

/-- At `β = 1000π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1000`. -/
theorem resNode1000_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1000)
      (fun v ↦ residualKernel.profStage1 v 1000) 1000 resNode1000 = true := by
  decide +kernel

/-- The packed pairings at the node `1001`. -/
def resNode1001 : ℕ := precomputed% 26775 0xed0196f2d695c55d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1001)
    (fun v ↦ residualKernel.profStage1 v 1001) 1001)

/-- At `β = 1001π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1001`. -/
theorem resNode1001_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1001)
      (fun v ↦ residualKernel.profStage1 v 1001) 1001 resNode1001 = true := by
  decide +kernel

/-- The packed pairings at the node `1002`. -/
def resNode1002 : ℕ := precomputed% 26775 0x6b7e95a6bb862d74
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1002)
    (fun v ↦ residualKernel.profStage1 v 1002) 1002)

/-- At `β = 1002π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1002`. -/
theorem resNode1002_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1002)
      (fun v ↦ residualKernel.profStage1 v 1002) 1002 resNode1002 = true := by
  decide +kernel

/-- The packed pairings at the node `1003`. -/
def resNode1003 : ℕ := precomputed% 26775 0x11ff4f2f3c6f03b8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1003)
    (fun v ↦ residualKernel.profStage1 v 1003) 1003)

/-- At `β = 1003π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1003`. -/
theorem resNode1003_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1003)
      (fun v ↦ residualKernel.profStage1 v 1003) 1003 resNode1003 = true := by
  decide +kernel

/-- The packed pairings at the node `1004`. -/
def resNode1004 : ℕ := precomputed% 26775 0x7106089f701e65ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1004)
    (fun v ↦ residualKernel.profStage1 v 1004) 1004)

/-- At `β = 1004π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1004`. -/
theorem resNode1004_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1004)
      (fun v ↦ residualKernel.profStage1 v 1004) 1004 resNode1004 = true := by
  decide +kernel

/-- The packed pairings at the node `1005`. -/
def resNode1005 : ℕ := precomputed% 26775 0x821fb40dad882f76
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1005)
    (fun v ↦ residualKernel.profStage1 v 1005) 1005)

/-- At `β = 1005π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1005`. -/
theorem resNode1005_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1005)
      (fun v ↦ residualKernel.profStage1 v 1005) 1005 resNode1005 = true := by
  decide +kernel

/-- The packed pairings at the node `1006`. -/
def resNode1006 : ℕ := precomputed% 26775 0x3cb996fb94e8dc8f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1006)
    (fun v ↦ residualKernel.profStage1 v 1006) 1006)

/-- At `β = 1006π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1006`. -/
theorem resNode1006_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1006)
      (fun v ↦ residualKernel.profStage1 v 1006) 1006 resNode1006 = true := by
  decide +kernel

/-- The packed pairings at the node `1007`. -/
def resNode1007 : ℕ := precomputed% 26775 0xc18800bf0303f31d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1007)
    (fun v ↦ residualKernel.profStage1 v 1007) 1007)

/-- At `β = 1007π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1007`. -/
theorem resNode1007_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1007)
      (fun v ↦ residualKernel.profStage1 v 1007) 1007 resNode1007 = true := by
  decide +kernel

/-- The packed pairings at the node `1008`. -/
def resNode1008 : ℕ := precomputed% 26775 0xee22eb039af92535
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1008)
    (fun v ↦ residualKernel.profStage1 v 1008) 1008)

/-- At `β = 1008π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1008`. -/
theorem resNode1008_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1008)
      (fun v ↦ residualKernel.profStage1 v 1008) 1008 resNode1008 = true := by
  decide +kernel

/-- The packed pairings at the node `1009`. -/
def resNode1009 : ℕ := precomputed% 26775 0x3549e767401f10c1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1009)
    (fun v ↦ residualKernel.profStage1 v 1009) 1009)

/-- At `β = 1009π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1009`. -/
theorem resNode1009_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1009)
      (fun v ↦ residualKernel.profStage1 v 1009) 1009 resNode1009 = true := by
  decide +kernel

/-- The packed pairings at the node `1010`. -/
def resNode1010 : ℕ := precomputed% 26775 0xce5e56e71fdbc071
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1010)
    (fun v ↦ residualKernel.profStage1 v 1010) 1010)

/-- At `β = 1010π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1010`. -/
theorem resNode1010_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1010)
      (fun v ↦ residualKernel.profStage1 v 1010) 1010 resNode1010 = true := by
  decide +kernel

/-- The packed pairings at the node `1011`. -/
def resNode1011 : ℕ := precomputed% 26775 0x357f1b2a8855b808
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1011)
    (fun v ↦ residualKernel.profStage1 v 1011) 1011)

/-- At `β = 1011π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1011`. -/
theorem resNode1011_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1011)
      (fun v ↦ residualKernel.profStage1 v 1011) 1011 resNode1011 = true := by
  decide +kernel

/-- The packed pairings at the node `1012`. -/
def resNode1012 : ℕ := precomputed% 26775 0xf6c454d8626f21d8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1012)
    (fun v ↦ residualKernel.profStage1 v 1012) 1012)

/-- At `β = 1012π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1012`. -/
theorem resNode1012_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1012)
      (fun v ↦ residualKernel.profStage1 v 1012) 1012 resNode1012 = true := by
  decide +kernel

/-- The packed pairings at the node `1013`. -/
def resNode1013 : ℕ := precomputed% 26775 0xb33758f7c82cb954
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1013)
    (fun v ↦ residualKernel.profStage1 v 1013) 1013)

/-- At `β = 1013π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1013`. -/
theorem resNode1013_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1013)
      (fun v ↦ residualKernel.profStage1 v 1013) 1013 resNode1013 = true := by
  decide +kernel

/-- The packed pairings at the node `1014`. -/
def resNode1014 : ℕ := precomputed% 26775 0x61284757516e2189
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1014)
    (fun v ↦ residualKernel.profStage1 v 1014) 1014)

/-- At `β = 1014π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1014`. -/
theorem resNode1014_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1014)
      (fun v ↦ residualKernel.profStage1 v 1014) 1014 resNode1014 = true := by
  decide +kernel

/-- The packed pairings at the node `1015`. -/
def resNode1015 : ℕ := precomputed% 26775 0x6d8405f945ee0177
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1015)
    (fun v ↦ residualKernel.profStage1 v 1015) 1015)

/-- At `β = 1015π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1015`. -/
theorem resNode1015_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1015)
      (fun v ↦ residualKernel.profStage1 v 1015) 1015 resNode1015 = true := by
  decide +kernel

/-- The packed pairings at the node `1016`. -/
def resNode1016 : ℕ := precomputed% 26775 0x7309a019029fcdd6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1016)
    (fun v ↦ residualKernel.profStage1 v 1016) 1016)

/-- At `β = 1016π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1016`. -/
theorem resNode1016_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1016)
      (fun v ↦ residualKernel.profStage1 v 1016) 1016 resNode1016 = true := by
  decide +kernel

/-- The packed pairings at the node `1017`. -/
def resNode1017 : ℕ := precomputed% 26775 0xced70a8e7f9e8f6b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1017)
    (fun v ↦ residualKernel.profStage1 v 1017) 1017)

/-- At `β = 1017π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1017`. -/
theorem resNode1017_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1017)
      (fun v ↦ residualKernel.profStage1 v 1017) 1017 resNode1017 = true := by
  decide +kernel

/-- The packed pairings at the node `1018`. -/
def resNode1018 : ℕ := precomputed% 26775 0x6df3a304954194f8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1018)
    (fun v ↦ residualKernel.profStage1 v 1018) 1018)

/-- At `β = 1018π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1018`. -/
theorem resNode1018_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1018)
      (fun v ↦ residualKernel.profStage1 v 1018) 1018 resNode1018 = true := by
  decide +kernel

/-- The packed pairings at the node `1019`. -/
def resNode1019 : ℕ := precomputed% 26775 0xe5bd4b522bd3cb78
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1019)
    (fun v ↦ residualKernel.profStage1 v 1019) 1019)

/-- At `β = 1019π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1019`. -/
theorem resNode1019_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1019)
      (fun v ↦ residualKernel.profStage1 v 1019) 1019 resNode1019 = true := by
  decide +kernel

/-- The packed pairings at the node `1020`. -/
def resNode1020 : ℕ := precomputed% 26775 0x5e6546b752a28c70
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1020)
    (fun v ↦ residualKernel.profStage1 v 1020) 1020)

/-- At `β = 1020π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1020`. -/
theorem resNode1020_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1020)
      (fun v ↦ residualKernel.profStage1 v 1020) 1020 resNode1020 = true := by
  decide +kernel

/-- The packed pairings at the node `1021`. -/
def resNode1021 : ℕ := precomputed% 26775 0x609897105f54779a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1021)
    (fun v ↦ residualKernel.profStage1 v 1021) 1021)

/-- At `β = 1021π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1021`. -/
theorem resNode1021_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1021)
      (fun v ↦ residualKernel.profStage1 v 1021) 1021 resNode1021 = true := by
  decide +kernel

/-- The packed pairings at the node `1022`. -/
def resNode1022 : ℕ := precomputed% 26775 0x99b1738bad803cdd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1022)
    (fun v ↦ residualKernel.profStage1 v 1022) 1022)

/-- At `β = 1022π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1022`. -/
theorem resNode1022_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1022)
      (fun v ↦ residualKernel.profStage1 v 1022) 1022 resNode1022 = true := by
  decide +kernel

/-- The packed pairings at the node `1023`. -/
def resNode1023 : ℕ := precomputed% 26775 0xc0ed6c980f435e2b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1023)
    (fun v ↦ residualKernel.profStage1 v 1023) 1023)

/-- At `β = 1023π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1023`. -/
theorem resNode1023_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1023)
      (fun v ↦ residualKernel.profStage1 v 1023) 1023 resNode1023 = true := by
  decide +kernel

/-- The packed pairings at the node `1024`. -/
def resNode1024 : ℕ := precomputed% 26775 0x431f8042bfd157a3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1024)
    (fun v ↦ residualKernel.profStage1 v 1024) 1024)

/-- At `β = 1024π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1024`. -/
theorem resNode1024_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1024)
      (fun v ↦ residualKernel.profStage1 v 1024) 1024 resNode1024 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
