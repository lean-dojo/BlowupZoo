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
# The residual pairings at the nodes 1225 to 1249

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1225`. -/
def resNode1225 : ℕ := precomputed% 26775 0x26d9435bcc18248d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1225)
    (fun v ↦ residualKernel.profStage1 v 1225) 1225)

/-- At `β = 1225π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1225`. -/
theorem resNode1225_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1225)
      (fun v ↦ residualKernel.profStage1 v 1225) 1225 resNode1225 = true := by
  decide +kernel

/-- The packed pairings at the node `1226`. -/
def resNode1226 : ℕ := precomputed% 26775 0x77bed8de8fab1163
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1226)
    (fun v ↦ residualKernel.profStage1 v 1226) 1226)

/-- At `β = 1226π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1226`. -/
theorem resNode1226_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1226)
      (fun v ↦ residualKernel.profStage1 v 1226) 1226 resNode1226 = true := by
  decide +kernel

/-- The packed pairings at the node `1227`. -/
def resNode1227 : ℕ := precomputed% 26775 0x07b4013cbcf00fd4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1227)
    (fun v ↦ residualKernel.profStage1 v 1227) 1227)

/-- At `β = 1227π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1227`. -/
theorem resNode1227_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1227)
      (fun v ↦ residualKernel.profStage1 v 1227) 1227 resNode1227 = true := by
  decide +kernel

/-- The packed pairings at the node `1228`. -/
def resNode1228 : ℕ := precomputed% 26775 0x1b1ce937acf403d8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1228)
    (fun v ↦ residualKernel.profStage1 v 1228) 1228)

/-- At `β = 1228π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1228`. -/
theorem resNode1228_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1228)
      (fun v ↦ residualKernel.profStage1 v 1228) 1228 resNode1228 = true := by
  decide +kernel

/-- The packed pairings at the node `1229`. -/
def resNode1229 : ℕ := precomputed% 26775 0x3770a7177fca649d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1229)
    (fun v ↦ residualKernel.profStage1 v 1229) 1229)

/-- At `β = 1229π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1229`. -/
theorem resNode1229_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1229)
      (fun v ↦ residualKernel.profStage1 v 1229) 1229 resNode1229 = true := by
  decide +kernel

/-- The packed pairings at the node `1230`. -/
def resNode1230 : ℕ := precomputed% 26775 0x7eb767d69fcd6e4f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1230)
    (fun v ↦ residualKernel.profStage1 v 1230) 1230)

/-- At `β = 1230π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1230`. -/
theorem resNode1230_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1230)
      (fun v ↦ residualKernel.profStage1 v 1230) 1230 resNode1230 = true := by
  decide +kernel

/-- The packed pairings at the node `1231`. -/
def resNode1231 : ℕ := precomputed% 26775 0xe44669cc646b5f3c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1231)
    (fun v ↦ residualKernel.profStage1 v 1231) 1231)

/-- At `β = 1231π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1231`. -/
theorem resNode1231_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1231)
      (fun v ↦ residualKernel.profStage1 v 1231) 1231 resNode1231 = true := by
  decide +kernel

/-- The packed pairings at the node `1232`. -/
def resNode1232 : ℕ := precomputed% 26775 0xc39c8918d9909891
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1232)
    (fun v ↦ residualKernel.profStage1 v 1232) 1232)

/-- At `β = 1232π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1232`. -/
theorem resNode1232_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1232)
      (fun v ↦ residualKernel.profStage1 v 1232) 1232 resNode1232 = true := by
  decide +kernel

/-- The packed pairings at the node `1233`. -/
def resNode1233 : ℕ := precomputed% 26775 0x7c7c4a5b6c39154b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1233)
    (fun v ↦ residualKernel.profStage1 v 1233) 1233)

/-- At `β = 1233π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1233`. -/
theorem resNode1233_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1233)
      (fun v ↦ residualKernel.profStage1 v 1233) 1233 resNode1233 = true := by
  decide +kernel

/-- The packed pairings at the node `1234`. -/
def resNode1234 : ℕ := precomputed% 26775 0x967f6b456d0f77df
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1234)
    (fun v ↦ residualKernel.profStage1 v 1234) 1234)

/-- At `β = 1234π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1234`. -/
theorem resNode1234_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1234)
      (fun v ↦ residualKernel.profStage1 v 1234) 1234 resNode1234 = true := by
  decide +kernel

/-- The packed pairings at the node `1235`. -/
def resNode1235 : ℕ := precomputed% 26775 0xa7a77b4429421d3e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1235)
    (fun v ↦ residualKernel.profStage1 v 1235) 1235)

/-- At `β = 1235π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1235`. -/
theorem resNode1235_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1235)
      (fun v ↦ residualKernel.profStage1 v 1235) 1235 resNode1235 = true := by
  decide +kernel

/-- The packed pairings at the node `1236`. -/
def resNode1236 : ℕ := precomputed% 26775 0x0ad2be2f7bad4f0f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1236)
    (fun v ↦ residualKernel.profStage1 v 1236) 1236)

/-- At `β = 1236π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1236`. -/
theorem resNode1236_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1236)
      (fun v ↦ residualKernel.profStage1 v 1236) 1236 resNode1236 = true := by
  decide +kernel

/-- The packed pairings at the node `1237`. -/
def resNode1237 : ℕ := precomputed% 26775 0x966d02411aa32091
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1237)
    (fun v ↦ residualKernel.profStage1 v 1237) 1237)

/-- At `β = 1237π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1237`. -/
theorem resNode1237_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1237)
      (fun v ↦ residualKernel.profStage1 v 1237) 1237 resNode1237 = true := by
  decide +kernel

/-- The packed pairings at the node `1238`. -/
def resNode1238 : ℕ := precomputed% 26775 0x74ddcdbbb3b5f24e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1238)
    (fun v ↦ residualKernel.profStage1 v 1238) 1238)

/-- At `β = 1238π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1238`. -/
theorem resNode1238_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1238)
      (fun v ↦ residualKernel.profStage1 v 1238) 1238 resNode1238 = true := by
  decide +kernel

/-- The packed pairings at the node `1239`. -/
def resNode1239 : ℕ := precomputed% 26775 0xc2f18088a169af20
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1239)
    (fun v ↦ residualKernel.profStage1 v 1239) 1239)

/-- At `β = 1239π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1239`. -/
theorem resNode1239_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1239)
      (fun v ↦ residualKernel.profStage1 v 1239) 1239 resNode1239 = true := by
  decide +kernel

/-- The packed pairings at the node `1240`. -/
def resNode1240 : ℕ := precomputed% 26775 0x7eba38eb6bcd9058
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1240)
    (fun v ↦ residualKernel.profStage1 v 1240) 1240)

/-- At `β = 1240π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1240`. -/
theorem resNode1240_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1240)
      (fun v ↦ residualKernel.profStage1 v 1240) 1240 resNode1240 = true := by
  decide +kernel

/-- The packed pairings at the node `1241`. -/
def resNode1241 : ℕ := precomputed% 26775 0xcc555c239fecaa0b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1241)
    (fun v ↦ residualKernel.profStage1 v 1241) 1241)

/-- At `β = 1241π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1241`. -/
theorem resNode1241_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1241)
      (fun v ↦ residualKernel.profStage1 v 1241) 1241 resNode1241 = true := by
  decide +kernel

/-- The packed pairings at the node `1242`. -/
def resNode1242 : ℕ := precomputed% 26775 0xdc39115b1e7b52f6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1242)
    (fun v ↦ residualKernel.profStage1 v 1242) 1242)

/-- At `β = 1242π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1242`. -/
theorem resNode1242_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1242)
      (fun v ↦ residualKernel.profStage1 v 1242) 1242 resNode1242 = true := by
  decide +kernel

/-- The packed pairings at the node `1243`. -/
def resNode1243 : ℕ := precomputed% 26775 0x3831b7de5d2dc0e0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1243)
    (fun v ↦ residualKernel.profStage1 v 1243) 1243)

/-- At `β = 1243π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1243`. -/
theorem resNode1243_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1243)
      (fun v ↦ residualKernel.profStage1 v 1243) 1243 resNode1243 = true := by
  decide +kernel

/-- The packed pairings at the node `1244`. -/
def resNode1244 : ℕ := precomputed% 26775 0xc14c1db72fbf84a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1244)
    (fun v ↦ residualKernel.profStage1 v 1244) 1244)

/-- At `β = 1244π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1244`. -/
theorem resNode1244_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1244)
      (fun v ↦ residualKernel.profStage1 v 1244) 1244 resNode1244 = true := by
  decide +kernel

/-- The packed pairings at the node `1245`. -/
def resNode1245 : ℕ := precomputed% 26775 0x353a77256955ef31
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1245)
    (fun v ↦ residualKernel.profStage1 v 1245) 1245)

/-- At `β = 1245π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1245`. -/
theorem resNode1245_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1245)
      (fun v ↦ residualKernel.profStage1 v 1245) 1245 resNode1245 = true := by
  decide +kernel

/-- The packed pairings at the node `1246`. -/
def resNode1246 : ℕ := precomputed% 26775 0xd450ded0a07e51ae
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1246)
    (fun v ↦ residualKernel.profStage1 v 1246) 1246)

/-- At `β = 1246π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1246`. -/
theorem resNode1246_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1246)
      (fun v ↦ residualKernel.profStage1 v 1246) 1246 resNode1246 = true := by
  decide +kernel

/-- The packed pairings at the node `1247`. -/
def resNode1247 : ℕ := precomputed% 26775 0xaa3f3789dd9d8d95
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1247)
    (fun v ↦ residualKernel.profStage1 v 1247) 1247)

/-- At `β = 1247π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1247`. -/
theorem resNode1247_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1247)
      (fun v ↦ residualKernel.profStage1 v 1247) 1247 resNode1247 = true := by
  decide +kernel

/-- The packed pairings at the node `1248`. -/
def resNode1248 : ℕ := precomputed% 26775 0x52f4f01567a2387c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1248)
    (fun v ↦ residualKernel.profStage1 v 1248) 1248)

/-- At `β = 1248π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1248`. -/
theorem resNode1248_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1248)
      (fun v ↦ residualKernel.profStage1 v 1248) 1248 resNode1248 = true := by
  decide +kernel

/-- The packed pairings at the node `1249`. -/
def resNode1249 : ℕ := precomputed% 26775 0xa65cb5d8fb33ad50
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1249)
    (fun v ↦ residualKernel.profStage1 v 1249) 1249)

/-- At `β = 1249π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1249`. -/
theorem resNode1249_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1249)
      (fun v ↦ residualKernel.profStage1 v 1249) 1249 resNode1249 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
