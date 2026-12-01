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
# The residual pairings at the nodes 1300 to 1324

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1300`. -/
def resNode1300 : ℕ := precomputed% 26775 0x280d77154f8a9cd5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1300)
    (fun v ↦ residualKernel.profStage1 v 1300) 1300)

/-- At `β = 1300π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1300`. -/
theorem resNode1300_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1300)
      (fun v ↦ residualKernel.profStage1 v 1300) 1300 resNode1300 = true := by
  decide +kernel

/-- The packed pairings at the node `1301`. -/
def resNode1301 : ℕ := precomputed% 26775 0xaf92b661f111ce7b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1301)
    (fun v ↦ residualKernel.profStage1 v 1301) 1301)

/-- At `β = 1301π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1301`. -/
theorem resNode1301_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1301)
      (fun v ↦ residualKernel.profStage1 v 1301) 1301 resNode1301 = true := by
  decide +kernel

/-- The packed pairings at the node `1302`. -/
def resNode1302 : ℕ := precomputed% 26775 0xe18572c77987dff1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1302)
    (fun v ↦ residualKernel.profStage1 v 1302) 1302)

/-- At `β = 1302π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1302`. -/
theorem resNode1302_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1302)
      (fun v ↦ residualKernel.profStage1 v 1302) 1302 resNode1302 = true := by
  decide +kernel

/-- The packed pairings at the node `1303`. -/
def resNode1303 : ℕ := precomputed% 26775 0x6d5820eb53166c92
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1303)
    (fun v ↦ residualKernel.profStage1 v 1303) 1303)

/-- At `β = 1303π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1303`. -/
theorem resNode1303_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1303)
      (fun v ↦ residualKernel.profStage1 v 1303) 1303 resNode1303 = true := by
  decide +kernel

/-- The packed pairings at the node `1304`. -/
def resNode1304 : ℕ := precomputed% 26775 0x53be63b5ca9594e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1304)
    (fun v ↦ residualKernel.profStage1 v 1304) 1304)

/-- At `β = 1304π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1304`. -/
theorem resNode1304_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1304)
      (fun v ↦ residualKernel.profStage1 v 1304) 1304 resNode1304 = true := by
  decide +kernel

/-- The packed pairings at the node `1305`. -/
def resNode1305 : ℕ := precomputed% 26775 0xcf920aed9a0e5003
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1305)
    (fun v ↦ residualKernel.profStage1 v 1305) 1305)

/-- At `β = 1305π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1305`. -/
theorem resNode1305_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1305)
      (fun v ↦ residualKernel.profStage1 v 1305) 1305 resNode1305 = true := by
  decide +kernel

/-- The packed pairings at the node `1306`. -/
def resNode1306 : ℕ := precomputed% 26775 0xf7d00ade8ce8778a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1306)
    (fun v ↦ residualKernel.profStage1 v 1306) 1306)

/-- At `β = 1306π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1306`. -/
theorem resNode1306_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1306)
      (fun v ↦ residualKernel.profStage1 v 1306) 1306 resNode1306 = true := by
  decide +kernel

/-- The packed pairings at the node `1307`. -/
def resNode1307 : ℕ := precomputed% 26775 0x6e407ad4194c3d0f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1307)
    (fun v ↦ residualKernel.profStage1 v 1307) 1307)

/-- At `β = 1307π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1307`. -/
theorem resNode1307_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1307)
      (fun v ↦ residualKernel.profStage1 v 1307) 1307 resNode1307 = true := by
  decide +kernel

/-- The packed pairings at the node `1308`. -/
def resNode1308 : ℕ := precomputed% 26775 0x5ba880be1746f4e7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1308)
    (fun v ↦ residualKernel.profStage1 v 1308) 1308)

/-- At `β = 1308π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1308`. -/
theorem resNode1308_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1308)
      (fun v ↦ residualKernel.profStage1 v 1308) 1308 resNode1308 = true := by
  decide +kernel

/-- The packed pairings at the node `1309`. -/
def resNode1309 : ℕ := precomputed% 26775 0xdb456af8af7a961e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1309)
    (fun v ↦ residualKernel.profStage1 v 1309) 1309)

/-- At `β = 1309π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1309`. -/
theorem resNode1309_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1309)
      (fun v ↦ residualKernel.profStage1 v 1309) 1309 resNode1309 = true := by
  decide +kernel

/-- The packed pairings at the node `1310`. -/
def resNode1310 : ℕ := precomputed% 26775 0x3eab7766e2eae41a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1310)
    (fun v ↦ residualKernel.profStage1 v 1310) 1310)

/-- At `β = 1310π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1310`. -/
theorem resNode1310_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1310)
      (fun v ↦ residualKernel.profStage1 v 1310) 1310 resNode1310 = true := by
  decide +kernel

/-- The packed pairings at the node `1311`. -/
def resNode1311 : ℕ := precomputed% 26775 0x87711eefd2e38513
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1311)
    (fun v ↦ residualKernel.profStage1 v 1311) 1311)

/-- At `β = 1311π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1311`. -/
theorem resNode1311_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1311)
      (fun v ↦ residualKernel.profStage1 v 1311) 1311 resNode1311 = true := by
  decide +kernel

/-- The packed pairings at the node `1312`. -/
def resNode1312 : ℕ := precomputed% 26775 0x3f51d66269a6f32b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1312)
    (fun v ↦ residualKernel.profStage1 v 1312) 1312)

/-- At `β = 1312π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1312`. -/
theorem resNode1312_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1312)
      (fun v ↦ residualKernel.profStage1 v 1312) 1312 resNode1312 = true := by
  decide +kernel

/-- The packed pairings at the node `1313`. -/
def resNode1313 : ℕ := precomputed% 26775 0xc9909814f63cadca
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1313)
    (fun v ↦ residualKernel.profStage1 v 1313) 1313)

/-- At `β = 1313π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1313`. -/
theorem resNode1313_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1313)
      (fun v ↦ residualKernel.profStage1 v 1313) 1313 resNode1313 = true := by
  decide +kernel

/-- The packed pairings at the node `1314`. -/
def resNode1314 : ℕ := precomputed% 26775 0xffebf05b5ee67320
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1314)
    (fun v ↦ residualKernel.profStage1 v 1314) 1314)

/-- At `β = 1314π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1314`. -/
theorem resNode1314_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1314)
      (fun v ↦ residualKernel.profStage1 v 1314) 1314 resNode1314 = true := by
  decide +kernel

/-- The packed pairings at the node `1315`. -/
def resNode1315 : ℕ := precomputed% 26775 0x5f0866f179a82709
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1315)
    (fun v ↦ residualKernel.profStage1 v 1315) 1315)

/-- At `β = 1315π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1315`. -/
theorem resNode1315_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1315)
      (fun v ↦ residualKernel.profStage1 v 1315) 1315 resNode1315 = true := by
  decide +kernel

/-- The packed pairings at the node `1316`. -/
def resNode1316 : ℕ := precomputed% 26775 0x2fdb701dfc096447
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1316)
    (fun v ↦ residualKernel.profStage1 v 1316) 1316)

/-- At `β = 1316π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1316`. -/
theorem resNode1316_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1316)
      (fun v ↦ residualKernel.profStage1 v 1316) 1316 resNode1316 = true := by
  decide +kernel

/-- The packed pairings at the node `1317`. -/
def resNode1317 : ℕ := precomputed% 26775 0x1fe62038fc923bb0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1317)
    (fun v ↦ residualKernel.profStage1 v 1317) 1317)

/-- At `β = 1317π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1317`. -/
theorem resNode1317_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1317)
      (fun v ↦ residualKernel.profStage1 v 1317) 1317 resNode1317 = true := by
  decide +kernel

/-- The packed pairings at the node `1318`. -/
def resNode1318 : ℕ := precomputed% 26775 0x15a2cc05b7298f50
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1318)
    (fun v ↦ residualKernel.profStage1 v 1318) 1318)

/-- At `β = 1318π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1318`. -/
theorem resNode1318_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1318)
      (fun v ↦ residualKernel.profStage1 v 1318) 1318 resNode1318 = true := by
  decide +kernel

/-- The packed pairings at the node `1319`. -/
def resNode1319 : ℕ := precomputed% 26775 0x82dfb5b252cd2e9e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1319)
    (fun v ↦ residualKernel.profStage1 v 1319) 1319)

/-- At `β = 1319π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1319`. -/
theorem resNode1319_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1319)
      (fun v ↦ residualKernel.profStage1 v 1319) 1319 resNode1319 = true := by
  decide +kernel

/-- The packed pairings at the node `1320`. -/
def resNode1320 : ℕ := precomputed% 26775 0x512acdce2f0b7ba4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1320)
    (fun v ↦ residualKernel.profStage1 v 1320) 1320)

/-- At `β = 1320π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1320`. -/
theorem resNode1320_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1320)
      (fun v ↦ residualKernel.profStage1 v 1320) 1320 resNode1320 = true := by
  decide +kernel

/-- The packed pairings at the node `1321`. -/
def resNode1321 : ℕ := precomputed% 26775 0x205db1f1c862eff6
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1321)
    (fun v ↦ residualKernel.profStage1 v 1321) 1321)

/-- At `β = 1321π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1321`. -/
theorem resNode1321_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1321)
      (fun v ↦ residualKernel.profStage1 v 1321) 1321 resNode1321 = true := by
  decide +kernel

/-- The packed pairings at the node `1322`. -/
def resNode1322 : ℕ := precomputed% 26775 0xe8c16500793a6bad
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1322)
    (fun v ↦ residualKernel.profStage1 v 1322) 1322)

/-- At `β = 1322π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1322`. -/
theorem resNode1322_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1322)
      (fun v ↦ residualKernel.profStage1 v 1322) 1322 resNode1322 = true := by
  decide +kernel

/-- The packed pairings at the node `1323`. -/
def resNode1323 : ℕ := precomputed% 26775 0x332ee5fbb89a8af7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1323)
    (fun v ↦ residualKernel.profStage1 v 1323) 1323)

/-- At `β = 1323π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1323`. -/
theorem resNode1323_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1323)
      (fun v ↦ residualKernel.profStage1 v 1323) 1323 resNode1323 = true := by
  decide +kernel

/-- The packed pairings at the node `1324`. -/
def resNode1324 : ℕ := precomputed% 26775 0xe223dccb1c62bf22
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1324)
    (fun v ↦ residualKernel.profStage1 v 1324) 1324)

/-- At `β = 1324π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1324`. -/
theorem resNode1324_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1324)
      (fun v ↦ residualKernel.profStage1 v 1324) 1324 resNode1324 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
