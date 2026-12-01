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
# The residual pairings at the nodes 200 to 224

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `200`. -/
def resNode200 : ℕ := precomputed% 26775 0x99e0fabd26cf331d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 200)
    (fun v ↦ residualKernel.profStage1 v 200) 200)

/-- At `β = 200π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode200`. -/
theorem resNode200_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 200)
      (fun v ↦ residualKernel.profStage1 v 200) 200 resNode200 = true := by
  decide +kernel

/-- The packed pairings at the node `201`. -/
def resNode201 : ℕ := precomputed% 26775 0x93c0584c1df23ac2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 201)
    (fun v ↦ residualKernel.profStage1 v 201) 201)

/-- At `β = 201π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode201`. -/
theorem resNode201_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 201)
      (fun v ↦ residualKernel.profStage1 v 201) 201 resNode201 = true := by
  decide +kernel

/-- The packed pairings at the node `202`. -/
def resNode202 : ℕ := precomputed% 26775 0xbff14bc43c3f5e3c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 202)
    (fun v ↦ residualKernel.profStage1 v 202) 202)

/-- At `β = 202π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode202`. -/
theorem resNode202_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 202)
      (fun v ↦ residualKernel.profStage1 v 202) 202 resNode202 = true := by
  decide +kernel

/-- The packed pairings at the node `203`. -/
def resNode203 : ℕ := precomputed% 26775 0xcb01f6466658cc5e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 203)
    (fun v ↦ residualKernel.profStage1 v 203) 203)

/-- At `β = 203π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode203`. -/
theorem resNode203_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 203)
      (fun v ↦ residualKernel.profStage1 v 203) 203 resNode203 = true := by
  decide +kernel

/-- The packed pairings at the node `204`. -/
def resNode204 : ℕ := precomputed% 26775 0x6cd30633f34bda02
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 204)
    (fun v ↦ residualKernel.profStage1 v 204) 204)

/-- At `β = 204π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode204`. -/
theorem resNode204_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 204)
      (fun v ↦ residualKernel.profStage1 v 204) 204 resNode204 = true := by
  decide +kernel

/-- The packed pairings at the node `205`. -/
def resNode205 : ℕ := precomputed% 26775 0xe5b5ac4e9caf8c7a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 205)
    (fun v ↦ residualKernel.profStage1 v 205) 205)

/-- At `β = 205π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode205`. -/
theorem resNode205_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 205)
      (fun v ↦ residualKernel.profStage1 v 205) 205 resNode205 = true := by
  decide +kernel

/-- The packed pairings at the node `206`. -/
def resNode206 : ℕ := precomputed% 26775 0x6d57ec0ff693d735
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 206)
    (fun v ↦ residualKernel.profStage1 v 206) 206)

/-- At `β = 206π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode206`. -/
theorem resNode206_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 206)
      (fun v ↦ residualKernel.profStage1 v 206) 206 resNode206 = true := by
  decide +kernel

/-- The packed pairings at the node `207`. -/
def resNode207 : ℕ := precomputed% 26775 0x2716780bab573760
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 207)
    (fun v ↦ residualKernel.profStage1 v 207) 207)

/-- At `β = 207π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode207`. -/
theorem resNode207_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 207)
      (fun v ↦ residualKernel.profStage1 v 207) 207 resNode207 = true := by
  decide +kernel

/-- The packed pairings at the node `208`. -/
def resNode208 : ℕ := precomputed% 26775 0x059ff0ce332eda88
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 208)
    (fun v ↦ residualKernel.profStage1 v 208) 208)

/-- At `β = 208π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode208`. -/
theorem resNode208_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 208)
      (fun v ↦ residualKernel.profStage1 v 208) 208 resNode208 = true := by
  decide +kernel

/-- The packed pairings at the node `209`. -/
def resNode209 : ℕ := precomputed% 26775 0x72eae1c9669bef4b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 209)
    (fun v ↦ residualKernel.profStage1 v 209) 209)

/-- At `β = 209π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode209`. -/
theorem resNode209_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 209)
      (fun v ↦ residualKernel.profStage1 v 209) 209 resNode209 = true := by
  decide +kernel

/-- The packed pairings at the node `210`. -/
def resNode210 : ℕ := precomputed% 26775 0xee0a73f5a98dccc7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 210)
    (fun v ↦ residualKernel.profStage1 v 210) 210)

/-- At `β = 210π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode210`. -/
theorem resNode210_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 210)
      (fun v ↦ residualKernel.profStage1 v 210) 210 resNode210 = true := by
  decide +kernel

/-- The packed pairings at the node `211`. -/
def resNode211 : ℕ := precomputed% 26775 0x65d35f109bf5c55e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 211)
    (fun v ↦ residualKernel.profStage1 v 211) 211)

/-- At `β = 211π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode211`. -/
theorem resNode211_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 211)
      (fun v ↦ residualKernel.profStage1 v 211) 211 resNode211 = true := by
  decide +kernel

/-- The packed pairings at the node `212`. -/
def resNode212 : ℕ := precomputed% 26775 0xe4dd5484a4da9887
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 212)
    (fun v ↦ residualKernel.profStage1 v 212) 212)

/-- At `β = 212π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode212`. -/
theorem resNode212_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 212)
      (fun v ↦ residualKernel.profStage1 v 212) 212 resNode212 = true := by
  decide +kernel

/-- The packed pairings at the node `213`. -/
def resNode213 : ℕ := precomputed% 26775 0xde1f2a16cd749e34
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 213)
    (fun v ↦ residualKernel.profStage1 v 213) 213)

/-- At `β = 213π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode213`. -/
theorem resNode213_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 213)
      (fun v ↦ residualKernel.profStage1 v 213) 213 resNode213 = true := by
  decide +kernel

/-- The packed pairings at the node `214`. -/
def resNode214 : ℕ := precomputed% 26775 0xf1d75c0fb117b2fc
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 214)
    (fun v ↦ residualKernel.profStage1 v 214) 214)

/-- At `β = 214π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode214`. -/
theorem resNode214_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 214)
      (fun v ↦ residualKernel.profStage1 v 214) 214 resNode214 = true := by
  decide +kernel

/-- The packed pairings at the node `215`. -/
def resNode215 : ℕ := precomputed% 26775 0x83a80d52517b975e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 215)
    (fun v ↦ residualKernel.profStage1 v 215) 215)

/-- At `β = 215π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode215`. -/
theorem resNode215_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 215)
      (fun v ↦ residualKernel.profStage1 v 215) 215 resNode215 = true := by
  decide +kernel

/-- The packed pairings at the node `216`. -/
def resNode216 : ℕ := precomputed% 26775 0xee751856ac56f346
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 216)
    (fun v ↦ residualKernel.profStage1 v 216) 216)

/-- At `β = 216π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode216`. -/
theorem resNode216_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 216)
      (fun v ↦ residualKernel.profStage1 v 216) 216 resNode216 = true := by
  decide +kernel

/-- The packed pairings at the node `217`. -/
def resNode217 : ℕ := precomputed% 26775 0xfacd6d543a75354a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 217)
    (fun v ↦ residualKernel.profStage1 v 217) 217)

/-- At `β = 217π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode217`. -/
theorem resNode217_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 217)
      (fun v ↦ residualKernel.profStage1 v 217) 217 resNode217 = true := by
  decide +kernel

/-- The packed pairings at the node `218`. -/
def resNode218 : ℕ := precomputed% 26775 0x4cca3f69dc8706bb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 218)
    (fun v ↦ residualKernel.profStage1 v 218) 218)

/-- At `β = 218π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode218`. -/
theorem resNode218_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 218)
      (fun v ↦ residualKernel.profStage1 v 218) 218 resNode218 = true := by
  decide +kernel

/-- The packed pairings at the node `219`. -/
def resNode219 : ℕ := precomputed% 26775 0xa6f159c0c0595829
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 219)
    (fun v ↦ residualKernel.profStage1 v 219) 219)

/-- At `β = 219π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode219`. -/
theorem resNode219_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 219)
      (fun v ↦ residualKernel.profStage1 v 219) 219 resNode219 = true := by
  decide +kernel

/-- The packed pairings at the node `220`. -/
def resNode220 : ℕ := precomputed% 26775 0xf042275e0639cbc1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 220)
    (fun v ↦ residualKernel.profStage1 v 220) 220)

/-- At `β = 220π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode220`. -/
theorem resNode220_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 220)
      (fun v ↦ residualKernel.profStage1 v 220) 220 resNode220 = true := by
  decide +kernel

/-- The packed pairings at the node `221`. -/
def resNode221 : ℕ := precomputed% 26775 0x2bb03dd10344d8c2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 221)
    (fun v ↦ residualKernel.profStage1 v 221) 221)

/-- At `β = 221π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode221`. -/
theorem resNode221_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 221)
      (fun v ↦ residualKernel.profStage1 v 221) 221 resNode221 = true := by
  decide +kernel

/-- The packed pairings at the node `222`. -/
def resNode222 : ℕ := precomputed% 26775 0xdda3b4ef94e8b101
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 222)
    (fun v ↦ residualKernel.profStage1 v 222) 222)

/-- At `β = 222π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode222`. -/
theorem resNode222_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 222)
      (fun v ↦ residualKernel.profStage1 v 222) 222 resNode222 = true := by
  decide +kernel

/-- The packed pairings at the node `223`. -/
def resNode223 : ℕ := precomputed% 26775 0xaa13a26af6e38bbd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 223)
    (fun v ↦ residualKernel.profStage1 v 223) 223)

/-- At `β = 223π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode223`. -/
theorem resNode223_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 223)
      (fun v ↦ residualKernel.profStage1 v 223) 223 resNode223 = true := by
  decide +kernel

/-- The packed pairings at the node `224`. -/
def resNode224 : ℕ := precomputed% 26775 0x73262260613cf6a3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 224)
    (fun v ↦ residualKernel.profStage1 v 224) 224)

/-- At `β = 224π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode224`. -/
theorem resNode224_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 224)
      (fun v ↦ residualKernel.profStage1 v 224) 224 resNode224 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
