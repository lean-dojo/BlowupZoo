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
# The residual pairings at the nodes 250 to 274

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `250`. -/
def resNode250 : ℕ := precomputed% 26775 0xe99dbd989dbdc47a
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 250)
    (fun v ↦ residualKernel.profStage1 v 250) 250)

/-- At `β = 250π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode250`. -/
theorem resNode250_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 250)
      (fun v ↦ residualKernel.profStage1 v 250) 250 resNode250 = true := by
  decide +kernel

/-- The packed pairings at the node `251`. -/
def resNode251 : ℕ := precomputed% 26775 0x48da94613982ba48
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 251)
    (fun v ↦ residualKernel.profStage1 v 251) 251)

/-- At `β = 251π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode251`. -/
theorem resNode251_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 251)
      (fun v ↦ residualKernel.profStage1 v 251) 251 resNode251 = true := by
  decide +kernel

/-- The packed pairings at the node `252`. -/
def resNode252 : ℕ := precomputed% 26775 0x5629da4a1b975ac2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 252)
    (fun v ↦ residualKernel.profStage1 v 252) 252)

/-- At `β = 252π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode252`. -/
theorem resNode252_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 252)
      (fun v ↦ residualKernel.profStage1 v 252) 252 resNode252 = true := by
  decide +kernel

/-- The packed pairings at the node `253`. -/
def resNode253 : ℕ := precomputed% 26775 0x68bcaf25361783c1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 253)
    (fun v ↦ residualKernel.profStage1 v 253) 253)

/-- At `β = 253π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode253`. -/
theorem resNode253_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 253)
      (fun v ↦ residualKernel.profStage1 v 253) 253 resNode253 = true := by
  decide +kernel

/-- The packed pairings at the node `254`. -/
def resNode254 : ℕ := precomputed% 26775 0x6b47016ef7221927
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 254)
    (fun v ↦ residualKernel.profStage1 v 254) 254)

/-- At `β = 254π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode254`. -/
theorem resNode254_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 254)
      (fun v ↦ residualKernel.profStage1 v 254) 254 resNode254 = true := by
  decide +kernel

/-- The packed pairings at the node `255`. -/
def resNode255 : ℕ := precomputed% 26775 0x075cc552612cb5aa
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 255)
    (fun v ↦ residualKernel.profStage1 v 255) 255)

/-- At `β = 255π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode255`. -/
theorem resNode255_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 255)
      (fun v ↦ residualKernel.profStage1 v 255) 255 resNode255 = true := by
  decide +kernel

/-- The packed pairings at the node `256`. -/
def resNode256 : ℕ := precomputed% 26775 0xeb9cf2ff4c4012f0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 256)
    (fun v ↦ residualKernel.profStage1 v 256) 256)

/-- At `β = 256π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode256`. -/
theorem resNode256_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 256)
      (fun v ↦ residualKernel.profStage1 v 256) 256 resNode256 = true := by
  decide +kernel

/-- The packed pairings at the node `257`. -/
def resNode257 : ℕ := precomputed% 26775 0x5f3b03b6fab1691c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 257)
    (fun v ↦ residualKernel.profStage1 v 257) 257)

/-- At `β = 257π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode257`. -/
theorem resNode257_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 257)
      (fun v ↦ residualKernel.profStage1 v 257) 257 resNode257 = true := by
  decide +kernel

/-- The packed pairings at the node `258`. -/
def resNode258 : ℕ := precomputed% 26775 0x718e0e6010bbcd9b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 258)
    (fun v ↦ residualKernel.profStage1 v 258) 258)

/-- At `β = 258π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode258`. -/
theorem resNode258_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 258)
      (fun v ↦ residualKernel.profStage1 v 258) 258 resNode258 = true := by
  decide +kernel

/-- The packed pairings at the node `259`. -/
def resNode259 : ℕ := precomputed% 26775 0x803e7ce19b3205e5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 259)
    (fun v ↦ residualKernel.profStage1 v 259) 259)

/-- At `β = 259π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode259`. -/
theorem resNode259_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 259)
      (fun v ↦ residualKernel.profStage1 v 259) 259 resNode259 = true := by
  decide +kernel

/-- The packed pairings at the node `260`. -/
def resNode260 : ℕ := precomputed% 26775 0x9ade3f802237fc6c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 260)
    (fun v ↦ residualKernel.profStage1 v 260) 260)

/-- At `β = 260π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode260`. -/
theorem resNode260_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 260)
      (fun v ↦ residualKernel.profStage1 v 260) 260 resNode260 = true := by
  decide +kernel

/-- The packed pairings at the node `261`. -/
def resNode261 : ℕ := precomputed% 26775 0x1e18c6f8ea43d72c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 261)
    (fun v ↦ residualKernel.profStage1 v 261) 261)

/-- At `β = 261π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode261`. -/
theorem resNode261_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 261)
      (fun v ↦ residualKernel.profStage1 v 261) 261 resNode261 = true := by
  decide +kernel

/-- The packed pairings at the node `262`. -/
def resNode262 : ℕ := precomputed% 26775 0x45cba0f9353451d7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 262)
    (fun v ↦ residualKernel.profStage1 v 262) 262)

/-- At `β = 262π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode262`. -/
theorem resNode262_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 262)
      (fun v ↦ residualKernel.profStage1 v 262) 262 resNode262 = true := by
  decide +kernel

/-- The packed pairings at the node `263`. -/
def resNode263 : ℕ := precomputed% 26775 0xa7b7ec535fd6e726
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 263)
    (fun v ↦ residualKernel.profStage1 v 263) 263)

/-- At `β = 263π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode263`. -/
theorem resNode263_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 263)
      (fun v ↦ residualKernel.profStage1 v 263) 263 resNode263 = true := by
  decide +kernel

/-- The packed pairings at the node `264`. -/
def resNode264 : ℕ := precomputed% 26775 0x33bfb22d39b311bf
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 264)
    (fun v ↦ residualKernel.profStage1 v 264) 264)

/-- At `β = 264π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode264`. -/
theorem resNode264_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 264)
      (fun v ↦ residualKernel.profStage1 v 264) 264 resNode264 = true := by
  decide +kernel

/-- The packed pairings at the node `265`. -/
def resNode265 : ℕ := precomputed% 26775 0x21cf0463db53e6a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 265)
    (fun v ↦ residualKernel.profStage1 v 265) 265)

/-- At `β = 265π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode265`. -/
theorem resNode265_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 265)
      (fun v ↦ residualKernel.profStage1 v 265) 265 resNode265 = true := by
  decide +kernel

/-- The packed pairings at the node `266`. -/
def resNode266 : ℕ := precomputed% 26775 0xa2872335d5c6d601
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 266)
    (fun v ↦ residualKernel.profStage1 v 266) 266)

/-- At `β = 266π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode266`. -/
theorem resNode266_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 266)
      (fun v ↦ residualKernel.profStage1 v 266) 266 resNode266 = true := by
  decide +kernel

/-- The packed pairings at the node `267`. -/
def resNode267 : ℕ := precomputed% 26775 0x78e9f7c5d6494f44
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 267)
    (fun v ↦ residualKernel.profStage1 v 267) 267)

/-- At `β = 267π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode267`. -/
theorem resNode267_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 267)
      (fun v ↦ residualKernel.profStage1 v 267) 267 resNode267 = true := by
  decide +kernel

/-- The packed pairings at the node `268`. -/
def resNode268 : ℕ := precomputed% 26775 0xcd3add3d338e3a96
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 268)
    (fun v ↦ residualKernel.profStage1 v 268) 268)

/-- At `β = 268π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode268`. -/
theorem resNode268_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 268)
      (fun v ↦ residualKernel.profStage1 v 268) 268 resNode268 = true := by
  decide +kernel

/-- The packed pairings at the node `269`. -/
def resNode269 : ℕ := precomputed% 26775 0x864dd5b2e21b012d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 269)
    (fun v ↦ residualKernel.profStage1 v 269) 269)

/-- At `β = 269π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode269`. -/
theorem resNode269_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 269)
      (fun v ↦ residualKernel.profStage1 v 269) 269 resNode269 = true := by
  decide +kernel

/-- The packed pairings at the node `270`. -/
def resNode270 : ℕ := precomputed% 26775 0xfcb953ce8455f36f
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 270)
    (fun v ↦ residualKernel.profStage1 v 270) 270)

/-- At `β = 270π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode270`. -/
theorem resNode270_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 270)
      (fun v ↦ residualKernel.profStage1 v 270) 270 resNode270 = true := by
  decide +kernel

/-- The packed pairings at the node `271`. -/
def resNode271 : ℕ := precomputed% 26775 0x91f9363f75d14248
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 271)
    (fun v ↦ residualKernel.profStage1 v 271) 271)

/-- At `β = 271π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode271`. -/
theorem resNode271_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 271)
      (fun v ↦ residualKernel.profStage1 v 271) 271 resNode271 = true := by
  decide +kernel

/-- The packed pairings at the node `272`. -/
def resNode272 : ℕ := precomputed% 26775 0x3aa18da8fa6072a5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 272)
    (fun v ↦ residualKernel.profStage1 v 272) 272)

/-- At `β = 272π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode272`. -/
theorem resNode272_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 272)
      (fun v ↦ residualKernel.profStage1 v 272) 272 resNode272 = true := by
  decide +kernel

/-- The packed pairings at the node `273`. -/
def resNode273 : ℕ := precomputed% 26775 0x1c6e75100ce23e05
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 273)
    (fun v ↦ residualKernel.profStage1 v 273) 273)

/-- At `β = 273π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode273`. -/
theorem resNode273_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 273)
      (fun v ↦ residualKernel.profStage1 v 273) 273 resNode273 = true := by
  decide +kernel

/-- The packed pairings at the node `274`. -/
def resNode274 : ℕ := precomputed% 26775 0x8db68fc57a58ad1e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 274)
    (fun v ↦ residualKernel.profStage1 v 274) 274)

/-- At `β = 274π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode274`. -/
theorem resNode274_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 274)
      (fun v ↦ residualKernel.profStage1 v 274) 274 resNode274 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
