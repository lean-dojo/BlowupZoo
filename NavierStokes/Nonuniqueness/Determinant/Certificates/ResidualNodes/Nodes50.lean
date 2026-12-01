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
# The residual pairings at the nodes 1250 to 1274

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `1250`. -/
def resNode1250 : ℕ := precomputed% 26775 0xbb8422611987b7d8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1250)
    (fun v ↦ residualKernel.profStage1 v 1250) 1250)

/-- At `β = 1250π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1250`. -/
theorem resNode1250_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1250)
      (fun v ↦ residualKernel.profStage1 v 1250) 1250 resNode1250 = true := by
  decide +kernel

/-- The packed pairings at the node `1251`. -/
def resNode1251 : ℕ := precomputed% 26775 0x6293fdb710d8bb37
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1251)
    (fun v ↦ residualKernel.profStage1 v 1251) 1251)

/-- At `β = 1251π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1251`. -/
theorem resNode1251_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1251)
      (fun v ↦ residualKernel.profStage1 v 1251) 1251 resNode1251 = true := by
  decide +kernel

/-- The packed pairings at the node `1252`. -/
def resNode1252 : ℕ := precomputed% 26775 0x0cf4c82e6297dd26
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1252)
    (fun v ↦ residualKernel.profStage1 v 1252) 1252)

/-- At `β = 1252π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1252`. -/
theorem resNode1252_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1252)
      (fun v ↦ residualKernel.profStage1 v 1252) 1252 resNode1252 = true := by
  decide +kernel

/-- The packed pairings at the node `1253`. -/
def resNode1253 : ℕ := precomputed% 26775 0x5dbac80ae18049a0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1253)
    (fun v ↦ residualKernel.profStage1 v 1253) 1253)

/-- At `β = 1253π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1253`. -/
theorem resNode1253_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1253)
      (fun v ↦ residualKernel.profStage1 v 1253) 1253 resNode1253 = true := by
  decide +kernel

/-- The packed pairings at the node `1254`. -/
def resNode1254 : ℕ := precomputed% 26775 0x5de6f57e5c4488c2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1254)
    (fun v ↦ residualKernel.profStage1 v 1254) 1254)

/-- At `β = 1254π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1254`. -/
theorem resNode1254_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1254)
      (fun v ↦ residualKernel.profStage1 v 1254) 1254 resNode1254 = true := by
  decide +kernel

/-- The packed pairings at the node `1255`. -/
def resNode1255 : ℕ := precomputed% 26775 0xa4addcd9f39b20a9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1255)
    (fun v ↦ residualKernel.profStage1 v 1255) 1255)

/-- At `β = 1255π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1255`. -/
theorem resNode1255_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1255)
      (fun v ↦ residualKernel.profStage1 v 1255) 1255 resNode1255 = true := by
  decide +kernel

/-- The packed pairings at the node `1256`. -/
def resNode1256 : ℕ := precomputed% 26775 0xa12a091757e974ff
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1256)
    (fun v ↦ residualKernel.profStage1 v 1256) 1256)

/-- At `β = 1256π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1256`. -/
theorem resNode1256_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1256)
      (fun v ↦ residualKernel.profStage1 v 1256) 1256 resNode1256 = true := by
  decide +kernel

/-- The packed pairings at the node `1257`. -/
def resNode1257 : ℕ := precomputed% 26775 0xb2880870525389c9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1257)
    (fun v ↦ residualKernel.profStage1 v 1257) 1257)

/-- At `β = 1257π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1257`. -/
theorem resNode1257_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1257)
      (fun v ↦ residualKernel.profStage1 v 1257) 1257 resNode1257 = true := by
  decide +kernel

/-- The packed pairings at the node `1258`. -/
def resNode1258 : ℕ := precomputed% 26775 0xefd18f994480111e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1258)
    (fun v ↦ residualKernel.profStage1 v 1258) 1258)

/-- At `β = 1258π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1258`. -/
theorem resNode1258_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1258)
      (fun v ↦ residualKernel.profStage1 v 1258) 1258 resNode1258 = true := by
  decide +kernel

/-- The packed pairings at the node `1259`. -/
def resNode1259 : ℕ := precomputed% 26775 0x6f7eae74af87973b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1259)
    (fun v ↦ residualKernel.profStage1 v 1259) 1259)

/-- At `β = 1259π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1259`. -/
theorem resNode1259_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1259)
      (fun v ↦ residualKernel.profStage1 v 1259) 1259 resNode1259 = true := by
  decide +kernel

/-- The packed pairings at the node `1260`. -/
def resNode1260 : ℕ := precomputed% 26775 0xb8d7f090fdf9041c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1260)
    (fun v ↦ residualKernel.profStage1 v 1260) 1260)

/-- At `β = 1260π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1260`. -/
theorem resNode1260_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1260)
      (fun v ↦ residualKernel.profStage1 v 1260) 1260 resNode1260 = true := by
  decide +kernel

/-- The packed pairings at the node `1261`. -/
def resNode1261 : ℕ := precomputed% 26775 0xada28f9d3dad6beb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1261)
    (fun v ↦ residualKernel.profStage1 v 1261) 1261)

/-- At `β = 1261π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1261`. -/
theorem resNode1261_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1261)
      (fun v ↦ residualKernel.profStage1 v 1261) 1261 resNode1261 = true := by
  decide +kernel

/-- The packed pairings at the node `1262`. -/
def resNode1262 : ℕ := precomputed% 26775 0x1096ad6d7933b8f2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1262)
    (fun v ↦ residualKernel.profStage1 v 1262) 1262)

/-- At `β = 1262π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1262`. -/
theorem resNode1262_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1262)
      (fun v ↦ residualKernel.profStage1 v 1262) 1262 resNode1262 = true := by
  decide +kernel

/-- The packed pairings at the node `1263`. -/
def resNode1263 : ℕ := precomputed% 26775 0x2da354be1435c1ce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1263)
    (fun v ↦ residualKernel.profStage1 v 1263) 1263)

/-- At `β = 1263π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1263`. -/
theorem resNode1263_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1263)
      (fun v ↦ residualKernel.profStage1 v 1263) 1263 resNode1263 = true := by
  decide +kernel

/-- The packed pairings at the node `1264`. -/
def resNode1264 : ℕ := precomputed% 26775 0x433f668b90e01111
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1264)
    (fun v ↦ residualKernel.profStage1 v 1264) 1264)

/-- At `β = 1264π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1264`. -/
theorem resNode1264_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1264)
      (fun v ↦ residualKernel.profStage1 v 1264) 1264 resNode1264 = true := by
  decide +kernel

/-- The packed pairings at the node `1265`. -/
def resNode1265 : ℕ := precomputed% 26775 0x0d62220f994db425
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1265)
    (fun v ↦ residualKernel.profStage1 v 1265) 1265)

/-- At `β = 1265π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1265`. -/
theorem resNode1265_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1265)
      (fun v ↦ residualKernel.profStage1 v 1265) 1265 resNode1265 = true := by
  decide +kernel

/-- The packed pairings at the node `1266`. -/
def resNode1266 : ℕ := precomputed% 26775 0x598f9e1425bace66
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1266)
    (fun v ↦ residualKernel.profStage1 v 1266) 1266)

/-- At `β = 1266π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1266`. -/
theorem resNode1266_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1266)
      (fun v ↦ residualKernel.profStage1 v 1266) 1266 resNode1266 = true := by
  decide +kernel

/-- The packed pairings at the node `1267`. -/
def resNode1267 : ℕ := precomputed% 26775 0x1534f50f04c9b4ba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1267)
    (fun v ↦ residualKernel.profStage1 v 1267) 1267)

/-- At `β = 1267π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1267`. -/
theorem resNode1267_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1267)
      (fun v ↦ residualKernel.profStage1 v 1267) 1267 resNode1267 = true := by
  decide +kernel

/-- The packed pairings at the node `1268`. -/
def resNode1268 : ℕ := precomputed% 26775 0xdb62e26ba1612ceb
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1268)
    (fun v ↦ residualKernel.profStage1 v 1268) 1268)

/-- At `β = 1268π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1268`. -/
theorem resNode1268_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1268)
      (fun v ↦ residualKernel.profStage1 v 1268) 1268 resNode1268 = true := by
  decide +kernel

/-- The packed pairings at the node `1269`. -/
def resNode1269 : ℕ := precomputed% 26775 0x884a787f1a724764
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1269)
    (fun v ↦ residualKernel.profStage1 v 1269) 1269)

/-- At `β = 1269π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1269`. -/
theorem resNode1269_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1269)
      (fun v ↦ residualKernel.profStage1 v 1269) 1269 resNode1269 = true := by
  decide +kernel

/-- The packed pairings at the node `1270`. -/
def resNode1270 : ℕ := precomputed% 26775 0xff68a1f630b74ffd
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1270)
    (fun v ↦ residualKernel.profStage1 v 1270) 1270)

/-- At `β = 1270π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1270`. -/
theorem resNode1270_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1270)
      (fun v ↦ residualKernel.profStage1 v 1270) 1270 resNode1270 = true := by
  decide +kernel

/-- The packed pairings at the node `1271`. -/
def resNode1271 : ℕ := precomputed% 26775 0x47d304d5492c9277
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1271)
    (fun v ↦ residualKernel.profStage1 v 1271) 1271)

/-- At `β = 1271π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1271`. -/
theorem resNode1271_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1271)
      (fun v ↦ residualKernel.profStage1 v 1271) 1271 resNode1271 = true := by
  decide +kernel

/-- The packed pairings at the node `1272`. -/
def resNode1272 : ℕ := precomputed% 26775 0xf8038ce37ee36832
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1272)
    (fun v ↦ residualKernel.profStage1 v 1272) 1272)

/-- At `β = 1272π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1272`. -/
theorem resNode1272_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1272)
      (fun v ↦ residualKernel.profStage1 v 1272) 1272 resNode1272 = true := by
  decide +kernel

/-- The packed pairings at the node `1273`. -/
def resNode1273 : ℕ := precomputed% 26775 0x42e3ae582d2bc91e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1273)
    (fun v ↦ residualKernel.profStage1 v 1273) 1273)

/-- At `β = 1273π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1273`. -/
theorem resNode1273_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1273)
      (fun v ↦ residualKernel.profStage1 v 1273) 1273 resNode1273 = true := by
  decide +kernel

/-- The packed pairings at the node `1274`. -/
def resNode1274 : ℕ := precomputed% 26775 0x5c411962a2eb1687
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 1274)
    (fun v ↦ residualKernel.profStage1 v 1274) 1274)

/-- At `β = 1274π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode1274`. -/
theorem resNode1274_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 1274)
      (fun v ↦ residualKernel.profStage1 v 1274) 1274 resNode1274 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
