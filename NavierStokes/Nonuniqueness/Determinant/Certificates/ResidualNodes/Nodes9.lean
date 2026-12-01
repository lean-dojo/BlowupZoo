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
# The residual pairings at the nodes 225 to 249

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `225`. -/
def resNode225 : ℕ := precomputed% 26775 0xa7589eaca20e73c0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 225)
    (fun v ↦ residualKernel.profStage1 v 225) 225)

/-- At `β = 225π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode225`. -/
theorem resNode225_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 225)
      (fun v ↦ residualKernel.profStage1 v 225) 225 resNode225 = true := by
  decide +kernel

/-- The packed pairings at the node `226`. -/
def resNode226 : ℕ := precomputed% 26775 0x0a99169cf328053e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 226)
    (fun v ↦ residualKernel.profStage1 v 226) 226)

/-- At `β = 226π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode226`. -/
theorem resNode226_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 226)
      (fun v ↦ residualKernel.profStage1 v 226) 226 resNode226 = true := by
  decide +kernel

/-- The packed pairings at the node `227`. -/
def resNode227 : ℕ := precomputed% 26775 0xb14259536369abd4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 227)
    (fun v ↦ residualKernel.profStage1 v 227) 227)

/-- At `β = 227π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode227`. -/
theorem resNode227_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 227)
      (fun v ↦ residualKernel.profStage1 v 227) 227 resNode227 = true := by
  decide +kernel

/-- The packed pairings at the node `228`. -/
def resNode228 : ℕ := precomputed% 26775 0xdb1b4952b43b51a8
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 228)
    (fun v ↦ residualKernel.profStage1 v 228) 228)

/-- At `β = 228π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode228`. -/
theorem resNode228_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 228)
      (fun v ↦ residualKernel.profStage1 v 228) 228 resNode228 = true := by
  decide +kernel

/-- The packed pairings at the node `229`. -/
def resNode229 : ℕ := precomputed% 26775 0x2cdf7c3876a3034c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 229)
    (fun v ↦ residualKernel.profStage1 v 229) 229)

/-- At `β = 229π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode229`. -/
theorem resNode229_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 229)
      (fun v ↦ residualKernel.profStage1 v 229) 229 resNode229 = true := by
  decide +kernel

/-- The packed pairings at the node `230`. -/
def resNode230 : ℕ := precomputed% 26775 0x7709eaaee3d0517d
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 230)
    (fun v ↦ residualKernel.profStage1 v 230) 230)

/-- At `β = 230π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode230`. -/
theorem resNode230_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 230)
      (fun v ↦ residualKernel.profStage1 v 230) 230 resNode230 = true := by
  decide +kernel

/-- The packed pairings at the node `231`. -/
def resNode231 : ℕ := precomputed% 26775 0x40a6348f4ce726c3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 231)
    (fun v ↦ residualKernel.profStage1 v 231) 231)

/-- At `β = 231π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode231`. -/
theorem resNode231_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 231)
      (fun v ↦ residualKernel.profStage1 v 231) 231 resNode231 = true := by
  decide +kernel

/-- The packed pairings at the node `232`. -/
def resNode232 : ℕ := precomputed% 26775 0x2ee0be18b246ca66
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 232)
    (fun v ↦ residualKernel.profStage1 v 232) 232)

/-- At `β = 232π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode232`. -/
theorem resNode232_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 232)
      (fun v ↦ residualKernel.profStage1 v 232) 232 resNode232 = true := by
  decide +kernel

/-- The packed pairings at the node `233`. -/
def resNode233 : ℕ := precomputed% 26775 0xd4b4f50e1daf0eba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 233)
    (fun v ↦ residualKernel.profStage1 v 233) 233)

/-- At `β = 233π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode233`. -/
theorem resNode233_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 233)
      (fun v ↦ residualKernel.profStage1 v 233) 233 resNode233 = true := by
  decide +kernel

/-- The packed pairings at the node `234`. -/
def resNode234 : ℕ := precomputed% 26775 0x3c6a47769ea152f7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 234)
    (fun v ↦ residualKernel.profStage1 v 234) 234)

/-- At `β = 234π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode234`. -/
theorem resNode234_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 234)
      (fun v ↦ residualKernel.profStage1 v 234) 234 resNode234 = true := by
  decide +kernel

/-- The packed pairings at the node `235`. -/
def resNode235 : ℕ := precomputed% 26775 0xfd5b285cb845cdba
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 235)
    (fun v ↦ residualKernel.profStage1 v 235) 235)

/-- At `β = 235π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode235`. -/
theorem resNode235_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 235)
      (fun v ↦ residualKernel.profStage1 v 235) 235 resNode235 = true := by
  decide +kernel

/-- The packed pairings at the node `236`. -/
def resNode236 : ℕ := precomputed% 26775 0xc7233481303c602c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 236)
    (fun v ↦ residualKernel.profStage1 v 236) 236)

/-- At `β = 236π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode236`. -/
theorem resNode236_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 236)
      (fun v ↦ residualKernel.profStage1 v 236) 236 resNode236 = true := by
  decide +kernel

/-- The packed pairings at the node `237`. -/
def resNode237 : ℕ := precomputed% 26775 0x3974d8840ce3bf03
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 237)
    (fun v ↦ residualKernel.profStage1 v 237) 237)

/-- At `β = 237π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode237`. -/
theorem resNode237_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 237)
      (fun v ↦ residualKernel.profStage1 v 237) 237 resNode237 = true := by
  decide +kernel

/-- The packed pairings at the node `238`. -/
def resNode238 : ℕ := precomputed% 26775 0xc5247e675b7f30ac
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 238)
    (fun v ↦ residualKernel.profStage1 v 238) 238)

/-- At `β = 238π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode238`. -/
theorem resNode238_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 238)
      (fun v ↦ residualKernel.profStage1 v 238) 238 resNode238 = true := by
  decide +kernel

/-- The packed pairings at the node `239`. -/
def resNode239 : ℕ := precomputed% 26775 0xc796661bee38d109
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 239)
    (fun v ↦ residualKernel.profStage1 v 239) 239)

/-- At `β = 239π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode239`. -/
theorem resNode239_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 239)
      (fun v ↦ residualKernel.profStage1 v 239) 239 resNode239 = true := by
  decide +kernel

/-- The packed pairings at the node `240`. -/
def resNode240 : ℕ := precomputed% 26775 0xafebf6f391a5c089
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 240)
    (fun v ↦ residualKernel.profStage1 v 240) 240)

/-- At `β = 240π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode240`. -/
theorem resNode240_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 240)
      (fun v ↦ residualKernel.profStage1 v 240) 240 resNode240 = true := by
  decide +kernel

/-- The packed pairings at the node `241`. -/
def resNode241 : ℕ := precomputed% 26775 0x5e5a532223398c1c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 241)
    (fun v ↦ residualKernel.profStage1 v 241) 241)

/-- At `β = 241π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode241`. -/
theorem resNode241_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 241)
      (fun v ↦ residualKernel.profStage1 v 241) 241 resNode241 = true := by
  decide +kernel

/-- The packed pairings at the node `242`. -/
def resNode242 : ℕ := precomputed% 26775 0x55aeb0527371ca81
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 242)
    (fun v ↦ residualKernel.profStage1 v 242) 242)

/-- At `β = 242π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode242`. -/
theorem resNode242_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 242)
      (fun v ↦ residualKernel.profStage1 v 242) 242 resNode242 = true := by
  decide +kernel

/-- The packed pairings at the node `243`. -/
def resNode243 : ℕ := precomputed% 26775 0x07f586575a942681
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 243)
    (fun v ↦ residualKernel.profStage1 v 243) 243)

/-- At `β = 243π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode243`. -/
theorem resNode243_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 243)
      (fun v ↦ residualKernel.profStage1 v 243) 243 resNode243 = true := by
  decide +kernel

/-- The packed pairings at the node `244`. -/
def resNode244 : ℕ := precomputed% 26775 0x86d90c88d47400ea
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 244)
    (fun v ↦ residualKernel.profStage1 v 244) 244)

/-- At `β = 244π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode244`. -/
theorem resNode244_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 244)
      (fun v ↦ residualKernel.profStage1 v 244) 244 resNode244 = true := by
  decide +kernel

/-- The packed pairings at the node `245`. -/
def resNode245 : ℕ := precomputed% 26775 0xd3007867687653da
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 245)
    (fun v ↦ residualKernel.profStage1 v 245) 245)

/-- At `β = 245π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode245`. -/
theorem resNode245_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 245)
      (fun v ↦ residualKernel.profStage1 v 245) 245 resNode245 = true := by
  decide +kernel

/-- The packed pairings at the node `246`. -/
def resNode246 : ℕ := precomputed% 26775 0x74e479aac50c1bd7
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 246)
    (fun v ↦ residualKernel.profStage1 v 246) 246)

/-- At `β = 246π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode246`. -/
theorem resNode246_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 246)
      (fun v ↦ residualKernel.profStage1 v 246) 246 resNode246 = true := by
  decide +kernel

/-- The packed pairings at the node `247`. -/
def resNode247 : ℕ := precomputed% 26775 0xf04fa824da91ef49
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 247)
    (fun v ↦ residualKernel.profStage1 v 247) 247)

/-- At `β = 247π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode247`. -/
theorem resNode247_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 247)
      (fun v ↦ residualKernel.profStage1 v 247) 247 resNode247 = true := by
  decide +kernel

/-- The packed pairings at the node `248`. -/
def resNode248 : ℕ := precomputed% 26775 0xc0e215d4ff41dcd4
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 248)
    (fun v ↦ residualKernel.profStage1 v 248) 248)

/-- At `β = 248π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode248`. -/
theorem resNode248_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 248)
      (fun v ↦ residualKernel.profStage1 v 248) 248 resNode248 = true := by
  decide +kernel

/-- The packed pairings at the node `249`. -/
def resNode249 : ℕ := precomputed% 26775 0x5125f618dc3658db
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 249)
    (fun v ↦ residualKernel.profStage1 v 249) 249)

/-- At `β = 249π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode249`. -/
theorem resNode249_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 249)
      (fun v ↦ residualKernel.profStage1 v 249) 249 resNode249 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
