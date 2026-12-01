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
# The residual pairings at the nodes 300 to 324

For every node `j` of this range, `resNode j` stores the packed pairings of the 25 stored odd fields
at `β = jπ/3612` (computed beforehand by the compiled code of `nodePack` and read from its data file
by `precomputed%`), and the kernel checks `nodeCheck` with it: the bounds of the node constants, the
guards of the series and of the rounded residual rows, and the packed pairings equal to the stored
value. Written by `Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

/-- The packed pairings at the node `300`. -/
def resNode300 : ℕ := precomputed% 26775 0xdf7dd45e5c3556ce
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 300)
    (fun v ↦ residualKernel.profStage1 v 300) 300)

/-- At `β = 300π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode300`. -/
theorem resNode300_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 300)
      (fun v ↦ residualKernel.profStage1 v 300) 300 resNode300 = true := by
  decide +kernel

/-- The packed pairings at the node `301`. -/
def resNode301 : ℕ := precomputed% 26775 0xd1ccc3766b1dd72e
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 301)
    (fun v ↦ residualKernel.profStage1 v 301) 301)

/-- At `β = 301π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode301`. -/
theorem resNode301_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 301)
      (fun v ↦ residualKernel.profStage1 v 301) 301 resNode301 = true := by
  decide +kernel

/-- The packed pairings at the node `302`. -/
def resNode302 : ℕ := precomputed% 26775 0x68cd35d6cfdd6047
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 302)
    (fun v ↦ residualKernel.profStage1 v 302) 302)

/-- At `β = 302π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode302`. -/
theorem resNode302_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 302)
      (fun v ↦ residualKernel.profStage1 v 302) 302 resNode302 = true := by
  decide +kernel

/-- The packed pairings at the node `303`. -/
def resNode303 : ℕ := precomputed% 26775 0x03aed7dbc50ddbd0
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 303)
    (fun v ↦ residualKernel.profStage1 v 303) 303)

/-- At `β = 303π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode303`. -/
theorem resNode303_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 303)
      (fun v ↦ residualKernel.profStage1 v 303) 303 resNode303 = true := by
  decide +kernel

/-- The packed pairings at the node `304`. -/
def resNode304 : ℕ := precomputed% 26775 0xb3a461dcc12d390b
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 304)
    (fun v ↦ residualKernel.profStage1 v 304) 304)

/-- At `β = 304π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode304`. -/
theorem resNode304_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 304)
      (fun v ↦ residualKernel.profStage1 v 304) 304 resNode304 = true := by
  decide +kernel

/-- The packed pairings at the node `305`. -/
def resNode305 : ℕ := precomputed% 26775 0xd565661f04177625
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 305)
    (fun v ↦ residualKernel.profStage1 v 305) 305)

/-- At `β = 305π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode305`. -/
theorem resNode305_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 305)
      (fun v ↦ residualKernel.profStage1 v 305) 305 resNode305 = true := by
  decide +kernel

/-- The packed pairings at the node `306`. -/
def resNode306 : ℕ := precomputed% 26775 0x748dc629527349ef
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 306)
    (fun v ↦ residualKernel.profStage1 v 306) 306)

/-- At `β = 306π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode306`. -/
theorem resNode306_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 306)
      (fun v ↦ residualKernel.profStage1 v 306) 306 resNode306 = true := by
  decide +kernel

/-- The packed pairings at the node `307`. -/
def resNode307 : ℕ := precomputed% 26775 0x6a1b88439fc480e9
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 307)
    (fun v ↦ residualKernel.profStage1 v 307) 307)

/-- At `β = 307π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode307`. -/
theorem resNode307_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 307)
      (fun v ↦ residualKernel.profStage1 v 307) 307 resNode307 = true := by
  decide +kernel

/-- The packed pairings at the node `308`. -/
def resNode308 : ℕ := precomputed% 26775 0xf4ae4fd1a9f6e5ef
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 308)
    (fun v ↦ residualKernel.profStage1 v 308) 308)

/-- At `β = 308π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode308`. -/
theorem resNode308_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 308)
      (fun v ↦ residualKernel.profStage1 v 308) 308 resNode308 = true := by
  decide +kernel

/-- The packed pairings at the node `309`. -/
def resNode309 : ℕ := precomputed% 26775 0x596d24852ad7150c
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 309)
    (fun v ↦ residualKernel.profStage1 v 309) 309)

/-- At `β = 309π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode309`. -/
theorem resNode309_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 309)
      (fun v ↦ residualKernel.profStage1 v 309) 309 resNode309 = true := by
  decide +kernel

/-- The packed pairings at the node `310`. -/
def resNode310 : ℕ := precomputed% 26775 0x8963aea57292a988
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 310)
    (fun v ↦ residualKernel.profStage1 v 310) 310)

/-- At `β = 310π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode310`. -/
theorem resNode310_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 310)
      (fun v ↦ residualKernel.profStage1 v 310) 310 resNode310 = true := by
  decide +kernel

/-- The packed pairings at the node `311`. -/
def resNode311 : ℕ := precomputed% 26775 0xd961ca87bcbb5932
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 311)
    (fun v ↦ residualKernel.profStage1 v 311) 311)

/-- At `β = 311π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode311`. -/
theorem resNode311_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 311)
      (fun v ↦ residualKernel.profStage1 v 311) 311 resNode311 = true := by
  decide +kernel

/-- The packed pairings at the node `312`. -/
def resNode312 : ℕ := precomputed% 26775 0x018b3aa143e29346
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 312)
    (fun v ↦ residualKernel.profStage1 v 312) 312)

/-- At `β = 312π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode312`. -/
theorem resNode312_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 312)
      (fun v ↦ residualKernel.profStage1 v 312) 312 resNode312 = true := by
  decide +kernel

/-- The packed pairings at the node `313`. -/
def resNode313 : ℕ := precomputed% 26775 0x40d6097132f158ca
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 313)
    (fun v ↦ residualKernel.profStage1 v 313) 313)

/-- At `β = 313π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode313`. -/
theorem resNode313_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 313)
      (fun v ↦ residualKernel.profStage1 v 313) 313 resNode313 = true := by
  decide +kernel

/-- The packed pairings at the node `314`. -/
def resNode314 : ℕ := precomputed% 26775 0x807b2bac5e927fc3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 314)
    (fun v ↦ residualKernel.profStage1 v 314) 314)

/-- At `β = 314π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode314`. -/
theorem resNode314_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 314)
      (fun v ↦ residualKernel.profStage1 v 314) 314 resNode314 = true := by
  decide +kernel

/-- The packed pairings at the node `315`. -/
def resNode315 : ℕ := precomputed% 26775 0x17728fbb4671b308
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 315)
    (fun v ↦ residualKernel.profStage1 v 315) 315)

/-- At `β = 315π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode315`. -/
theorem resNode315_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 315)
      (fun v ↦ residualKernel.profStage1 v 315) 315 resNode315 = true := by
  decide +kernel

/-- The packed pairings at the node `316`. -/
def resNode316 : ℕ := precomputed% 26775 0x3a4a34100b11ace5
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 316)
    (fun v ↦ residualKernel.profStage1 v 316) 316)

/-- At `β = 316π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode316`. -/
theorem resNode316_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 316)
      (fun v ↦ residualKernel.profStage1 v 316) 316 resNode316 = true := by
  decide +kernel

/-- The packed pairings at the node `317`. -/
def resNode317 : ℕ := precomputed% 26775 0xdced39da58efc084
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 317)
    (fun v ↦ residualKernel.profStage1 v 317) 317)

/-- At `β = 317π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode317`. -/
theorem resNode317_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 317)
      (fun v ↦ residualKernel.profStage1 v 317) 317 resNode317 = true := by
  decide +kernel

/-- The packed pairings at the node `318`. -/
def resNode318 : ℕ := precomputed% 26775 0x0eb8dbf096da68b3
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 318)
    (fun v ↦ residualKernel.profStage1 v 318) 318)

/-- At `β = 318π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode318`. -/
theorem resNode318_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 318)
      (fun v ↦ residualKernel.profStage1 v 318) 318 resNode318 = true := by
  decide +kernel

/-- The packed pairings at the node `319`. -/
def resNode319 : ℕ := precomputed% 26775 0x7da29610edb5c703
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 319)
    (fun v ↦ residualKernel.profStage1 v 319) 319)

/-- At `β = 319π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode319`. -/
theorem resNode319_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 319)
      (fun v ↦ residualKernel.profStage1 v 319) 319 resNode319 = true := by
  decide +kernel

/-- The packed pairings at the node `320`. -/
def resNode320 : ℕ := precomputed% 26775 0x86fc4d1f69d63717
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 320)
    (fun v ↦ residualKernel.profStage1 v 320) 320)

/-- At `β = 320π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode320`. -/
theorem resNode320_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 320)
      (fun v ↦ residualKernel.profStage1 v 320) 320 resNode320 = true := by
  decide +kernel

/-- The packed pairings at the node `321`. -/
def resNode321 : ℕ := precomputed% 26775 0xfd667b0376551478
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 321)
    (fun v ↦ residualKernel.profStage1 v 321) 321)

/-- At `β = 321π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode321`. -/
theorem resNode321_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 321)
      (fun v ↦ residualKernel.profStage1 v 321) 321 resNode321 = true := by
  decide +kernel

/-- The packed pairings at the node `322`. -/
def resNode322 : ℕ := precomputed% 26775 0x20d4a45c7d6a3a80
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 322)
    (fun v ↦ residualKernel.profStage1 v 322) 322)

/-- At `β = 322π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode322`. -/
theorem resNode322_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 322)
      (fun v ↦ residualKernel.profStage1 v 322) 322 resNode322 = true := by
  decide +kernel

/-- The packed pairings at the node `323`. -/
def resNode323 : ℕ := precomputed% 26775 0xa5cd9e82207abae2
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 323)
    (fun v ↦ residualKernel.profStage1 v 323) 323)

/-- At `β = 323π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode323`. -/
theorem resNode323_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 323)
      (fun v ↦ residualKernel.profStage1 v 323) 323 resNode323 = true := by
  decide +kernel

/-- The packed pairings at the node `324`. -/
def resNode324 : ℕ := precomputed% 26775 0xe536dec1eb1e7dd1
  nat_literal% (residualRows.nodePack (fun v ↦ residualKernel.stage1 v 324)
    (fun v ↦ residualKernel.profStage1 v 324) 324)

/-- At `β = 324π/3612`, the residual coefficient bounds, profile-series guards and field guards
hold for the stored first-stage vectors, and the packed pairings of the `25` odd fields equal
`resNode324`. -/
theorem resNode324_check :
    residualRows.nodeCheck (fun v ↦ residualKernel.stage1 v 324)
      (fun v ↦ residualKernel.profStage1 v 324) 324 resNode324 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Determinant
