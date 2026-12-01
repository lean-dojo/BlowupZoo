/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the lower family at the nodes 300 to 329

For every node `j` of this range, `nodeLit300` to `nodeLit329` store the packed pairings of the 25
shifted fields of the lower endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `300`. -/
def nodeLit300 : ℕ := precomputed% 26775 0x5cd1b17e48fb3030
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 300)
    (fun v ↦ residualKernel.profStage1 v 300) 300)

/-- The check of the node `300`. -/
theorem nodeLit300_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 300)
      (fun v ↦ residualKernel.profStage1 v 300) 300 nodeLit300 = true := by
  decide +kernel

/-- The packed pairings at the node `301`. -/
def nodeLit301 : ℕ := precomputed% 26775 0x0f87aa061a2fc40b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 301)
    (fun v ↦ residualKernel.profStage1 v 301) 301)

/-- The check of the node `301`. -/
theorem nodeLit301_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 301)
      (fun v ↦ residualKernel.profStage1 v 301) 301 nodeLit301 = true := by
  decide +kernel

/-- The packed pairings at the node `302`. -/
def nodeLit302 : ℕ := precomputed% 26775 0x6083e1f15c83dc51
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 302)
    (fun v ↦ residualKernel.profStage1 v 302) 302)

/-- The check of the node `302`. -/
theorem nodeLit302_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 302)
      (fun v ↦ residualKernel.profStage1 v 302) 302 nodeLit302 = true := by
  decide +kernel

/-- The packed pairings at the node `303`. -/
def nodeLit303 : ℕ := precomputed% 26775 0x31e989bf49b7a447
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 303)
    (fun v ↦ residualKernel.profStage1 v 303) 303)

/-- The check of the node `303`. -/
theorem nodeLit303_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 303)
      (fun v ↦ residualKernel.profStage1 v 303) 303 nodeLit303 = true := by
  decide +kernel

/-- The packed pairings at the node `304`. -/
def nodeLit304 : ℕ := precomputed% 26775 0x0caa553c16944eb3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 304)
    (fun v ↦ residualKernel.profStage1 v 304) 304)

/-- The check of the node `304`. -/
theorem nodeLit304_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 304)
      (fun v ↦ residualKernel.profStage1 v 304) 304 nodeLit304 = true := by
  decide +kernel

/-- The packed pairings at the node `305`. -/
def nodeLit305 : ℕ := precomputed% 26775 0x3f6cdfcc46bb2e09
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 305)
    (fun v ↦ residualKernel.profStage1 v 305) 305)

/-- The check of the node `305`. -/
theorem nodeLit305_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 305)
      (fun v ↦ residualKernel.profStage1 v 305) 305 nodeLit305 = true := by
  decide +kernel

/-- The packed pairings at the node `306`. -/
def nodeLit306 : ℕ := precomputed% 26775 0x5239b4d0704c3d6d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 306)
    (fun v ↦ residualKernel.profStage1 v 306) 306)

/-- The check of the node `306`. -/
theorem nodeLit306_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 306)
      (fun v ↦ residualKernel.profStage1 v 306) 306 nodeLit306 = true := by
  decide +kernel

/-- The packed pairings at the node `307`. -/
def nodeLit307 : ℕ := precomputed% 26775 0x2588ea7e577917c6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 307)
    (fun v ↦ residualKernel.profStage1 v 307) 307)

/-- The check of the node `307`. -/
theorem nodeLit307_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 307)
      (fun v ↦ residualKernel.profStage1 v 307) 307 nodeLit307 = true := by
  decide +kernel

/-- The packed pairings at the node `308`. -/
def nodeLit308 : ℕ := precomputed% 26775 0xdd125506525ff282
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 308)
    (fun v ↦ residualKernel.profStage1 v 308) 308)

/-- The check of the node `308`. -/
theorem nodeLit308_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 308)
      (fun v ↦ residualKernel.profStage1 v 308) 308 nodeLit308 = true := by
  decide +kernel

/-- The packed pairings at the node `309`. -/
def nodeLit309 : ℕ := precomputed% 26775 0x0c3efa8af6741504
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 309)
    (fun v ↦ residualKernel.profStage1 v 309) 309)

/-- The check of the node `309`. -/
theorem nodeLit309_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 309)
      (fun v ↦ residualKernel.profStage1 v 309) 309 nodeLit309 = true := by
  decide +kernel

/-- The packed pairings at the node `310`. -/
def nodeLit310 : ℕ := precomputed% 26775 0xdfb804998f00352c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 310)
    (fun v ↦ residualKernel.profStage1 v 310) 310)

/-- The check of the node `310`. -/
theorem nodeLit310_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 310)
      (fun v ↦ residualKernel.profStage1 v 310) 310 nodeLit310 = true := by
  decide +kernel

/-- The packed pairings at the node `311`. -/
def nodeLit311 : ℕ := precomputed% 26775 0xf871665ac2fdeffa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 311)
    (fun v ↦ residualKernel.profStage1 v 311) 311)

/-- The check of the node `311`. -/
theorem nodeLit311_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 311)
      (fun v ↦ residualKernel.profStage1 v 311) 311 nodeLit311 = true := by
  decide +kernel

/-- The packed pairings at the node `312`. -/
def nodeLit312 : ℕ := precomputed% 26775 0x66059673d8e7cd58
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 312)
    (fun v ↦ residualKernel.profStage1 v 312) 312)

/-- The check of the node `312`. -/
theorem nodeLit312_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 312)
      (fun v ↦ residualKernel.profStage1 v 312) 312 nodeLit312 = true := by
  decide +kernel

/-- The packed pairings at the node `313`. -/
def nodeLit313 : ℕ := precomputed% 26775 0x5cd9ace61fcd7b1f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 313)
    (fun v ↦ residualKernel.profStage1 v 313) 313)

/-- The check of the node `313`. -/
theorem nodeLit313_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 313)
      (fun v ↦ residualKernel.profStage1 v 313) 313 nodeLit313 = true := by
  decide +kernel

/-- The packed pairings at the node `314`. -/
def nodeLit314 : ℕ := precomputed% 26775 0xfde936269a37e24c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 314)
    (fun v ↦ residualKernel.profStage1 v 314) 314)

/-- The check of the node `314`. -/
theorem nodeLit314_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 314)
      (fun v ↦ residualKernel.profStage1 v 314) 314 nodeLit314 = true := by
  decide +kernel

/-- The packed pairings at the node `315`. -/
def nodeLit315 : ℕ := precomputed% 26775 0x915216cc0f2d8535
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 315)
    (fun v ↦ residualKernel.profStage1 v 315) 315)

/-- The check of the node `315`. -/
theorem nodeLit315_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 315)
      (fun v ↦ residualKernel.profStage1 v 315) 315 nodeLit315 = true := by
  decide +kernel

/-- The packed pairings at the node `316`. -/
def nodeLit316 : ℕ := precomputed% 26775 0x81d44674547f2787
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 316)
    (fun v ↦ residualKernel.profStage1 v 316) 316)

/-- The check of the node `316`. -/
theorem nodeLit316_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 316)
      (fun v ↦ residualKernel.profStage1 v 316) 316 nodeLit316 = true := by
  decide +kernel

/-- The packed pairings at the node `317`. -/
def nodeLit317 : ℕ := precomputed% 26775 0x4ebc3e3a3ec479c8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 317)
    (fun v ↦ residualKernel.profStage1 v 317) 317)

/-- The check of the node `317`. -/
theorem nodeLit317_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 317)
      (fun v ↦ residualKernel.profStage1 v 317) 317 nodeLit317 = true := by
  decide +kernel

/-- The packed pairings at the node `318`. -/
def nodeLit318 : ℕ := precomputed% 26775 0x22739e0bee6adacb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 318)
    (fun v ↦ residualKernel.profStage1 v 318) 318)

/-- The check of the node `318`. -/
theorem nodeLit318_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 318)
      (fun v ↦ residualKernel.profStage1 v 318) 318 nodeLit318 = true := by
  decide +kernel

/-- The packed pairings at the node `319`. -/
def nodeLit319 : ℕ := precomputed% 26775 0xd75ed66a6382293e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 319)
    (fun v ↦ residualKernel.profStage1 v 319) 319)

/-- The check of the node `319`. -/
theorem nodeLit319_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 319)
      (fun v ↦ residualKernel.profStage1 v 319) 319 nodeLit319 = true := by
  decide +kernel

/-- The packed pairings at the node `320`. -/
def nodeLit320 : ℕ := precomputed% 26775 0x70f50c0473c7aa9a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 320)
    (fun v ↦ residualKernel.profStage1 v 320) 320)

/-- The check of the node `320`. -/
theorem nodeLit320_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 320)
      (fun v ↦ residualKernel.profStage1 v 320) 320 nodeLit320 = true := by
  decide +kernel

/-- The packed pairings at the node `321`. -/
def nodeLit321 : ℕ := precomputed% 26775 0xf7e0def7c8798b3d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 321)
    (fun v ↦ residualKernel.profStage1 v 321) 321)

/-- The check of the node `321`. -/
theorem nodeLit321_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 321)
      (fun v ↦ residualKernel.profStage1 v 321) 321 nodeLit321 = true := by
  decide +kernel

/-- The packed pairings at the node `322`. -/
def nodeLit322 : ℕ := precomputed% 26775 0x4141fd9cf625ac03
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 322)
    (fun v ↦ residualKernel.profStage1 v 322) 322)

/-- The check of the node `322`. -/
theorem nodeLit322_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 322)
      (fun v ↦ residualKernel.profStage1 v 322) 322 nodeLit322 = true := by
  decide +kernel

/-- The packed pairings at the node `323`. -/
def nodeLit323 : ℕ := precomputed% 26775 0x92ac2213c3279eac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 323)
    (fun v ↦ residualKernel.profStage1 v 323) 323)

/-- The check of the node `323`. -/
theorem nodeLit323_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 323)
      (fun v ↦ residualKernel.profStage1 v 323) 323 nodeLit323 = true := by
  decide +kernel

/-- The packed pairings at the node `324`. -/
def nodeLit324 : ℕ := precomputed% 26775 0xc08637b2432fcfd3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 324)
    (fun v ↦ residualKernel.profStage1 v 324) 324)

/-- The check of the node `324`. -/
theorem nodeLit324_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 324)
      (fun v ↦ residualKernel.profStage1 v 324) 324 nodeLit324 = true := by
  decide +kernel

/-- The packed pairings at the node `325`. -/
def nodeLit325 : ℕ := precomputed% 26775 0x1f95183a02e0cdd2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 325)
    (fun v ↦ residualKernel.profStage1 v 325) 325)

/-- The check of the node `325`. -/
theorem nodeLit325_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 325)
      (fun v ↦ residualKernel.profStage1 v 325) 325 nodeLit325 = true := by
  decide +kernel

/-- The packed pairings at the node `326`. -/
def nodeLit326 : ℕ := precomputed% 26775 0x7bb8c392e1311614
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 326)
    (fun v ↦ residualKernel.profStage1 v 326) 326)

/-- The check of the node `326`. -/
theorem nodeLit326_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 326)
      (fun v ↦ residualKernel.profStage1 v 326) 326 nodeLit326 = true := by
  decide +kernel

/-- The packed pairings at the node `327`. -/
def nodeLit327 : ℕ := precomputed% 26775 0xe4bc7a9001c64bf2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 327)
    (fun v ↦ residualKernel.profStage1 v 327) 327)

/-- The check of the node `327`. -/
theorem nodeLit327_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 327)
      (fun v ↦ residualKernel.profStage1 v 327) 327 nodeLit327 = true := by
  decide +kernel

/-- The packed pairings at the node `328`. -/
def nodeLit328 : ℕ := precomputed% 26775 0xfb400dce71360498
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 328)
    (fun v ↦ residualKernel.profStage1 v 328) 328)

/-- The check of the node `328`. -/
theorem nodeLit328_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 328)
      (fun v ↦ residualKernel.profStage1 v 328) 328 nodeLit328 = true := by
  decide +kernel

/-- The packed pairings at the node `329`. -/
def nodeLit329 : ℕ := precomputed% 26775 0xbf9d9571d6f3de30
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 329)
    (fun v ↦ residualKernel.profStage1 v 329) 329)

/-- The check of the node `329`. -/
theorem nodeLit329_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 329)
      (fun v ↦ residualKernel.profStage1 v 329) 329 nodeLit329 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
