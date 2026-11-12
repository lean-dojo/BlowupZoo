/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualData.Lists -- shake: keep
meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualKernel -- shake: keep

/-!
# The residual pairings of the upper family at the nodes 315 to 329

For every node `j` of this range, `nodeLit315` to `nodeLit329` store the packed pairings of the 25
shifted fields of the upper endpoint at `β = jπ/3612` (computed beforehand by the compiled code of
`nodePack` and read from their data files by `precomputed%`), and the kernel checks `nodeCheck` with
them: the bounds of the node constants, the guards of the series and of the rounded residual rows,
and the packed pairings equal to the stored value. Written by
`Computation/Shifted/residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open Determinant (residualKernel residualRows)

/-- The packed pairings at the node `315`. -/
def nodeLit315 : ℕ := precomputed% 26775 0xa82bc5ecf7bbc129
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 315)
    (fun v ↦ residualKernel.profStage1 v 315) 315)

/-- The check of the node `315`. -/
theorem nodeLit315_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 315)
      (fun v ↦ residualKernel.profStage1 v 315) 315 nodeLit315 = true := by
  decide +kernel

/-- The packed pairings at the node `316`. -/
def nodeLit316 : ℕ := precomputed% 26775 0x2869bee5474181cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 316)
    (fun v ↦ residualKernel.profStage1 v 316) 316)

/-- The check of the node `316`. -/
theorem nodeLit316_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 316)
      (fun v ↦ residualKernel.profStage1 v 316) 316 nodeLit316 = true := by
  decide +kernel

/-- The packed pairings at the node `317`. -/
def nodeLit317 : ℕ := precomputed% 26775 0xe49774c15e8eb21a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 317)
    (fun v ↦ residualKernel.profStage1 v 317) 317)

/-- The check of the node `317`. -/
theorem nodeLit317_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 317)
      (fun v ↦ residualKernel.profStage1 v 317) 317 nodeLit317 = true := by
  decide +kernel

/-- The packed pairings at the node `318`. -/
def nodeLit318 : ℕ := precomputed% 26775 0x694a5ff660a76c98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 318)
    (fun v ↦ residualKernel.profStage1 v 318) 318)

/-- The check of the node `318`. -/
theorem nodeLit318_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 318)
      (fun v ↦ residualKernel.profStage1 v 318) 318 nodeLit318 = true := by
  decide +kernel

/-- The packed pairings at the node `319`. -/
def nodeLit319 : ℕ := precomputed% 26775 0x28f728f161c8483d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 319)
    (fun v ↦ residualKernel.profStage1 v 319) 319)

/-- The check of the node `319`. -/
theorem nodeLit319_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 319)
      (fun v ↦ residualKernel.profStage1 v 319) 319 nodeLit319 = true := by
  decide +kernel

/-- The packed pairings at the node `320`. -/
def nodeLit320 : ℕ := precomputed% 26775 0x723dda29622121a9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 320)
    (fun v ↦ residualKernel.profStage1 v 320) 320)

/-- The check of the node `320`. -/
theorem nodeLit320_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 320)
      (fun v ↦ residualKernel.profStage1 v 320) 320 nodeLit320 = true := by
  decide +kernel

/-- The packed pairings at the node `321`. -/
def nodeLit321 : ℕ := precomputed% 26775 0x333c97711147f6b3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 321)
    (fun v ↦ residualKernel.profStage1 v 321) 321)

/-- The check of the node `321`. -/
theorem nodeLit321_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 321)
      (fun v ↦ residualKernel.profStage1 v 321) 321 nodeLit321 = true := by
  decide +kernel

/-- The packed pairings at the node `322`. -/
def nodeLit322 : ℕ := precomputed% 26775 0xc3eb1651e0b76017
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 322)
    (fun v ↦ residualKernel.profStage1 v 322) 322)

/-- The check of the node `322`. -/
theorem nodeLit322_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 322)
      (fun v ↦ residualKernel.profStage1 v 322) 322 nodeLit322 = true := by
  decide +kernel

/-- The packed pairings at the node `323`. -/
def nodeLit323 : ℕ := precomputed% 26775 0x724a2e6df064489c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 323)
    (fun v ↦ residualKernel.profStage1 v 323) 323)

/-- The check of the node `323`. -/
theorem nodeLit323_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 323)
      (fun v ↦ residualKernel.profStage1 v 323) 323 nodeLit323 = true := by
  decide +kernel

/-- The packed pairings at the node `324`. -/
def nodeLit324 : ℕ := precomputed% 26775 0x92f7c93e1e707194
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 324)
    (fun v ↦ residualKernel.profStage1 v 324) 324)

/-- The check of the node `324`. -/
theorem nodeLit324_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 324)
      (fun v ↦ residualKernel.profStage1 v 324) 324 nodeLit324 = true := by
  decide +kernel

/-- The packed pairings at the node `325`. -/
def nodeLit325 : ℕ := precomputed% 26775 0x4e90ce082d09f8e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 325)
    (fun v ↦ residualKernel.profStage1 v 325) 325)

/-- The check of the node `325`. -/
theorem nodeLit325_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 325)
      (fun v ↦ residualKernel.profStage1 v 325) 325 nodeLit325 = true := by
  decide +kernel

/-- The packed pairings at the node `326`. -/
def nodeLit326 : ℕ := precomputed% 26775 0xd5c1566602c0d29b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 326)
    (fun v ↦ residualKernel.profStage1 v 326) 326)

/-- The check of the node `326`. -/
theorem nodeLit326_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 326)
      (fun v ↦ residualKernel.profStage1 v 326) 326 nodeLit326 = true := by
  decide +kernel

/-- The packed pairings at the node `327`. -/
def nodeLit327 : ℕ := precomputed% 26775 0x7511dbb6f3b3240d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 327)
    (fun v ↦ residualKernel.profStage1 v 327) 327)

/-- The check of the node `327`. -/
theorem nodeLit327_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 327)
      (fun v ↦ residualKernel.profStage1 v 327) 327 nodeLit327 = true := by
  decide +kernel

/-- The packed pairings at the node `328`. -/
def nodeLit328 : ℕ := precomputed% 26775 0x4386933761d56548
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 328)
    (fun v ↦ residualKernel.profStage1 v 328) 328)

/-- The check of the node `328`. -/
theorem nodeLit328_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 328)
      (fun v ↦ residualKernel.profStage1 v 328) 328 nodeLit328 = true := by
  decide +kernel

/-- The packed pairings at the node `329`. -/
def nodeLit329 : ℕ := precomputed% 26775 0x6e0111c8a120ba5c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 329)
    (fun v ↦ residualKernel.profStage1 v 329) 329)

/-- The check of the node `329`. -/
theorem nodeLit329_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 329)
      (fun v ↦ residualKernel.profStage1 v 329) 329 nodeLit329 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
