/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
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
# The residual pairings of the lower family at the nodes 330 to 344

For every node `j` of this range, `nodeLit330` to `nodeLit344` store the packed pairings of the 25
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

/-- The packed pairings at the node `330`. -/
def nodeLit330 : ℕ := precomputed% 26775 0x72b16351a78e3376
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 330)
    (fun v ↦ residualKernel.profStage1 v 330) 330)

/-- The check of the node `330`. -/
theorem nodeLit330_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 330)
      (fun v ↦ residualKernel.profStage1 v 330) 330 nodeLit330 = true := by
  decide +kernel

/-- The packed pairings at the node `331`. -/
def nodeLit331 : ℕ := precomputed% 26775 0x1d1b8f79945c04f6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 331)
    (fun v ↦ residualKernel.profStage1 v 331) 331)

/-- The check of the node `331`. -/
theorem nodeLit331_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 331)
      (fun v ↦ residualKernel.profStage1 v 331) 331 nodeLit331 = true := by
  decide +kernel

/-- The packed pairings at the node `332`. -/
def nodeLit332 : ℕ := precomputed% 26775 0x77abd3c4e7097af7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 332)
    (fun v ↦ residualKernel.profStage1 v 332) 332)

/-- The check of the node `332`. -/
theorem nodeLit332_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 332)
      (fun v ↦ residualKernel.profStage1 v 332) 332 nodeLit332 = true := by
  decide +kernel

/-- The packed pairings at the node `333`. -/
def nodeLit333 : ℕ := precomputed% 26775 0xd56108e97a2ef8c4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 333)
    (fun v ↦ residualKernel.profStage1 v 333) 333)

/-- The check of the node `333`. -/
theorem nodeLit333_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 333)
      (fun v ↦ residualKernel.profStage1 v 333) 333 nodeLit333 = true := by
  decide +kernel

/-- The packed pairings at the node `334`. -/
def nodeLit334 : ℕ := precomputed% 26775 0x73152ad3635b039e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 334)
    (fun v ↦ residualKernel.profStage1 v 334) 334)

/-- The check of the node `334`. -/
theorem nodeLit334_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 334)
      (fun v ↦ residualKernel.profStage1 v 334) 334 nodeLit334 = true := by
  decide +kernel

/-- The packed pairings at the node `335`. -/
def nodeLit335 : ℕ := precomputed% 26775 0x0d14abc74642bc75
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 335)
    (fun v ↦ residualKernel.profStage1 v 335) 335)

/-- The check of the node `335`. -/
theorem nodeLit335_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 335)
      (fun v ↦ residualKernel.profStage1 v 335) 335 nodeLit335 = true := by
  decide +kernel

/-- The packed pairings at the node `336`. -/
def nodeLit336 : ℕ := precomputed% 26775 0xa50c1382b9148eb7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 336)
    (fun v ↦ residualKernel.profStage1 v 336) 336)

/-- The check of the node `336`. -/
theorem nodeLit336_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 336)
      (fun v ↦ residualKernel.profStage1 v 336) 336 nodeLit336 = true := by
  decide +kernel

/-- The packed pairings at the node `337`. -/
def nodeLit337 : ℕ := precomputed% 26775 0x2271c10ba39e6118
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 337)
    (fun v ↦ residualKernel.profStage1 v 337) 337)

/-- The check of the node `337`. -/
theorem nodeLit337_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 337)
      (fun v ↦ residualKernel.profStage1 v 337) 337 nodeLit337 = true := by
  decide +kernel

/-- The packed pairings at the node `338`. -/
def nodeLit338 : ℕ := precomputed% 26775 0x577a6c9cf8ecd6d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 338)
    (fun v ↦ residualKernel.profStage1 v 338) 338)

/-- The check of the node `338`. -/
theorem nodeLit338_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 338)
      (fun v ↦ residualKernel.profStage1 v 338) 338 nodeLit338 = true := by
  decide +kernel

/-- The packed pairings at the node `339`. -/
def nodeLit339 : ℕ := precomputed% 26775 0xf6e96ff203fb24e1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 339)
    (fun v ↦ residualKernel.profStage1 v 339) 339)

/-- The check of the node `339`. -/
theorem nodeLit339_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 339)
      (fun v ↦ residualKernel.profStage1 v 339) 339 nodeLit339 = true := by
  decide +kernel

/-- The packed pairings at the node `340`. -/
def nodeLit340 : ℕ := precomputed% 26775 0xeea4253c5625f6b5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 340)
    (fun v ↦ residualKernel.profStage1 v 340) 340)

/-- The check of the node `340`. -/
theorem nodeLit340_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 340)
      (fun v ↦ residualKernel.profStage1 v 340) 340 nodeLit340 = true := by
  decide +kernel

/-- The packed pairings at the node `341`. -/
def nodeLit341 : ℕ := precomputed% 26775 0x6a4370726c214b9f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 341)
    (fun v ↦ residualKernel.profStage1 v 341) 341)

/-- The check of the node `341`. -/
theorem nodeLit341_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 341)
      (fun v ↦ residualKernel.profStage1 v 341) 341 nodeLit341 = true := by
  decide +kernel

/-- The packed pairings at the node `342`. -/
def nodeLit342 : ℕ := precomputed% 26775 0x013ec566feb46ce8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 342)
    (fun v ↦ residualKernel.profStage1 v 342) 342)

/-- The check of the node `342`. -/
theorem nodeLit342_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 342)
      (fun v ↦ residualKernel.profStage1 v 342) 342 nodeLit342 = true := by
  decide +kernel

/-- The packed pairings at the node `343`. -/
def nodeLit343 : ℕ := precomputed% 26775 0xbd5db14820e193fc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 343)
    (fun v ↦ residualKernel.profStage1 v 343) 343)

/-- The check of the node `343`. -/
theorem nodeLit343_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 343)
      (fun v ↦ residualKernel.profStage1 v 343) 343 nodeLit343 = true := by
  decide +kernel

/-- The packed pairings at the node `344`. -/
def nodeLit344 : ℕ := precomputed% 26775 0x6aafef8aa547b68b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 344)
    (fun v ↦ residualKernel.profStage1 v 344) 344)

/-- The check of the node `344`. -/
theorem nodeLit344_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 344)
      (fun v ↦ residualKernel.profStage1 v 344) 344 nodeLit344 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
