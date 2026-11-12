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
# The residual pairings of the lower family at the nodes 375 to 389

For every node `j` of this range, `nodeLit375` to `nodeLit389` store the packed pairings of the 25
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

/-- The packed pairings at the node `375`. -/
def nodeLit375 : ℕ := precomputed% 26775 0x2cf622101bd56761
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 375)
    (fun v ↦ residualKernel.profStage1 v 375) 375)

/-- The check of the node `375`. -/
theorem nodeLit375_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 375)
      (fun v ↦ residualKernel.profStage1 v 375) 375 nodeLit375 = true := by
  decide +kernel

/-- The packed pairings at the node `376`. -/
def nodeLit376 : ℕ := precomputed% 26775 0x41745690fe586a20
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 376)
    (fun v ↦ residualKernel.profStage1 v 376) 376)

/-- The check of the node `376`. -/
theorem nodeLit376_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 376)
      (fun v ↦ residualKernel.profStage1 v 376) 376 nodeLit376 = true := by
  decide +kernel

/-- The packed pairings at the node `377`. -/
def nodeLit377 : ℕ := precomputed% 26775 0x59a993d952bd30a9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 377)
    (fun v ↦ residualKernel.profStage1 v 377) 377)

/-- The check of the node `377`. -/
theorem nodeLit377_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 377)
      (fun v ↦ residualKernel.profStage1 v 377) 377 nodeLit377 = true := by
  decide +kernel

/-- The packed pairings at the node `378`. -/
def nodeLit378 : ℕ := precomputed% 26775 0xe6332a9316b1b1cf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 378)
    (fun v ↦ residualKernel.profStage1 v 378) 378)

/-- The check of the node `378`. -/
theorem nodeLit378_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 378)
      (fun v ↦ residualKernel.profStage1 v 378) 378 nodeLit378 = true := by
  decide +kernel

/-- The packed pairings at the node `379`. -/
def nodeLit379 : ℕ := precomputed% 26775 0x5420ab7963d08a18
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 379)
    (fun v ↦ residualKernel.profStage1 v 379) 379)

/-- The check of the node `379`. -/
theorem nodeLit379_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 379)
      (fun v ↦ residualKernel.profStage1 v 379) 379 nodeLit379 = true := by
  decide +kernel

/-- The packed pairings at the node `380`. -/
def nodeLit380 : ℕ := precomputed% 26775 0xbcc61cc6de936fa4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 380)
    (fun v ↦ residualKernel.profStage1 v 380) 380)

/-- The check of the node `380`. -/
theorem nodeLit380_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 380)
      (fun v ↦ residualKernel.profStage1 v 380) 380 nodeLit380 = true := by
  decide +kernel

/-- The packed pairings at the node `381`. -/
def nodeLit381 : ℕ := precomputed% 26775 0x08bdd80bc770e3b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 381)
    (fun v ↦ residualKernel.profStage1 v 381) 381)

/-- The check of the node `381`. -/
theorem nodeLit381_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 381)
      (fun v ↦ residualKernel.profStage1 v 381) 381 nodeLit381 = true := by
  decide +kernel

/-- The packed pairings at the node `382`. -/
def nodeLit382 : ℕ := precomputed% 26775 0x664f907cd2fa2600
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 382)
    (fun v ↦ residualKernel.profStage1 v 382) 382)

/-- The check of the node `382`. -/
theorem nodeLit382_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 382)
      (fun v ↦ residualKernel.profStage1 v 382) 382 nodeLit382 = true := by
  decide +kernel

/-- The packed pairings at the node `383`. -/
def nodeLit383 : ℕ := precomputed% 26775 0x2e001a04d1aa10f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 383)
    (fun v ↦ residualKernel.profStage1 v 383) 383)

/-- The check of the node `383`. -/
theorem nodeLit383_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 383)
      (fun v ↦ residualKernel.profStage1 v 383) 383 nodeLit383 = true := by
  decide +kernel

/-- The packed pairings at the node `384`. -/
def nodeLit384 : ℕ := precomputed% 26775 0xbdcddaa04277f2b6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 384)
    (fun v ↦ residualKernel.profStage1 v 384) 384)

/-- The check of the node `384`. -/
theorem nodeLit384_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 384)
      (fun v ↦ residualKernel.profStage1 v 384) 384 nodeLit384 = true := by
  decide +kernel

/-- The packed pairings at the node `385`. -/
def nodeLit385 : ℕ := precomputed% 26775 0x11c65bdd18982506
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 385)
    (fun v ↦ residualKernel.profStage1 v 385) 385)

/-- The check of the node `385`. -/
theorem nodeLit385_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 385)
      (fun v ↦ residualKernel.profStage1 v 385) 385 nodeLit385 = true := by
  decide +kernel

/-- The packed pairings at the node `386`. -/
def nodeLit386 : ℕ := precomputed% 26775 0x500e28b29f6ba4a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 386)
    (fun v ↦ residualKernel.profStage1 v 386) 386)

/-- The check of the node `386`. -/
theorem nodeLit386_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 386)
      (fun v ↦ residualKernel.profStage1 v 386) 386 nodeLit386 = true := by
  decide +kernel

/-- The packed pairings at the node `387`. -/
def nodeLit387 : ℕ := precomputed% 26775 0x98a3ad1dadf644fc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 387)
    (fun v ↦ residualKernel.profStage1 v 387) 387)

/-- The check of the node `387`. -/
theorem nodeLit387_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 387)
      (fun v ↦ residualKernel.profStage1 v 387) 387 nodeLit387 = true := by
  decide +kernel

/-- The packed pairings at the node `388`. -/
def nodeLit388 : ℕ := precomputed% 26775 0xc9e5acd712588241
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 388)
    (fun v ↦ residualKernel.profStage1 v 388) 388)

/-- The check of the node `388`. -/
theorem nodeLit388_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 388)
      (fun v ↦ residualKernel.profStage1 v 388) 388 nodeLit388 = true := by
  decide +kernel

/-- The packed pairings at the node `389`. -/
def nodeLit389 : ℕ := precomputed% 26775 0xeb22b82eb43145a3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 389)
    (fun v ↦ residualKernel.profStage1 v 389) 389)

/-- The check of the node `389`. -/
theorem nodeLit389_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 389)
      (fun v ↦ residualKernel.profStage1 v 389) 389 nodeLit389 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
