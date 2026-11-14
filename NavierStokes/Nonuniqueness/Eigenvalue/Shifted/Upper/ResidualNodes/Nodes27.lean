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
# The residual pairings of the upper family at the nodes 405 to 419

For every node `j` of this range, `nodeLit405` to `nodeLit419` store the packed pairings of the 25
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

/-- The packed pairings at the node `405`. -/
def nodeLit405 : ℕ := precomputed% 26775 0x20daa22d9926e4fe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 405)
    (fun v ↦ residualKernel.profStage1 v 405) 405)

/-- The check of the node `405`. -/
theorem nodeLit405_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 405)
      (fun v ↦ residualKernel.profStage1 v 405) 405 nodeLit405 = true := by
  decide +kernel

/-- The packed pairings at the node `406`. -/
def nodeLit406 : ℕ := precomputed% 26775 0xaf6e9de1def0d2a8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 406)
    (fun v ↦ residualKernel.profStage1 v 406) 406)

/-- The check of the node `406`. -/
theorem nodeLit406_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 406)
      (fun v ↦ residualKernel.profStage1 v 406) 406 nodeLit406 = true := by
  decide +kernel

/-- The packed pairings at the node `407`. -/
def nodeLit407 : ℕ := precomputed% 26775 0xe583ccfd5ff75bb6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 407)
    (fun v ↦ residualKernel.profStage1 v 407) 407)

/-- The check of the node `407`. -/
theorem nodeLit407_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 407)
      (fun v ↦ residualKernel.profStage1 v 407) 407 nodeLit407 = true := by
  decide +kernel

/-- The packed pairings at the node `408`. -/
def nodeLit408 : ℕ := precomputed% 26775 0x7ff58a577e13dcc8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 408)
    (fun v ↦ residualKernel.profStage1 v 408) 408)

/-- The check of the node `408`. -/
theorem nodeLit408_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 408)
      (fun v ↦ residualKernel.profStage1 v 408) 408 nodeLit408 = true := by
  decide +kernel

/-- The packed pairings at the node `409`. -/
def nodeLit409 : ℕ := precomputed% 26775 0x6c698362c17327cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 409)
    (fun v ↦ residualKernel.profStage1 v 409) 409)

/-- The check of the node `409`. -/
theorem nodeLit409_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 409)
      (fun v ↦ residualKernel.profStage1 v 409) 409 nodeLit409 = true := by
  decide +kernel

/-- The packed pairings at the node `410`. -/
def nodeLit410 : ℕ := precomputed% 26775 0x796fbde60ec73bf1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 410)
    (fun v ↦ residualKernel.profStage1 v 410) 410)

/-- The check of the node `410`. -/
theorem nodeLit410_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 410)
      (fun v ↦ residualKernel.profStage1 v 410) 410 nodeLit410 = true := by
  decide +kernel

/-- The packed pairings at the node `411`. -/
def nodeLit411 : ℕ := precomputed% 26775 0x3c7ab40ef59032b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 411)
    (fun v ↦ residualKernel.profStage1 v 411) 411)

/-- The check of the node `411`. -/
theorem nodeLit411_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 411)
      (fun v ↦ residualKernel.profStage1 v 411) 411 nodeLit411 = true := by
  decide +kernel

/-- The packed pairings at the node `412`. -/
def nodeLit412 : ℕ := precomputed% 26775 0x6ef25befb2c32f73
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 412)
    (fun v ↦ residualKernel.profStage1 v 412) 412)

/-- The check of the node `412`. -/
theorem nodeLit412_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 412)
      (fun v ↦ residualKernel.profStage1 v 412) 412 nodeLit412 = true := by
  decide +kernel

/-- The packed pairings at the node `413`. -/
def nodeLit413 : ℕ := precomputed% 26775 0x3b233b0db38cf19f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 413)
    (fun v ↦ residualKernel.profStage1 v 413) 413)

/-- The check of the node `413`. -/
theorem nodeLit413_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 413)
      (fun v ↦ residualKernel.profStage1 v 413) 413 nodeLit413 = true := by
  decide +kernel

/-- The packed pairings at the node `414`. -/
def nodeLit414 : ℕ := precomputed% 26775 0xc29a8d9467267186
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 414)
    (fun v ↦ residualKernel.profStage1 v 414) 414)

/-- The check of the node `414`. -/
theorem nodeLit414_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 414)
      (fun v ↦ residualKernel.profStage1 v 414) 414 nodeLit414 = true := by
  decide +kernel

/-- The packed pairings at the node `415`. -/
def nodeLit415 : ℕ := precomputed% 26775 0x1d091ccc2ce30f50
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 415)
    (fun v ↦ residualKernel.profStage1 v 415) 415)

/-- The check of the node `415`. -/
theorem nodeLit415_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 415)
      (fun v ↦ residualKernel.profStage1 v 415) 415 nodeLit415 = true := by
  decide +kernel

/-- The packed pairings at the node `416`. -/
def nodeLit416 : ℕ := precomputed% 26775 0x4ab558f4176f497d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 416)
    (fun v ↦ residualKernel.profStage1 v 416) 416)

/-- The check of the node `416`. -/
theorem nodeLit416_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 416)
      (fun v ↦ residualKernel.profStage1 v 416) 416 nodeLit416 = true := by
  decide +kernel

/-- The packed pairings at the node `417`. -/
def nodeLit417 : ℕ := precomputed% 26775 0x7c004d274c1f0de1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 417)
    (fun v ↦ residualKernel.profStage1 v 417) 417)

/-- The check of the node `417`. -/
theorem nodeLit417_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 417)
      (fun v ↦ residualKernel.profStage1 v 417) 417 nodeLit417 = true := by
  decide +kernel

/-- The packed pairings at the node `418`. -/
def nodeLit418 : ℕ := precomputed% 26775 0x6fbfb9996d988583
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 418)
    (fun v ↦ residualKernel.profStage1 v 418) 418)

/-- The check of the node `418`. -/
theorem nodeLit418_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 418)
      (fun v ↦ residualKernel.profStage1 v 418) 418 nodeLit418 = true := by
  decide +kernel

/-- The packed pairings at the node `419`. -/
def nodeLit419 : ℕ := precomputed% 26775 0x0afcd94c039011b9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 419)
    (fun v ↦ residualKernel.profStage1 v 419) 419)

/-- The check of the node `419`. -/
theorem nodeLit419_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 419)
      (fun v ↦ residualKernel.profStage1 v 419) 419 nodeLit419 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
