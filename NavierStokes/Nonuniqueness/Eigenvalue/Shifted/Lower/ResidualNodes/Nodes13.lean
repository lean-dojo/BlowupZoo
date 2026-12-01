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
# The residual pairings of the lower family at the nodes 390 to 419

For every node `j` of this range, `nodeLit390` to `nodeLit419` store the packed pairings of the 25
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

/-- The packed pairings at the node `390`. -/
def nodeLit390 : ℕ := precomputed% 26775 0x9f5c81bf08d4d05a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 390)
    (fun v ↦ residualKernel.profStage1 v 390) 390)

/-- The check of the node `390`. -/
theorem nodeLit390_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 390)
      (fun v ↦ residualKernel.profStage1 v 390) 390 nodeLit390 = true := by
  decide +kernel

/-- The packed pairings at the node `391`. -/
def nodeLit391 : ℕ := precomputed% 26775 0x61fe51a2f96d9666
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 391)
    (fun v ↦ residualKernel.profStage1 v 391) 391)

/-- The check of the node `391`. -/
theorem nodeLit391_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 391)
      (fun v ↦ residualKernel.profStage1 v 391) 391 nodeLit391 = true := by
  decide +kernel

/-- The packed pairings at the node `392`. -/
def nodeLit392 : ℕ := precomputed% 26775 0x957567a6210f2bd4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 392)
    (fun v ↦ residualKernel.profStage1 v 392) 392)

/-- The check of the node `392`. -/
theorem nodeLit392_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 392)
      (fun v ↦ residualKernel.profStage1 v 392) 392 nodeLit392 = true := by
  decide +kernel

/-- The packed pairings at the node `393`. -/
def nodeLit393 : ℕ := precomputed% 26775 0x71e46772a3532406
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 393)
    (fun v ↦ residualKernel.profStage1 v 393) 393)

/-- The check of the node `393`. -/
theorem nodeLit393_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 393)
      (fun v ↦ residualKernel.profStage1 v 393) 393 nodeLit393 = true := by
  decide +kernel

/-- The packed pairings at the node `394`. -/
def nodeLit394 : ℕ := precomputed% 26775 0xefbfd88ab3fd3198
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 394)
    (fun v ↦ residualKernel.profStage1 v 394) 394)

/-- The check of the node `394`. -/
theorem nodeLit394_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 394)
      (fun v ↦ residualKernel.profStage1 v 394) 394 nodeLit394 = true := by
  decide +kernel

/-- The packed pairings at the node `395`. -/
def nodeLit395 : ℕ := precomputed% 26775 0x93805a9db2234fee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 395)
    (fun v ↦ residualKernel.profStage1 v 395) 395)

/-- The check of the node `395`. -/
theorem nodeLit395_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 395)
      (fun v ↦ residualKernel.profStage1 v 395) 395 nodeLit395 = true := by
  decide +kernel

/-- The packed pairings at the node `396`. -/
def nodeLit396 : ℕ := precomputed% 26775 0xd1037fd31cfa616e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 396)
    (fun v ↦ residualKernel.profStage1 v 396) 396)

/-- The check of the node `396`. -/
theorem nodeLit396_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 396)
      (fun v ↦ residualKernel.profStage1 v 396) 396 nodeLit396 = true := by
  decide +kernel

/-- The packed pairings at the node `397`. -/
def nodeLit397 : ℕ := precomputed% 26775 0x453f91f27727a73b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 397)
    (fun v ↦ residualKernel.profStage1 v 397) 397)

/-- The check of the node `397`. -/
theorem nodeLit397_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 397)
      (fun v ↦ residualKernel.profStage1 v 397) 397 nodeLit397 = true := by
  decide +kernel

/-- The packed pairings at the node `398`. -/
def nodeLit398 : ℕ := precomputed% 26775 0x2dd3af0003abfa05
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 398)
    (fun v ↦ residualKernel.profStage1 v 398) 398)

/-- The check of the node `398`. -/
theorem nodeLit398_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 398)
      (fun v ↦ residualKernel.profStage1 v 398) 398 nodeLit398 = true := by
  decide +kernel

/-- The packed pairings at the node `399`. -/
def nodeLit399 : ℕ := precomputed% 26775 0xf0f7834db59b9291
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 399)
    (fun v ↦ residualKernel.profStage1 v 399) 399)

/-- The check of the node `399`. -/
theorem nodeLit399_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 399)
      (fun v ↦ residualKernel.profStage1 v 399) 399 nodeLit399 = true := by
  decide +kernel

/-- The packed pairings at the node `400`. -/
def nodeLit400 : ℕ := precomputed% 26775 0xd471fcbdf6d9e6d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 400)
    (fun v ↦ residualKernel.profStage1 v 400) 400)

/-- The check of the node `400`. -/
theorem nodeLit400_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 400)
      (fun v ↦ residualKernel.profStage1 v 400) 400 nodeLit400 = true := by
  decide +kernel

/-- The packed pairings at the node `401`. -/
def nodeLit401 : ℕ := precomputed% 26775 0xe998e888c9308f9d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 401)
    (fun v ↦ residualKernel.profStage1 v 401) 401)

/-- The check of the node `401`. -/
theorem nodeLit401_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 401)
      (fun v ↦ residualKernel.profStage1 v 401) 401 nodeLit401 = true := by
  decide +kernel

/-- The packed pairings at the node `402`. -/
def nodeLit402 : ℕ := precomputed% 26775 0x407f279366009315
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 402)
    (fun v ↦ residualKernel.profStage1 v 402) 402)

/-- The check of the node `402`. -/
theorem nodeLit402_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 402)
      (fun v ↦ residualKernel.profStage1 v 402) 402 nodeLit402 = true := by
  decide +kernel

/-- The packed pairings at the node `403`. -/
def nodeLit403 : ℕ := precomputed% 26775 0x1be8d96e0d384cc5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 403)
    (fun v ↦ residualKernel.profStage1 v 403) 403)

/-- The check of the node `403`. -/
theorem nodeLit403_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 403)
      (fun v ↦ residualKernel.profStage1 v 403) 403 nodeLit403 = true := by
  decide +kernel

/-- The packed pairings at the node `404`. -/
def nodeLit404 : ℕ := precomputed% 26775 0xffb316850a86dd12
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 404)
    (fun v ↦ residualKernel.profStage1 v 404) 404)

/-- The check of the node `404`. -/
theorem nodeLit404_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 404)
      (fun v ↦ residualKernel.profStage1 v 404) 404 nodeLit404 = true := by
  decide +kernel

/-- The packed pairings at the node `405`. -/
def nodeLit405 : ℕ := precomputed% 26775 0x1db1517e9cc1e444
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 405)
    (fun v ↦ residualKernel.profStage1 v 405) 405)

/-- The check of the node `405`. -/
theorem nodeLit405_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 405)
      (fun v ↦ residualKernel.profStage1 v 405) 405 nodeLit405 = true := by
  decide +kernel

/-- The packed pairings at the node `406`. -/
def nodeLit406 : ℕ := precomputed% 26775 0x6e1566b993a31a07
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 406)
    (fun v ↦ residualKernel.profStage1 v 406) 406)

/-- The check of the node `406`. -/
theorem nodeLit406_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 406)
      (fun v ↦ residualKernel.profStage1 v 406) 406 nodeLit406 = true := by
  decide +kernel

/-- The packed pairings at the node `407`. -/
def nodeLit407 : ℕ := precomputed% 26775 0x8cbeebfda35b5f21
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 407)
    (fun v ↦ residualKernel.profStage1 v 407) 407)

/-- The check of the node `407`. -/
theorem nodeLit407_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 407)
      (fun v ↦ residualKernel.profStage1 v 407) 407 nodeLit407 = true := by
  decide +kernel

/-- The packed pairings at the node `408`. -/
def nodeLit408 : ℕ := precomputed% 26775 0x081d165eb4661f6b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 408)
    (fun v ↦ residualKernel.profStage1 v 408) 408)

/-- The check of the node `408`. -/
theorem nodeLit408_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 408)
      (fun v ↦ residualKernel.profStage1 v 408) 408 nodeLit408 = true := by
  decide +kernel

/-- The packed pairings at the node `409`. -/
def nodeLit409 : ℕ := precomputed% 26775 0xbc2f81fa3f86d0d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 409)
    (fun v ↦ residualKernel.profStage1 v 409) 409)

/-- The check of the node `409`. -/
theorem nodeLit409_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 409)
      (fun v ↦ residualKernel.profStage1 v 409) 409 nodeLit409 = true := by
  decide +kernel

/-- The packed pairings at the node `410`. -/
def nodeLit410 : ℕ := precomputed% 26775 0x874effcd811b6a80
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 410)
    (fun v ↦ residualKernel.profStage1 v 410) 410)

/-- The check of the node `410`. -/
theorem nodeLit410_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 410)
      (fun v ↦ residualKernel.profStage1 v 410) 410 nodeLit410 = true := by
  decide +kernel

/-- The packed pairings at the node `411`. -/
def nodeLit411 : ℕ := precomputed% 26775 0xf828e7629aee96cf
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 411)
    (fun v ↦ residualKernel.profStage1 v 411) 411)

/-- The check of the node `411`. -/
theorem nodeLit411_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 411)
      (fun v ↦ residualKernel.profStage1 v 411) 411 nodeLit411 = true := by
  decide +kernel

/-- The packed pairings at the node `412`. -/
def nodeLit412 : ℕ := precomputed% 26775 0xc5d4831a6a489f90
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 412)
    (fun v ↦ residualKernel.profStage1 v 412) 412)

/-- The check of the node `412`. -/
theorem nodeLit412_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 412)
      (fun v ↦ residualKernel.profStage1 v 412) 412 nodeLit412 = true := by
  decide +kernel

/-- The packed pairings at the node `413`. -/
def nodeLit413 : ℕ := precomputed% 26775 0x1e6bfc7d5b36ab29
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 413)
    (fun v ↦ residualKernel.profStage1 v 413) 413)

/-- The check of the node `413`. -/
theorem nodeLit413_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 413)
      (fun v ↦ residualKernel.profStage1 v 413) 413 nodeLit413 = true := by
  decide +kernel

/-- The packed pairings at the node `414`. -/
def nodeLit414 : ℕ := precomputed% 26775 0x0f33cbd5c72b9cb6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 414)
    (fun v ↦ residualKernel.profStage1 v 414) 414)

/-- The check of the node `414`. -/
theorem nodeLit414_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 414)
      (fun v ↦ residualKernel.profStage1 v 414) 414 nodeLit414 = true := by
  decide +kernel

/-- The packed pairings at the node `415`. -/
def nodeLit415 : ℕ := precomputed% 26775 0x6c8cc3a39ad2e6ee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 415)
    (fun v ↦ residualKernel.profStage1 v 415) 415)

/-- The check of the node `415`. -/
theorem nodeLit415_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 415)
      (fun v ↦ residualKernel.profStage1 v 415) 415 nodeLit415 = true := by
  decide +kernel

/-- The packed pairings at the node `416`. -/
def nodeLit416 : ℕ := precomputed% 26775 0x84f9c8dac4d77f58
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 416)
    (fun v ↦ residualKernel.profStage1 v 416) 416)

/-- The check of the node `416`. -/
theorem nodeLit416_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 416)
      (fun v ↦ residualKernel.profStage1 v 416) 416 nodeLit416 = true := by
  decide +kernel

/-- The packed pairings at the node `417`. -/
def nodeLit417 : ℕ := precomputed% 26775 0xbd68e0dc5ff47de7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 417)
    (fun v ↦ residualKernel.profStage1 v 417) 417)

/-- The check of the node `417`. -/
theorem nodeLit417_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 417)
      (fun v ↦ residualKernel.profStage1 v 417) 417 nodeLit417 = true := by
  decide +kernel

/-- The packed pairings at the node `418`. -/
def nodeLit418 : ℕ := precomputed% 26775 0xa878ab6702afef64
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 418)
    (fun v ↦ residualKernel.profStage1 v 418) 418)

/-- The check of the node `418`. -/
theorem nodeLit418_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 418)
      (fun v ↦ residualKernel.profStage1 v 418) 418 nodeLit418 = true := by
  decide +kernel

/-- The packed pairings at the node `419`. -/
def nodeLit419 : ℕ := precomputed% 26775 0x8ae3772586c7866f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 419)
    (fun v ↦ residualKernel.profStage1 v 419) 419)

/-- The check of the node `419`. -/
theorem nodeLit419_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 419)
      (fun v ↦ residualKernel.profStage1 v 419) 419 nodeLit419 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
