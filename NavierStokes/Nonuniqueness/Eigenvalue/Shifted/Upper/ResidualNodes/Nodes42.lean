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
# The residual pairings of the upper family at the nodes 630 to 644

For every node `j` of this range, `nodeLit630` to `nodeLit644` store the packed pairings of the 25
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

/-- The packed pairings at the node `630`. -/
def nodeLit630 : ℕ := precomputed% 26775 0x24ea2db57980e87f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 630)
    (fun v ↦ residualKernel.profStage1 v 630) 630)

/-- The check of the node `630`. -/
theorem nodeLit630_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 630)
      (fun v ↦ residualKernel.profStage1 v 630) 630 nodeLit630 = true := by
  decide +kernel

/-- The packed pairings at the node `631`. -/
def nodeLit631 : ℕ := precomputed% 26775 0x1ba2ab14ca3abe31
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 631)
    (fun v ↦ residualKernel.profStage1 v 631) 631)

/-- The check of the node `631`. -/
theorem nodeLit631_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 631)
      (fun v ↦ residualKernel.profStage1 v 631) 631 nodeLit631 = true := by
  decide +kernel

/-- The packed pairings at the node `632`. -/
def nodeLit632 : ℕ := precomputed% 26775 0xf1b41ee7776a1b7c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 632)
    (fun v ↦ residualKernel.profStage1 v 632) 632)

/-- The check of the node `632`. -/
theorem nodeLit632_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 632)
      (fun v ↦ residualKernel.profStage1 v 632) 632 nodeLit632 = true := by
  decide +kernel

/-- The packed pairings at the node `633`. -/
def nodeLit633 : ℕ := precomputed% 26775 0x938d3c894ea24b35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 633)
    (fun v ↦ residualKernel.profStage1 v 633) 633)

/-- The check of the node `633`. -/
theorem nodeLit633_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 633)
      (fun v ↦ residualKernel.profStage1 v 633) 633 nodeLit633 = true := by
  decide +kernel

/-- The packed pairings at the node `634`. -/
def nodeLit634 : ℕ := precomputed% 26775 0x5efa2241edc53847
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 634)
    (fun v ↦ residualKernel.profStage1 v 634) 634)

/-- The check of the node `634`. -/
theorem nodeLit634_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 634)
      (fun v ↦ residualKernel.profStage1 v 634) 634 nodeLit634 = true := by
  decide +kernel

/-- The packed pairings at the node `635`. -/
def nodeLit635 : ℕ := precomputed% 26775 0x29ffcc31a944792d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 635)
    (fun v ↦ residualKernel.profStage1 v 635) 635)

/-- The check of the node `635`. -/
theorem nodeLit635_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 635)
      (fun v ↦ residualKernel.profStage1 v 635) 635 nodeLit635 = true := by
  decide +kernel

/-- The packed pairings at the node `636`. -/
def nodeLit636 : ℕ := precomputed% 26775 0x2ac86c45c35371e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 636)
    (fun v ↦ residualKernel.profStage1 v 636) 636)

/-- The check of the node `636`. -/
theorem nodeLit636_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 636)
      (fun v ↦ residualKernel.profStage1 v 636) 636 nodeLit636 = true := by
  decide +kernel

/-- The packed pairings at the node `637`. -/
def nodeLit637 : ℕ := precomputed% 26775 0x9c99f8148dd77538
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 637)
    (fun v ↦ residualKernel.profStage1 v 637) 637)

/-- The check of the node `637`. -/
theorem nodeLit637_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 637)
      (fun v ↦ residualKernel.profStage1 v 637) 637 nodeLit637 = true := by
  decide +kernel

/-- The packed pairings at the node `638`. -/
def nodeLit638 : ℕ := precomputed% 26775 0xaadce28f7ec829e1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 638)
    (fun v ↦ residualKernel.profStage1 v 638) 638)

/-- The check of the node `638`. -/
theorem nodeLit638_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 638)
      (fun v ↦ residualKernel.profStage1 v 638) 638 nodeLit638 = true := by
  decide +kernel

/-- The packed pairings at the node `639`. -/
def nodeLit639 : ℕ := precomputed% 26775 0x302d16bf2e0510e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 639)
    (fun v ↦ residualKernel.profStage1 v 639) 639)

/-- The check of the node `639`. -/
theorem nodeLit639_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 639)
      (fun v ↦ residualKernel.profStage1 v 639) 639 nodeLit639 = true := by
  decide +kernel

/-- The packed pairings at the node `640`. -/
def nodeLit640 : ℕ := precomputed% 26775 0xd074d1a8971081e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 640)
    (fun v ↦ residualKernel.profStage1 v 640) 640)

/-- The check of the node `640`. -/
theorem nodeLit640_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 640)
      (fun v ↦ residualKernel.profStage1 v 640) 640 nodeLit640 = true := by
  decide +kernel

/-- The packed pairings at the node `641`. -/
def nodeLit641 : ℕ := precomputed% 26775 0xa1923f9ae473602d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 641)
    (fun v ↦ residualKernel.profStage1 v 641) 641)

/-- The check of the node `641`. -/
theorem nodeLit641_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 641)
      (fun v ↦ residualKernel.profStage1 v 641) 641 nodeLit641 = true := by
  decide +kernel

/-- The packed pairings at the node `642`. -/
def nodeLit642 : ℕ := precomputed% 26775 0x233b57f29e30e4d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 642)
    (fun v ↦ residualKernel.profStage1 v 642) 642)

/-- The check of the node `642`. -/
theorem nodeLit642_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 642)
      (fun v ↦ residualKernel.profStage1 v 642) 642 nodeLit642 = true := by
  decide +kernel

/-- The packed pairings at the node `643`. -/
def nodeLit643 : ℕ := precomputed% 26775 0xd4f2c459ac742731
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 643)
    (fun v ↦ residualKernel.profStage1 v 643) 643)

/-- The check of the node `643`. -/
theorem nodeLit643_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 643)
      (fun v ↦ residualKernel.profStage1 v 643) 643 nodeLit643 = true := by
  decide +kernel

/-- The packed pairings at the node `644`. -/
def nodeLit644 : ℕ := precomputed% 26775 0x07e9ed4bd38dd17d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 644)
    (fun v ↦ residualKernel.profStage1 v 644) 644)

/-- The check of the node `644`. -/
theorem nodeLit644_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 644)
      (fun v ↦ residualKernel.profStage1 v 644) 644 nodeLit644 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
