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
# The residual pairings of the lower family at the nodes 600 to 614

For every node `j` of this range, `nodeLit600` to `nodeLit614` store the packed pairings of the 25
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

/-- The packed pairings at the node `600`. -/
def nodeLit600 : ℕ := precomputed% 26775 0xf48b46ae47264849
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 600)
    (fun v ↦ residualKernel.profStage1 v 600) 600)

/-- The check of the node `600`. -/
theorem nodeLit600_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 600)
      (fun v ↦ residualKernel.profStage1 v 600) 600 nodeLit600 = true := by
  decide +kernel

/-- The packed pairings at the node `601`. -/
def nodeLit601 : ℕ := precomputed% 26775 0x5abf0ff2d4097a73
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 601)
    (fun v ↦ residualKernel.profStage1 v 601) 601)

/-- The check of the node `601`. -/
theorem nodeLit601_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 601)
      (fun v ↦ residualKernel.profStage1 v 601) 601 nodeLit601 = true := by
  decide +kernel

/-- The packed pairings at the node `602`. -/
def nodeLit602 : ℕ := precomputed% 26775 0xca3166fa35e7b377
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 602)
    (fun v ↦ residualKernel.profStage1 v 602) 602)

/-- The check of the node `602`. -/
theorem nodeLit602_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 602)
      (fun v ↦ residualKernel.profStage1 v 602) 602 nodeLit602 = true := by
  decide +kernel

/-- The packed pairings at the node `603`. -/
def nodeLit603 : ℕ := precomputed% 26775 0x5d6d9b0053e92d89
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 603)
    (fun v ↦ residualKernel.profStage1 v 603) 603)

/-- The check of the node `603`. -/
theorem nodeLit603_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 603)
      (fun v ↦ residualKernel.profStage1 v 603) 603 nodeLit603 = true := by
  decide +kernel

/-- The packed pairings at the node `604`. -/
def nodeLit604 : ℕ := precomputed% 26775 0x08765030daae605f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 604)
    (fun v ↦ residualKernel.profStage1 v 604) 604)

/-- The check of the node `604`. -/
theorem nodeLit604_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 604)
      (fun v ↦ residualKernel.profStage1 v 604) 604 nodeLit604 = true := by
  decide +kernel

/-- The packed pairings at the node `605`. -/
def nodeLit605 : ℕ := precomputed% 26775 0x16d8f22858af790a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 605)
    (fun v ↦ residualKernel.profStage1 v 605) 605)

/-- The check of the node `605`. -/
theorem nodeLit605_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 605)
      (fun v ↦ residualKernel.profStage1 v 605) 605 nodeLit605 = true := by
  decide +kernel

/-- The packed pairings at the node `606`. -/
def nodeLit606 : ℕ := precomputed% 26775 0xc07f5624ce075d0a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 606)
    (fun v ↦ residualKernel.profStage1 v 606) 606)

/-- The check of the node `606`. -/
theorem nodeLit606_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 606)
      (fun v ↦ residualKernel.profStage1 v 606) 606 nodeLit606 = true := by
  decide +kernel

/-- The packed pairings at the node `607`. -/
def nodeLit607 : ℕ := precomputed% 26775 0x5f9baaa8a3bcba22
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 607)
    (fun v ↦ residualKernel.profStage1 v 607) 607)

/-- The check of the node `607`. -/
theorem nodeLit607_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 607)
      (fun v ↦ residualKernel.profStage1 v 607) 607 nodeLit607 = true := by
  decide +kernel

/-- The packed pairings at the node `608`. -/
def nodeLit608 : ℕ := precomputed% 26775 0x82dfa2ee850febf8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 608)
    (fun v ↦ residualKernel.profStage1 v 608) 608)

/-- The check of the node `608`. -/
theorem nodeLit608_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 608)
      (fun v ↦ residualKernel.profStage1 v 608) 608 nodeLit608 = true := by
  decide +kernel

/-- The packed pairings at the node `609`. -/
def nodeLit609 : ℕ := precomputed% 26775 0xa01037c7acebfd81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 609)
    (fun v ↦ residualKernel.profStage1 v 609) 609)

/-- The check of the node `609`. -/
theorem nodeLit609_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 609)
      (fun v ↦ residualKernel.profStage1 v 609) 609 nodeLit609 = true := by
  decide +kernel

/-- The packed pairings at the node `610`. -/
def nodeLit610 : ℕ := precomputed% 26775 0xe9a8aaf1b6e4edf1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 610)
    (fun v ↦ residualKernel.profStage1 v 610) 610)

/-- The check of the node `610`. -/
theorem nodeLit610_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 610)
      (fun v ↦ residualKernel.profStage1 v 610) 610 nodeLit610 = true := by
  decide +kernel

/-- The packed pairings at the node `611`. -/
def nodeLit611 : ℕ := precomputed% 26775 0x0ed7d6076b0ad999
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 611)
    (fun v ↦ residualKernel.profStage1 v 611) 611)

/-- The check of the node `611`. -/
theorem nodeLit611_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 611)
      (fun v ↦ residualKernel.profStage1 v 611) 611 nodeLit611 = true := by
  decide +kernel

/-- The packed pairings at the node `612`. -/
def nodeLit612 : ℕ := precomputed% 26775 0x45928b60e13332ef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 612)
    (fun v ↦ residualKernel.profStage1 v 612) 612)

/-- The check of the node `612`. -/
theorem nodeLit612_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 612)
      (fun v ↦ residualKernel.profStage1 v 612) 612 nodeLit612 = true := by
  decide +kernel

/-- The packed pairings at the node `613`. -/
def nodeLit613 : ℕ := precomputed% 26775 0x84e65520b46d61d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 613)
    (fun v ↦ residualKernel.profStage1 v 613) 613)

/-- The check of the node `613`. -/
theorem nodeLit613_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 613)
      (fun v ↦ residualKernel.profStage1 v 613) 613 nodeLit613 = true := by
  decide +kernel

/-- The packed pairings at the node `614`. -/
def nodeLit614 : ℕ := precomputed% 26775 0xaa96666ef21abab5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 614)
    (fun v ↦ residualKernel.profStage1 v 614) 614)

/-- The check of the node `614`. -/
theorem nodeLit614_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 614)
      (fun v ↦ residualKernel.profStage1 v 614) 614 nodeLit614 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
