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
# The residual pairings of the lower family at the nodes 1800 to 1806

For every node `j` of this range, `nodeLit1800` to `nodeLit1806` store the packed pairings of the 25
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

/-- The packed pairings at the node `1800`. -/
def nodeLit1800 : ℕ := precomputed% 26775 0xd8f0fc837b4bd478
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1800)
    (fun v ↦ residualKernel.profStage1 v 1800) 1800)

/-- The check of the node `1800`. -/
theorem nodeLit1800_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1800)
      (fun v ↦ residualKernel.profStage1 v 1800) 1800 nodeLit1800 = true := by
  decide +kernel

/-- The packed pairings at the node `1801`. -/
def nodeLit1801 : ℕ := precomputed% 26775 0x9d1410562b624bc9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1801)
    (fun v ↦ residualKernel.profStage1 v 1801) 1801)

/-- The check of the node `1801`. -/
theorem nodeLit1801_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1801)
      (fun v ↦ residualKernel.profStage1 v 1801) 1801 nodeLit1801 = true := by
  decide +kernel

/-- The packed pairings at the node `1802`. -/
def nodeLit1802 : ℕ := precomputed% 26775 0x1c89629a39509ee3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1802)
    (fun v ↦ residualKernel.profStage1 v 1802) 1802)

/-- The check of the node `1802`. -/
theorem nodeLit1802_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1802)
      (fun v ↦ residualKernel.profStage1 v 1802) 1802 nodeLit1802 = true := by
  decide +kernel

/-- The packed pairings at the node `1803`. -/
def nodeLit1803 : ℕ := precomputed% 26775 0xb0341983fa0f716a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1803)
    (fun v ↦ residualKernel.profStage1 v 1803) 1803)

/-- The check of the node `1803`. -/
theorem nodeLit1803_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1803)
      (fun v ↦ residualKernel.profStage1 v 1803) 1803 nodeLit1803 = true := by
  decide +kernel

/-- The packed pairings at the node `1804`. -/
def nodeLit1804 : ℕ := precomputed% 26775 0xf0778d07c2d9eb9c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1804)
    (fun v ↦ residualKernel.profStage1 v 1804) 1804)

/-- The check of the node `1804`. -/
theorem nodeLit1804_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1804)
      (fun v ↦ residualKernel.profStage1 v 1804) 1804 nodeLit1804 = true := by
  decide +kernel

/-- The packed pairings at the node `1805`. -/
def nodeLit1805 : ℕ := precomputed% 26775 0x9bb1ce9c0ded24cd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1805)
    (fun v ↦ residualKernel.profStage1 v 1805) 1805)

/-- The check of the node `1805`. -/
theorem nodeLit1805_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1805)
      (fun v ↦ residualKernel.profStage1 v 1805) 1805 nodeLit1805 = true := by
  decide +kernel

/-- The packed pairings at the node `1806`. -/
def nodeLit1806 : ℕ := precomputed% 26775 0xaa28d75db4e201c0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1806)
    (fun v ↦ residualKernel.profStage1 v 1806) 1806)

/-- The check of the node `1806`. -/
theorem nodeLit1806_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1806)
      (fun v ↦ residualKernel.profStage1 v 1806) 1806 nodeLit1806 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
