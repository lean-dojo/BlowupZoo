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
# The residual pairings of the upper family at the nodes 735 to 749

For every node `j` of this range, `nodeLit735` to `nodeLit749` store the packed pairings of the 25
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

/-- The packed pairings at the node `735`. -/
def nodeLit735 : ℕ := precomputed% 26775 0x1b62378e6e79609d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 735)
    (fun v ↦ residualKernel.profStage1 v 735) 735)

/-- The check of the node `735`. -/
theorem nodeLit735_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 735)
      (fun v ↦ residualKernel.profStage1 v 735) 735 nodeLit735 = true := by
  decide +kernel

/-- The packed pairings at the node `736`. -/
def nodeLit736 : ℕ := precomputed% 26775 0x4ea6ccb5ea9fc310
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 736)
    (fun v ↦ residualKernel.profStage1 v 736) 736)

/-- The check of the node `736`. -/
theorem nodeLit736_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 736)
      (fun v ↦ residualKernel.profStage1 v 736) 736 nodeLit736 = true := by
  decide +kernel

/-- The packed pairings at the node `737`. -/
def nodeLit737 : ℕ := precomputed% 26775 0x803df47bebcea157
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 737)
    (fun v ↦ residualKernel.profStage1 v 737) 737)

/-- The check of the node `737`. -/
theorem nodeLit737_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 737)
      (fun v ↦ residualKernel.profStage1 v 737) 737 nodeLit737 = true := by
  decide +kernel

/-- The packed pairings at the node `738`. -/
def nodeLit738 : ℕ := precomputed% 26775 0x02984db983a110bd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 738)
    (fun v ↦ residualKernel.profStage1 v 738) 738)

/-- The check of the node `738`. -/
theorem nodeLit738_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 738)
      (fun v ↦ residualKernel.profStage1 v 738) 738 nodeLit738 = true := by
  decide +kernel

/-- The packed pairings at the node `739`. -/
def nodeLit739 : ℕ := precomputed% 26775 0x4fa67ac51c15e68d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 739)
    (fun v ↦ residualKernel.profStage1 v 739) 739)

/-- The check of the node `739`. -/
theorem nodeLit739_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 739)
      (fun v ↦ residualKernel.profStage1 v 739) 739 nodeLit739 = true := by
  decide +kernel

/-- The packed pairings at the node `740`. -/
def nodeLit740 : ℕ := precomputed% 26775 0xadbfcaa2851d6394
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 740)
    (fun v ↦ residualKernel.profStage1 v 740) 740)

/-- The check of the node `740`. -/
theorem nodeLit740_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 740)
      (fun v ↦ residualKernel.profStage1 v 740) 740 nodeLit740 = true := by
  decide +kernel

/-- The packed pairings at the node `741`. -/
def nodeLit741 : ℕ := precomputed% 26775 0x1f95a772a918bca2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 741)
    (fun v ↦ residualKernel.profStage1 v 741) 741)

/-- The check of the node `741`. -/
theorem nodeLit741_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 741)
      (fun v ↦ residualKernel.profStage1 v 741) 741 nodeLit741 = true := by
  decide +kernel

/-- The packed pairings at the node `742`. -/
def nodeLit742 : ℕ := precomputed% 26775 0x50df90d7d41fa894
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 742)
    (fun v ↦ residualKernel.profStage1 v 742) 742)

/-- The check of the node `742`. -/
theorem nodeLit742_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 742)
      (fun v ↦ residualKernel.profStage1 v 742) 742 nodeLit742 = true := by
  decide +kernel

/-- The packed pairings at the node `743`. -/
def nodeLit743 : ℕ := precomputed% 26775 0x8f5e33e6b4173540
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 743)
    (fun v ↦ residualKernel.profStage1 v 743) 743)

/-- The check of the node `743`. -/
theorem nodeLit743_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 743)
      (fun v ↦ residualKernel.profStage1 v 743) 743 nodeLit743 = true := by
  decide +kernel

/-- The packed pairings at the node `744`. -/
def nodeLit744 : ℕ := precomputed% 26775 0xfa19f2e8ee54ec77
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 744)
    (fun v ↦ residualKernel.profStage1 v 744) 744)

/-- The check of the node `744`. -/
theorem nodeLit744_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 744)
      (fun v ↦ residualKernel.profStage1 v 744) 744 nodeLit744 = true := by
  decide +kernel

/-- The packed pairings at the node `745`. -/
def nodeLit745 : ℕ := precomputed% 26775 0x1ca42a4778effbeb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 745)
    (fun v ↦ residualKernel.profStage1 v 745) 745)

/-- The check of the node `745`. -/
theorem nodeLit745_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 745)
      (fun v ↦ residualKernel.profStage1 v 745) 745 nodeLit745 = true := by
  decide +kernel

/-- The packed pairings at the node `746`. -/
def nodeLit746 : ℕ := precomputed% 26775 0x4aefb2405ba71300
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 746)
    (fun v ↦ residualKernel.profStage1 v 746) 746)

/-- The check of the node `746`. -/
theorem nodeLit746_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 746)
      (fun v ↦ residualKernel.profStage1 v 746) 746 nodeLit746 = true := by
  decide +kernel

/-- The packed pairings at the node `747`. -/
def nodeLit747 : ℕ := precomputed% 26775 0x43cd0e72461bf70b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 747)
    (fun v ↦ residualKernel.profStage1 v 747) 747)

/-- The check of the node `747`. -/
theorem nodeLit747_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 747)
      (fun v ↦ residualKernel.profStage1 v 747) 747 nodeLit747 = true := by
  decide +kernel

/-- The packed pairings at the node `748`. -/
def nodeLit748 : ℕ := precomputed% 26775 0x57fcc42e90d30bdc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 748)
    (fun v ↦ residualKernel.profStage1 v 748) 748)

/-- The check of the node `748`. -/
theorem nodeLit748_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 748)
      (fun v ↦ residualKernel.profStage1 v 748) 748 nodeLit748 = true := by
  decide +kernel

/-- The packed pairings at the node `749`. -/
def nodeLit749 : ℕ := precomputed% 26775 0xb34f22586746449a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 749)
    (fun v ↦ residualKernel.profStage1 v 749) 749)

/-- The check of the node `749`. -/
theorem nodeLit749_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 749)
      (fun v ↦ residualKernel.profStage1 v 749) 749 nodeLit749 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
