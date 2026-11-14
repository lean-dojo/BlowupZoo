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
# The residual pairings of the upper family at the nodes 795 to 809

For every node `j` of this range, `nodeLit795` to `nodeLit809` store the packed pairings of the 25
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

/-- The packed pairings at the node `795`. -/
def nodeLit795 : ℕ := precomputed% 26775 0x3ffce04464af2226
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 795)
    (fun v ↦ residualKernel.profStage1 v 795) 795)

/-- The check of the node `795`. -/
theorem nodeLit795_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 795)
      (fun v ↦ residualKernel.profStage1 v 795) 795 nodeLit795 = true := by
  decide +kernel

/-- The packed pairings at the node `796`. -/
def nodeLit796 : ℕ := precomputed% 26775 0x6379aafc3917fb36
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 796)
    (fun v ↦ residualKernel.profStage1 v 796) 796)

/-- The check of the node `796`. -/
theorem nodeLit796_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 796)
      (fun v ↦ residualKernel.profStage1 v 796) 796 nodeLit796 = true := by
  decide +kernel

/-- The packed pairings at the node `797`. -/
def nodeLit797 : ℕ := precomputed% 26775 0xd02e8c46707352c2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 797)
    (fun v ↦ residualKernel.profStage1 v 797) 797)

/-- The check of the node `797`. -/
theorem nodeLit797_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 797)
      (fun v ↦ residualKernel.profStage1 v 797) 797 nodeLit797 = true := by
  decide +kernel

/-- The packed pairings at the node `798`. -/
def nodeLit798 : ℕ := precomputed% 26775 0xdfc0b357a673c5f4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 798)
    (fun v ↦ residualKernel.profStage1 v 798) 798)

/-- The check of the node `798`. -/
theorem nodeLit798_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 798)
      (fun v ↦ residualKernel.profStage1 v 798) 798 nodeLit798 = true := by
  decide +kernel

/-- The packed pairings at the node `799`. -/
def nodeLit799 : ℕ := precomputed% 26775 0xace7745cddf94ebc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 799)
    (fun v ↦ residualKernel.profStage1 v 799) 799)

/-- The check of the node `799`. -/
theorem nodeLit799_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 799)
      (fun v ↦ residualKernel.profStage1 v 799) 799 nodeLit799 = true := by
  decide +kernel

/-- The packed pairings at the node `800`. -/
def nodeLit800 : ℕ := precomputed% 26775 0x02fcc5795795a44a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 800)
    (fun v ↦ residualKernel.profStage1 v 800) 800)

/-- The check of the node `800`. -/
theorem nodeLit800_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 800)
      (fun v ↦ residualKernel.profStage1 v 800) 800 nodeLit800 = true := by
  decide +kernel

/-- The packed pairings at the node `801`. -/
def nodeLit801 : ℕ := precomputed% 26775 0xffe982c6937f4ef9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 801)
    (fun v ↦ residualKernel.profStage1 v 801) 801)

/-- The check of the node `801`. -/
theorem nodeLit801_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 801)
      (fun v ↦ residualKernel.profStage1 v 801) 801 nodeLit801 = true := by
  decide +kernel

/-- The packed pairings at the node `802`. -/
def nodeLit802 : ℕ := precomputed% 26775 0xe5166cbe70601e52
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 802)
    (fun v ↦ residualKernel.profStage1 v 802) 802)

/-- The check of the node `802`. -/
theorem nodeLit802_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 802)
      (fun v ↦ residualKernel.profStage1 v 802) 802 nodeLit802 = true := by
  decide +kernel

/-- The packed pairings at the node `803`. -/
def nodeLit803 : ℕ := precomputed% 26775 0xc22f526fc36fb60e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 803)
    (fun v ↦ residualKernel.profStage1 v 803) 803)

/-- The check of the node `803`. -/
theorem nodeLit803_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 803)
      (fun v ↦ residualKernel.profStage1 v 803) 803 nodeLit803 = true := by
  decide +kernel

/-- The packed pairings at the node `804`. -/
def nodeLit804 : ℕ := precomputed% 26775 0xcd659948047af0c3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 804)
    (fun v ↦ residualKernel.profStage1 v 804) 804)

/-- The check of the node `804`. -/
theorem nodeLit804_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 804)
      (fun v ↦ residualKernel.profStage1 v 804) 804 nodeLit804 = true := by
  decide +kernel

/-- The packed pairings at the node `805`. -/
def nodeLit805 : ℕ := precomputed% 26775 0x8b3f336fc6babb0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 805)
    (fun v ↦ residualKernel.profStage1 v 805) 805)

/-- The check of the node `805`. -/
theorem nodeLit805_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 805)
      (fun v ↦ residualKernel.profStage1 v 805) 805 nodeLit805 = true := by
  decide +kernel

/-- The packed pairings at the node `806`. -/
def nodeLit806 : ℕ := precomputed% 26775 0xb28cfbb59fe2c855
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 806)
    (fun v ↦ residualKernel.profStage1 v 806) 806)

/-- The check of the node `806`. -/
theorem nodeLit806_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 806)
      (fun v ↦ residualKernel.profStage1 v 806) 806 nodeLit806 = true := by
  decide +kernel

/-- The packed pairings at the node `807`. -/
def nodeLit807 : ℕ := precomputed% 26775 0x60c925e7171a12e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 807)
    (fun v ↦ residualKernel.profStage1 v 807) 807)

/-- The check of the node `807`. -/
theorem nodeLit807_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 807)
      (fun v ↦ residualKernel.profStage1 v 807) 807 nodeLit807 = true := by
  decide +kernel

/-- The packed pairings at the node `808`. -/
def nodeLit808 : ℕ := precomputed% 26775 0x4418103df4cfa1ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 808)
    (fun v ↦ residualKernel.profStage1 v 808) 808)

/-- The check of the node `808`. -/
theorem nodeLit808_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 808)
      (fun v ↦ residualKernel.profStage1 v 808) 808 nodeLit808 = true := by
  decide +kernel

/-- The packed pairings at the node `809`. -/
def nodeLit809 : ℕ := precomputed% 26775 0x04568a42c3ef302f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 809)
    (fun v ↦ residualKernel.profStage1 v 809) 809)

/-- The check of the node `809`. -/
theorem nodeLit809_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 809)
      (fun v ↦ residualKernel.profStage1 v 809) 809 nodeLit809 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
