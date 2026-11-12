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
# The residual pairings of the upper family at the nodes 825 to 839

For every node `j` of this range, `nodeLit825` to `nodeLit839` store the packed pairings of the 25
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

/-- The packed pairings at the node `825`. -/
def nodeLit825 : ℕ := precomputed% 26775 0xed0218e2a911541c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 825)
    (fun v ↦ residualKernel.profStage1 v 825) 825)

/-- The check of the node `825`. -/
theorem nodeLit825_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 825)
      (fun v ↦ residualKernel.profStage1 v 825) 825 nodeLit825 = true := by
  decide +kernel

/-- The packed pairings at the node `826`. -/
def nodeLit826 : ℕ := precomputed% 26775 0x4ec2c2d99b1d3844
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 826)
    (fun v ↦ residualKernel.profStage1 v 826) 826)

/-- The check of the node `826`. -/
theorem nodeLit826_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 826)
      (fun v ↦ residualKernel.profStage1 v 826) 826 nodeLit826 = true := by
  decide +kernel

/-- The packed pairings at the node `827`. -/
def nodeLit827 : ℕ := precomputed% 26775 0xa5bb404b8fd5ff5d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 827)
    (fun v ↦ residualKernel.profStage1 v 827) 827)

/-- The check of the node `827`. -/
theorem nodeLit827_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 827)
      (fun v ↦ residualKernel.profStage1 v 827) 827 nodeLit827 = true := by
  decide +kernel

/-- The packed pairings at the node `828`. -/
def nodeLit828 : ℕ := precomputed% 26775 0x03ec56689642954c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 828)
    (fun v ↦ residualKernel.profStage1 v 828) 828)

/-- The check of the node `828`. -/
theorem nodeLit828_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 828)
      (fun v ↦ residualKernel.profStage1 v 828) 828 nodeLit828 = true := by
  decide +kernel

/-- The packed pairings at the node `829`. -/
def nodeLit829 : ℕ := precomputed% 26775 0xd857cce4f062552d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 829)
    (fun v ↦ residualKernel.profStage1 v 829) 829)

/-- The check of the node `829`. -/
theorem nodeLit829_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 829)
      (fun v ↦ residualKernel.profStage1 v 829) 829 nodeLit829 = true := by
  decide +kernel

/-- The packed pairings at the node `830`. -/
def nodeLit830 : ℕ := precomputed% 26775 0x7d01d3fb7d62e7a6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 830)
    (fun v ↦ residualKernel.profStage1 v 830) 830)

/-- The check of the node `830`. -/
theorem nodeLit830_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 830)
      (fun v ↦ residualKernel.profStage1 v 830) 830 nodeLit830 = true := by
  decide +kernel

/-- The packed pairings at the node `831`. -/
def nodeLit831 : ℕ := precomputed% 26775 0xfc817a3492002467
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 831)
    (fun v ↦ residualKernel.profStage1 v 831) 831)

/-- The check of the node `831`. -/
theorem nodeLit831_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 831)
      (fun v ↦ residualKernel.profStage1 v 831) 831 nodeLit831 = true := by
  decide +kernel

/-- The packed pairings at the node `832`. -/
def nodeLit832 : ℕ := precomputed% 26775 0x29bb1490e8cfa3d9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 832)
    (fun v ↦ residualKernel.profStage1 v 832) 832)

/-- The check of the node `832`. -/
theorem nodeLit832_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 832)
      (fun v ↦ residualKernel.profStage1 v 832) 832 nodeLit832 = true := by
  decide +kernel

/-- The packed pairings at the node `833`. -/
def nodeLit833 : ℕ := precomputed% 26775 0xfbe6fbec9f880a36
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 833)
    (fun v ↦ residualKernel.profStage1 v 833) 833)

/-- The check of the node `833`. -/
theorem nodeLit833_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 833)
      (fun v ↦ residualKernel.profStage1 v 833) 833 nodeLit833 = true := by
  decide +kernel

/-- The packed pairings at the node `834`. -/
def nodeLit834 : ℕ := precomputed% 26775 0xbbec411077eadc90
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 834)
    (fun v ↦ residualKernel.profStage1 v 834) 834)

/-- The check of the node `834`. -/
theorem nodeLit834_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 834)
      (fun v ↦ residualKernel.profStage1 v 834) 834 nodeLit834 = true := by
  decide +kernel

/-- The packed pairings at the node `835`. -/
def nodeLit835 : ℕ := precomputed% 26775 0xdb7112378822dff3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 835)
    (fun v ↦ residualKernel.profStage1 v 835) 835)

/-- The check of the node `835`. -/
theorem nodeLit835_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 835)
      (fun v ↦ residualKernel.profStage1 v 835) 835 nodeLit835 = true := by
  decide +kernel

/-- The packed pairings at the node `836`. -/
def nodeLit836 : ℕ := precomputed% 26775 0x16529e5431ebcf02
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 836)
    (fun v ↦ residualKernel.profStage1 v 836) 836)

/-- The check of the node `836`. -/
theorem nodeLit836_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 836)
      (fun v ↦ residualKernel.profStage1 v 836) 836 nodeLit836 = true := by
  decide +kernel

/-- The packed pairings at the node `837`. -/
def nodeLit837 : ℕ := precomputed% 26775 0xe72b2315d4ea8ea1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 837)
    (fun v ↦ residualKernel.profStage1 v 837) 837)

/-- The check of the node `837`. -/
theorem nodeLit837_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 837)
      (fun v ↦ residualKernel.profStage1 v 837) 837 nodeLit837 = true := by
  decide +kernel

/-- The packed pairings at the node `838`. -/
def nodeLit838 : ℕ := precomputed% 26775 0x217ed6463ec288a9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 838)
    (fun v ↦ residualKernel.profStage1 v 838) 838)

/-- The check of the node `838`. -/
theorem nodeLit838_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 838)
      (fun v ↦ residualKernel.profStage1 v 838) 838 nodeLit838 = true := by
  decide +kernel

/-- The packed pairings at the node `839`. -/
def nodeLit839 : ℕ := precomputed% 26775 0xb7ee36011e38bd7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 839)
    (fun v ↦ residualKernel.profStage1 v 839) 839)

/-- The check of the node `839`. -/
theorem nodeLit839_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 839)
      (fun v ↦ residualKernel.profStage1 v 839) 839 nodeLit839 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
