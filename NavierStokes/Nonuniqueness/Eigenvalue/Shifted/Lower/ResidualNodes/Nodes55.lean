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
# The residual pairings of the lower family at the nodes 825 to 839

For every node `j` of this range, `nodeLit825` to `nodeLit839` store the packed pairings of the 25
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

/-- The packed pairings at the node `825`. -/
def nodeLit825 : ℕ := precomputed% 26775 0x59407ad0d0e75900
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 825)
    (fun v ↦ residualKernel.profStage1 v 825) 825)

/-- The check of the node `825`. -/
theorem nodeLit825_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 825)
      (fun v ↦ residualKernel.profStage1 v 825) 825 nodeLit825 = true := by
  decide +kernel

/-- The packed pairings at the node `826`. -/
def nodeLit826 : ℕ := precomputed% 26775 0x91f60a7335658bcb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 826)
    (fun v ↦ residualKernel.profStage1 v 826) 826)

/-- The check of the node `826`. -/
theorem nodeLit826_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 826)
      (fun v ↦ residualKernel.profStage1 v 826) 826 nodeLit826 = true := by
  decide +kernel

/-- The packed pairings at the node `827`. -/
def nodeLit827 : ℕ := precomputed% 26775 0x9f5b3c9e67033270
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 827)
    (fun v ↦ residualKernel.profStage1 v 827) 827)

/-- The check of the node `827`. -/
theorem nodeLit827_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 827)
      (fun v ↦ residualKernel.profStage1 v 827) 827 nodeLit827 = true := by
  decide +kernel

/-- The packed pairings at the node `828`. -/
def nodeLit828 : ℕ := precomputed% 26775 0x3c2bbabb727263a7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 828)
    (fun v ↦ residualKernel.profStage1 v 828) 828)

/-- The check of the node `828`. -/
theorem nodeLit828_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 828)
      (fun v ↦ residualKernel.profStage1 v 828) 828 nodeLit828 = true := by
  decide +kernel

/-- The packed pairings at the node `829`. -/
def nodeLit829 : ℕ := precomputed% 26775 0x15bb2db3fb79ab2a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 829)
    (fun v ↦ residualKernel.profStage1 v 829) 829)

/-- The check of the node `829`. -/
theorem nodeLit829_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 829)
      (fun v ↦ residualKernel.profStage1 v 829) 829 nodeLit829 = true := by
  decide +kernel

/-- The packed pairings at the node `830`. -/
def nodeLit830 : ℕ := precomputed% 26775 0xbaf129a01ec20bca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 830)
    (fun v ↦ residualKernel.profStage1 v 830) 830)

/-- The check of the node `830`. -/
theorem nodeLit830_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 830)
      (fun v ↦ residualKernel.profStage1 v 830) 830 nodeLit830 = true := by
  decide +kernel

/-- The packed pairings at the node `831`. -/
def nodeLit831 : ℕ := precomputed% 26775 0x7b668595bc20dcbd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 831)
    (fun v ↦ residualKernel.profStage1 v 831) 831)

/-- The check of the node `831`. -/
theorem nodeLit831_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 831)
      (fun v ↦ residualKernel.profStage1 v 831) 831 nodeLit831 = true := by
  decide +kernel

/-- The packed pairings at the node `832`. -/
def nodeLit832 : ℕ := precomputed% 26775 0xe04c48ef3486a841
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 832)
    (fun v ↦ residualKernel.profStage1 v 832) 832)

/-- The check of the node `832`. -/
theorem nodeLit832_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 832)
      (fun v ↦ residualKernel.profStage1 v 832) 832 nodeLit832 = true := by
  decide +kernel

/-- The packed pairings at the node `833`. -/
def nodeLit833 : ℕ := precomputed% 26775 0x05ecd0bacccc6b97
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 833)
    (fun v ↦ residualKernel.profStage1 v 833) 833)

/-- The check of the node `833`. -/
theorem nodeLit833_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 833)
      (fun v ↦ residualKernel.profStage1 v 833) 833 nodeLit833 = true := by
  decide +kernel

/-- The packed pairings at the node `834`. -/
def nodeLit834 : ℕ := precomputed% 26775 0xd88b8815f3469787
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 834)
    (fun v ↦ residualKernel.profStage1 v 834) 834)

/-- The check of the node `834`. -/
theorem nodeLit834_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 834)
      (fun v ↦ residualKernel.profStage1 v 834) 834 nodeLit834 = true := by
  decide +kernel

/-- The packed pairings at the node `835`. -/
def nodeLit835 : ℕ := precomputed% 26775 0x8e0dacba98e0e23e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 835)
    (fun v ↦ residualKernel.profStage1 v 835) 835)

/-- The check of the node `835`. -/
theorem nodeLit835_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 835)
      (fun v ↦ residualKernel.profStage1 v 835) 835 nodeLit835 = true := by
  decide +kernel

/-- The packed pairings at the node `836`. -/
def nodeLit836 : ℕ := precomputed% 26775 0xccc05bced56b0bb4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 836)
    (fun v ↦ residualKernel.profStage1 v 836) 836)

/-- The check of the node `836`. -/
theorem nodeLit836_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 836)
      (fun v ↦ residualKernel.profStage1 v 836) 836 nodeLit836 = true := by
  decide +kernel

/-- The packed pairings at the node `837`. -/
def nodeLit837 : ℕ := precomputed% 26775 0x188260f3ed714209
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 837)
    (fun v ↦ residualKernel.profStage1 v 837) 837)

/-- The check of the node `837`. -/
theorem nodeLit837_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 837)
      (fun v ↦ residualKernel.profStage1 v 837) 837 nodeLit837 = true := by
  decide +kernel

/-- The packed pairings at the node `838`. -/
def nodeLit838 : ℕ := precomputed% 26775 0x30553792f22a8a77
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 838)
    (fun v ↦ residualKernel.profStage1 v 838) 838)

/-- The check of the node `838`. -/
theorem nodeLit838_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 838)
      (fun v ↦ residualKernel.profStage1 v 838) 838 nodeLit838 = true := by
  decide +kernel

/-- The packed pairings at the node `839`. -/
def nodeLit839 : ℕ := precomputed% 26775 0x3e7207f5477f803b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 839)
    (fun v ↦ residualKernel.profStage1 v 839) 839)

/-- The check of the node `839`. -/
theorem nodeLit839_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 839)
      (fun v ↦ residualKernel.profStage1 v 839) 839 nodeLit839 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
