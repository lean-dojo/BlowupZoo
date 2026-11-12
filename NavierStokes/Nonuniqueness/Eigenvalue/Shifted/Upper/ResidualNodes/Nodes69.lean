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
# The residual pairings of the upper family at the nodes 1035 to 1049

For every node `j` of this range, `nodeLit1035` to `nodeLit1049` store the packed pairings of the 25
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

/-- The packed pairings at the node `1035`. -/
def nodeLit1035 : ℕ := precomputed% 26775 0x41d8ae6cd3114aea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1035)
    (fun v ↦ residualKernel.profStage1 v 1035) 1035)

/-- The check of the node `1035`. -/
theorem nodeLit1035_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1035)
      (fun v ↦ residualKernel.profStage1 v 1035) 1035 nodeLit1035 = true := by
  decide +kernel

/-- The packed pairings at the node `1036`. -/
def nodeLit1036 : ℕ := precomputed% 26775 0x6eebd6e6a4b1ae35
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1036)
    (fun v ↦ residualKernel.profStage1 v 1036) 1036)

/-- The check of the node `1036`. -/
theorem nodeLit1036_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1036)
      (fun v ↦ residualKernel.profStage1 v 1036) 1036 nodeLit1036 = true := by
  decide +kernel

/-- The packed pairings at the node `1037`. -/
def nodeLit1037 : ℕ := precomputed% 26775 0xbbaf376b23446471
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1037)
    (fun v ↦ residualKernel.profStage1 v 1037) 1037)

/-- The check of the node `1037`. -/
theorem nodeLit1037_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1037)
      (fun v ↦ residualKernel.profStage1 v 1037) 1037 nodeLit1037 = true := by
  decide +kernel

/-- The packed pairings at the node `1038`. -/
def nodeLit1038 : ℕ := precomputed% 26775 0xa88ff9e720bddd02
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1038)
    (fun v ↦ residualKernel.profStage1 v 1038) 1038)

/-- The check of the node `1038`. -/
theorem nodeLit1038_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1038)
      (fun v ↦ residualKernel.profStage1 v 1038) 1038 nodeLit1038 = true := by
  decide +kernel

/-- The packed pairings at the node `1039`. -/
def nodeLit1039 : ℕ := precomputed% 26775 0x56af0db60d6d3d6d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1039)
    (fun v ↦ residualKernel.profStage1 v 1039) 1039)

/-- The check of the node `1039`. -/
theorem nodeLit1039_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1039)
      (fun v ↦ residualKernel.profStage1 v 1039) 1039 nodeLit1039 = true := by
  decide +kernel

/-- The packed pairings at the node `1040`. -/
def nodeLit1040 : ℕ := precomputed% 26775 0xb1a6f45bd2121dc7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1040)
    (fun v ↦ residualKernel.profStage1 v 1040) 1040)

/-- The check of the node `1040`. -/
theorem nodeLit1040_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1040)
      (fun v ↦ residualKernel.profStage1 v 1040) 1040 nodeLit1040 = true := by
  decide +kernel

/-- The packed pairings at the node `1041`. -/
def nodeLit1041 : ℕ := precomputed% 26775 0x51f05b8a647a2691
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1041)
    (fun v ↦ residualKernel.profStage1 v 1041) 1041)

/-- The check of the node `1041`. -/
theorem nodeLit1041_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1041)
      (fun v ↦ residualKernel.profStage1 v 1041) 1041 nodeLit1041 = true := by
  decide +kernel

/-- The packed pairings at the node `1042`. -/
def nodeLit1042 : ℕ := precomputed% 26775 0x4f22c04496a8c0df
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1042)
    (fun v ↦ residualKernel.profStage1 v 1042) 1042)

/-- The check of the node `1042`. -/
theorem nodeLit1042_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1042)
      (fun v ↦ residualKernel.profStage1 v 1042) 1042 nodeLit1042 = true := by
  decide +kernel

/-- The packed pairings at the node `1043`. -/
def nodeLit1043 : ℕ := precomputed% 26775 0xa860d0ea4ec337fa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1043)
    (fun v ↦ residualKernel.profStage1 v 1043) 1043)

/-- The check of the node `1043`. -/
theorem nodeLit1043_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1043)
      (fun v ↦ residualKernel.profStage1 v 1043) 1043 nodeLit1043 = true := by
  decide +kernel

/-- The packed pairings at the node `1044`. -/
def nodeLit1044 : ℕ := precomputed% 26775 0x594ed5878226bc72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1044)
    (fun v ↦ residualKernel.profStage1 v 1044) 1044)

/-- The check of the node `1044`. -/
theorem nodeLit1044_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1044)
      (fun v ↦ residualKernel.profStage1 v 1044) 1044 nodeLit1044 = true := by
  decide +kernel

/-- The packed pairings at the node `1045`. -/
def nodeLit1045 : ℕ := precomputed% 26775 0xed717d6800aa9a6f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1045)
    (fun v ↦ residualKernel.profStage1 v 1045) 1045)

/-- The check of the node `1045`. -/
theorem nodeLit1045_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1045)
      (fun v ↦ residualKernel.profStage1 v 1045) 1045 nodeLit1045 = true := by
  decide +kernel

/-- The packed pairings at the node `1046`. -/
def nodeLit1046 : ℕ := precomputed% 26775 0x85018f609089f6fe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1046)
    (fun v ↦ residualKernel.profStage1 v 1046) 1046)

/-- The check of the node `1046`. -/
theorem nodeLit1046_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1046)
      (fun v ↦ residualKernel.profStage1 v 1046) 1046 nodeLit1046 = true := by
  decide +kernel

/-- The packed pairings at the node `1047`. -/
def nodeLit1047 : ℕ := precomputed% 26775 0xb85aeae7b861e405
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1047)
    (fun v ↦ residualKernel.profStage1 v 1047) 1047)

/-- The check of the node `1047`. -/
theorem nodeLit1047_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1047)
      (fun v ↦ residualKernel.profStage1 v 1047) 1047 nodeLit1047 = true := by
  decide +kernel

/-- The packed pairings at the node `1048`. -/
def nodeLit1048 : ℕ := precomputed% 26775 0x0ab9c42517602cca
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1048)
    (fun v ↦ residualKernel.profStage1 v 1048) 1048)

/-- The check of the node `1048`. -/
theorem nodeLit1048_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1048)
      (fun v ↦ residualKernel.profStage1 v 1048) 1048 nodeLit1048 = true := by
  decide +kernel

/-- The packed pairings at the node `1049`. -/
def nodeLit1049 : ℕ := precomputed% 26775 0xe662fa1eb408c6ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1049)
    (fun v ↦ residualKernel.profStage1 v 1049) 1049)

/-- The check of the node `1049`. -/
theorem nodeLit1049_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1049)
      (fun v ↦ residualKernel.profStage1 v 1049) 1049 nodeLit1049 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
