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
# The residual pairings of the upper family at the nodes 1050 to 1064

For every node `j` of this range, `nodeLit1050` to `nodeLit1064` store the packed pairings of the 25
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

/-- The packed pairings at the node `1050`. -/
def nodeLit1050 : ℕ := precomputed% 26775 0x29bd701d779c647c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1050)
    (fun v ↦ residualKernel.profStage1 v 1050) 1050)

/-- The check of the node `1050`. -/
theorem nodeLit1050_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1050)
      (fun v ↦ residualKernel.profStage1 v 1050) 1050 nodeLit1050 = true := by
  decide +kernel

/-- The packed pairings at the node `1051`. -/
def nodeLit1051 : ℕ := precomputed% 26775 0x4229091e606008be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1051)
    (fun v ↦ residualKernel.profStage1 v 1051) 1051)

/-- The check of the node `1051`. -/
theorem nodeLit1051_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1051)
      (fun v ↦ residualKernel.profStage1 v 1051) 1051 nodeLit1051 = true := by
  decide +kernel

/-- The packed pairings at the node `1052`. -/
def nodeLit1052 : ℕ := precomputed% 26775 0x41d6af91c7b5bdae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1052)
    (fun v ↦ residualKernel.profStage1 v 1052) 1052)

/-- The check of the node `1052`. -/
theorem nodeLit1052_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1052)
      (fun v ↦ residualKernel.profStage1 v 1052) 1052 nodeLit1052 = true := by
  decide +kernel

/-- The packed pairings at the node `1053`. -/
def nodeLit1053 : ℕ := precomputed% 26775 0x8862060ed2751ea3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1053)
    (fun v ↦ residualKernel.profStage1 v 1053) 1053)

/-- The check of the node `1053`. -/
theorem nodeLit1053_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1053)
      (fun v ↦ residualKernel.profStage1 v 1053) 1053 nodeLit1053 = true := by
  decide +kernel

/-- The packed pairings at the node `1054`. -/
def nodeLit1054 : ℕ := precomputed% 26775 0x0b522a72751503cc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1054)
    (fun v ↦ residualKernel.profStage1 v 1054) 1054)

/-- The check of the node `1054`. -/
theorem nodeLit1054_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1054)
      (fun v ↦ residualKernel.profStage1 v 1054) 1054 nodeLit1054 = true := by
  decide +kernel

/-- The packed pairings at the node `1055`. -/
def nodeLit1055 : ℕ := precomputed% 26775 0x8d7f15773bca2bb0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1055)
    (fun v ↦ residualKernel.profStage1 v 1055) 1055)

/-- The check of the node `1055`. -/
theorem nodeLit1055_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1055)
      (fun v ↦ residualKernel.profStage1 v 1055) 1055 nodeLit1055 = true := by
  decide +kernel

/-- The packed pairings at the node `1056`. -/
def nodeLit1056 : ℕ := precomputed% 26775 0x1457b0dcba770d98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1056)
    (fun v ↦ residualKernel.profStage1 v 1056) 1056)

/-- The check of the node `1056`. -/
theorem nodeLit1056_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1056)
      (fun v ↦ residualKernel.profStage1 v 1056) 1056 nodeLit1056 = true := by
  decide +kernel

/-- The packed pairings at the node `1057`. -/
def nodeLit1057 : ℕ := precomputed% 26775 0x2583754ca28419ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1057)
    (fun v ↦ residualKernel.profStage1 v 1057) 1057)

/-- The check of the node `1057`. -/
theorem nodeLit1057_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1057)
      (fun v ↦ residualKernel.profStage1 v 1057) 1057 nodeLit1057 = true := by
  decide +kernel

/-- The packed pairings at the node `1058`. -/
def nodeLit1058 : ℕ := precomputed% 26775 0xde716ff351f9d3f2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1058)
    (fun v ↦ residualKernel.profStage1 v 1058) 1058)

/-- The check of the node `1058`. -/
theorem nodeLit1058_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1058)
      (fun v ↦ residualKernel.profStage1 v 1058) 1058 nodeLit1058 = true := by
  decide +kernel

/-- The packed pairings at the node `1059`. -/
def nodeLit1059 : ℕ := precomputed% 26775 0x21ae1a13b28b57da
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1059)
    (fun v ↦ residualKernel.profStage1 v 1059) 1059)

/-- The check of the node `1059`. -/
theorem nodeLit1059_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1059)
      (fun v ↦ residualKernel.profStage1 v 1059) 1059 nodeLit1059 = true := by
  decide +kernel

/-- The packed pairings at the node `1060`. -/
def nodeLit1060 : ℕ := precomputed% 26775 0xe335963197a90705
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1060)
    (fun v ↦ residualKernel.profStage1 v 1060) 1060)

/-- The check of the node `1060`. -/
theorem nodeLit1060_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1060)
      (fun v ↦ residualKernel.profStage1 v 1060) 1060 nodeLit1060 = true := by
  decide +kernel

/-- The packed pairings at the node `1061`. -/
def nodeLit1061 : ℕ := precomputed% 26775 0xbc3d2e905e05431b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1061)
    (fun v ↦ residualKernel.profStage1 v 1061) 1061)

/-- The check of the node `1061`. -/
theorem nodeLit1061_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1061)
      (fun v ↦ residualKernel.profStage1 v 1061) 1061 nodeLit1061 = true := by
  decide +kernel

/-- The packed pairings at the node `1062`. -/
def nodeLit1062 : ℕ := precomputed% 26775 0x6619a3aee78624f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1062)
    (fun v ↦ residualKernel.profStage1 v 1062) 1062)

/-- The check of the node `1062`. -/
theorem nodeLit1062_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1062)
      (fun v ↦ residualKernel.profStage1 v 1062) 1062 nodeLit1062 = true := by
  decide +kernel

/-- The packed pairings at the node `1063`. -/
def nodeLit1063 : ℕ := precomputed% 26775 0xc99e06826c9e86db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1063)
    (fun v ↦ residualKernel.profStage1 v 1063) 1063)

/-- The check of the node `1063`. -/
theorem nodeLit1063_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1063)
      (fun v ↦ residualKernel.profStage1 v 1063) 1063 nodeLit1063 = true := by
  decide +kernel

/-- The packed pairings at the node `1064`. -/
def nodeLit1064 : ℕ := precomputed% 26775 0x73bae146736f2c50
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1064)
    (fun v ↦ residualKernel.profStage1 v 1064) 1064)

/-- The check of the node `1064`. -/
theorem nodeLit1064_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1064)
      (fun v ↦ residualKernel.profStage1 v 1064) 1064 nodeLit1064 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
