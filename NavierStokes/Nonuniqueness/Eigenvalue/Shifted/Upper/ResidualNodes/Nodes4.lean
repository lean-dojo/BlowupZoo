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
# The residual pairings of the upper family at the nodes 60 to 74

For every node `j` of this range, `nodeLit60` to `nodeLit74` store the packed pairings of the 25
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

/-- The packed pairings at the node `60`. -/
def nodeLit60 : ℕ := precomputed% 26775 0xf51210cb8056eace
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 60)
    (fun v ↦ residualKernel.profStage1 v 60) 60)

/-- The check of the node `60`. -/
theorem nodeLit60_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 60)
      (fun v ↦ residualKernel.profStage1 v 60) 60 nodeLit60 = true := by
  decide +kernel

/-- The packed pairings at the node `61`. -/
def nodeLit61 : ℕ := precomputed% 26775 0x91ea2867f30d5c1a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 61)
    (fun v ↦ residualKernel.profStage1 v 61) 61)

/-- The check of the node `61`. -/
theorem nodeLit61_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 61)
      (fun v ↦ residualKernel.profStage1 v 61) 61 nodeLit61 = true := by
  decide +kernel

/-- The packed pairings at the node `62`. -/
def nodeLit62 : ℕ := precomputed% 26775 0x7cad4272d503d6e0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 62)
    (fun v ↦ residualKernel.profStage1 v 62) 62)

/-- The check of the node `62`. -/
theorem nodeLit62_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 62)
      (fun v ↦ residualKernel.profStage1 v 62) 62 nodeLit62 = true := by
  decide +kernel

/-- The packed pairings at the node `63`. -/
def nodeLit63 : ℕ := precomputed% 26775 0x59fa1876847a3783
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 63)
    (fun v ↦ residualKernel.profStage1 v 63) 63)

/-- The check of the node `63`. -/
theorem nodeLit63_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 63)
      (fun v ↦ residualKernel.profStage1 v 63) 63 nodeLit63 = true := by
  decide +kernel

/-- The packed pairings at the node `64`. -/
def nodeLit64 : ℕ := precomputed% 26775 0x588a270f5a032f95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 64)
    (fun v ↦ residualKernel.profStage1 v 64) 64)

/-- The check of the node `64`. -/
theorem nodeLit64_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 64)
      (fun v ↦ residualKernel.profStage1 v 64) 64 nodeLit64 = true := by
  decide +kernel

/-- The packed pairings at the node `65`. -/
def nodeLit65 : ℕ := precomputed% 26775 0x5c11a7112ae79340
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 65)
    (fun v ↦ residualKernel.profStage1 v 65) 65)

/-- The check of the node `65`. -/
theorem nodeLit65_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 65)
      (fun v ↦ residualKernel.profStage1 v 65) 65 nodeLit65 = true := by
  decide +kernel

/-- The packed pairings at the node `66`. -/
def nodeLit66 : ℕ := precomputed% 26775 0xc1389790b4557e95
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 66)
    (fun v ↦ residualKernel.profStage1 v 66) 66)

/-- The check of the node `66`. -/
theorem nodeLit66_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 66)
      (fun v ↦ residualKernel.profStage1 v 66) 66 nodeLit66 = true := by
  decide +kernel

/-- The packed pairings at the node `67`. -/
def nodeLit67 : ℕ := precomputed% 26775 0x178f478cc5bffbdd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 67)
    (fun v ↦ residualKernel.profStage1 v 67) 67)

/-- The check of the node `67`. -/
theorem nodeLit67_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 67)
      (fun v ↦ residualKernel.profStage1 v 67) 67 nodeLit67 = true := by
  decide +kernel

/-- The packed pairings at the node `68`. -/
def nodeLit68 : ℕ := precomputed% 26775 0xe0189760189ad741
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 68)
    (fun v ↦ residualKernel.profStage1 v 68) 68)

/-- The check of the node `68`. -/
theorem nodeLit68_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 68)
      (fun v ↦ residualKernel.profStage1 v 68) 68 nodeLit68 = true := by
  decide +kernel

/-- The packed pairings at the node `69`. -/
def nodeLit69 : ℕ := precomputed% 26775 0x28a3602f0e9395e2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 69)
    (fun v ↦ residualKernel.profStage1 v 69) 69)

/-- The check of the node `69`. -/
theorem nodeLit69_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 69)
      (fun v ↦ residualKernel.profStage1 v 69) 69 nodeLit69 = true := by
  decide +kernel

/-- The packed pairings at the node `70`. -/
def nodeLit70 : ℕ := precomputed% 26775 0xff988f5fea9b5cfd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 70)
    (fun v ↦ residualKernel.profStage1 v 70) 70)

/-- The check of the node `70`. -/
theorem nodeLit70_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 70)
      (fun v ↦ residualKernel.profStage1 v 70) 70 nodeLit70 = true := by
  decide +kernel

/-- The packed pairings at the node `71`. -/
def nodeLit71 : ℕ := precomputed% 26775 0xab5d202967b992db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 71)
    (fun v ↦ residualKernel.profStage1 v 71) 71)

/-- The check of the node `71`. -/
theorem nodeLit71_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 71)
      (fun v ↦ residualKernel.profStage1 v 71) 71 nodeLit71 = true := by
  decide +kernel

/-- The packed pairings at the node `72`. -/
def nodeLit72 : ℕ := precomputed% 26775 0xf63ab4dd1bdea15a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 72)
    (fun v ↦ residualKernel.profStage1 v 72) 72)

/-- The check of the node `72`. -/
theorem nodeLit72_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 72)
      (fun v ↦ residualKernel.profStage1 v 72) 72 nodeLit72 = true := by
  decide +kernel

/-- The packed pairings at the node `73`. -/
def nodeLit73 : ℕ := precomputed% 26775 0x1c508dd02fcb030f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 73)
    (fun v ↦ residualKernel.profStage1 v 73) 73)

/-- The check of the node `73`. -/
theorem nodeLit73_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 73)
      (fun v ↦ residualKernel.profStage1 v 73) 73 nodeLit73 = true := by
  decide +kernel

/-- The packed pairings at the node `74`. -/
def nodeLit74 : ℕ := precomputed% 26775 0x9a549b01e440003d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 74)
    (fun v ↦ residualKernel.profStage1 v 74) 74)

/-- The check of the node `74`. -/
theorem nodeLit74_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 74)
      (fun v ↦ residualKernel.profStage1 v 74) 74 nodeLit74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
