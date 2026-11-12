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
# The residual pairings of the lower family at the nodes 105 to 119

For every node `j` of this range, `nodeLit105` to `nodeLit119` store the packed pairings of the 25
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

/-- The packed pairings at the node `105`. -/
def nodeLit105 : ℕ := precomputed% 26775 0xfbc129ab15ac2d3b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 105)
    (fun v ↦ residualKernel.profStage1 v 105) 105)

/-- The check of the node `105`. -/
theorem nodeLit105_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 105)
      (fun v ↦ residualKernel.profStage1 v 105) 105 nodeLit105 = true := by
  decide +kernel

/-- The packed pairings at the node `106`. -/
def nodeLit106 : ℕ := precomputed% 26775 0x698fcde74846f6e6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 106)
    (fun v ↦ residualKernel.profStage1 v 106) 106)

/-- The check of the node `106`. -/
theorem nodeLit106_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 106)
      (fun v ↦ residualKernel.profStage1 v 106) 106 nodeLit106 = true := by
  decide +kernel

/-- The packed pairings at the node `107`. -/
def nodeLit107 : ℕ := precomputed% 26775 0x9c54ba1fde1c14a1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 107)
    (fun v ↦ residualKernel.profStage1 v 107) 107)

/-- The check of the node `107`. -/
theorem nodeLit107_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 107)
      (fun v ↦ residualKernel.profStage1 v 107) 107 nodeLit107 = true := by
  decide +kernel

/-- The packed pairings at the node `108`. -/
def nodeLit108 : ℕ := precomputed% 26775 0xb55827973883baf2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 108)
    (fun v ↦ residualKernel.profStage1 v 108) 108)

/-- The check of the node `108`. -/
theorem nodeLit108_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 108)
      (fun v ↦ residualKernel.profStage1 v 108) 108 nodeLit108 = true := by
  decide +kernel

/-- The packed pairings at the node `109`. -/
def nodeLit109 : ℕ := precomputed% 26775 0xf51d833535bad333
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 109)
    (fun v ↦ residualKernel.profStage1 v 109) 109)

/-- The check of the node `109`. -/
theorem nodeLit109_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 109)
      (fun v ↦ residualKernel.profStage1 v 109) 109 nodeLit109 = true := by
  decide +kernel

/-- The packed pairings at the node `110`. -/
def nodeLit110 : ℕ := precomputed% 26775 0xc5082e39b59e66e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 110)
    (fun v ↦ residualKernel.profStage1 v 110) 110)

/-- The check of the node `110`. -/
theorem nodeLit110_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 110)
      (fun v ↦ residualKernel.profStage1 v 110) 110 nodeLit110 = true := by
  decide +kernel

/-- The packed pairings at the node `111`. -/
def nodeLit111 : ℕ := precomputed% 26775 0x6b777c3b32dc810b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 111)
    (fun v ↦ residualKernel.profStage1 v 111) 111)

/-- The check of the node `111`. -/
theorem nodeLit111_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 111)
      (fun v ↦ residualKernel.profStage1 v 111) 111 nodeLit111 = true := by
  decide +kernel

/-- The packed pairings at the node `112`. -/
def nodeLit112 : ℕ := precomputed% 26775 0x57fcbfc4618a7815
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 112)
    (fun v ↦ residualKernel.profStage1 v 112) 112)

/-- The check of the node `112`. -/
theorem nodeLit112_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 112)
      (fun v ↦ residualKernel.profStage1 v 112) 112 nodeLit112 = true := by
  decide +kernel

/-- The packed pairings at the node `113`. -/
def nodeLit113 : ℕ := precomputed% 26775 0x10cbad3a67ccde63
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 113)
    (fun v ↦ residualKernel.profStage1 v 113) 113)

/-- The check of the node `113`. -/
theorem nodeLit113_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 113)
      (fun v ↦ residualKernel.profStage1 v 113) 113 nodeLit113 = true := by
  decide +kernel

/-- The packed pairings at the node `114`. -/
def nodeLit114 : ℕ := precomputed% 26775 0xd53bb178f9611334
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 114)
    (fun v ↦ residualKernel.profStage1 v 114) 114)

/-- The check of the node `114`. -/
theorem nodeLit114_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 114)
      (fun v ↦ residualKernel.profStage1 v 114) 114 nodeLit114 = true := by
  decide +kernel

/-- The packed pairings at the node `115`. -/
def nodeLit115 : ℕ := precomputed% 26775 0x6ff54f2dec1a45b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 115)
    (fun v ↦ residualKernel.profStage1 v 115) 115)

/-- The check of the node `115`. -/
theorem nodeLit115_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 115)
      (fun v ↦ residualKernel.profStage1 v 115) 115 nodeLit115 = true := by
  decide +kernel

/-- The packed pairings at the node `116`. -/
def nodeLit116 : ℕ := precomputed% 26775 0x639c0289eff5472d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 116)
    (fun v ↦ residualKernel.profStage1 v 116) 116)

/-- The check of the node `116`. -/
theorem nodeLit116_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 116)
      (fun v ↦ residualKernel.profStage1 v 116) 116 nodeLit116 = true := by
  decide +kernel

/-- The packed pairings at the node `117`. -/
def nodeLit117 : ℕ := precomputed% 26775 0xe82999107f29eea9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 117)
    (fun v ↦ residualKernel.profStage1 v 117) 117)

/-- The check of the node `117`. -/
theorem nodeLit117_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 117)
      (fun v ↦ residualKernel.profStage1 v 117) 117 nodeLit117 = true := by
  decide +kernel

/-- The packed pairings at the node `118`. -/
def nodeLit118 : ℕ := precomputed% 26775 0xa8e13743c0b5f3fe
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 118)
    (fun v ↦ residualKernel.profStage1 v 118) 118)

/-- The check of the node `118`. -/
theorem nodeLit118_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 118)
      (fun v ↦ residualKernel.profStage1 v 118) 118 nodeLit118 = true := by
  decide +kernel

/-- The packed pairings at the node `119`. -/
def nodeLit119 : ℕ := precomputed% 26775 0xf779f72d4d5e79d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 119)
    (fun v ↦ residualKernel.profStage1 v 119) 119)

/-- The check of the node `119`. -/
theorem nodeLit119_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 119)
      (fun v ↦ residualKernel.profStage1 v 119) 119 nodeLit119 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
