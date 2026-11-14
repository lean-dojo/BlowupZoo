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
# The residual pairings of the upper family at the nodes 90 to 104

For every node `j` of this range, `nodeLit90` to `nodeLit104` store the packed pairings of the 25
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

/-- The packed pairings at the node `90`. -/
def nodeLit90 : ℕ := precomputed% 26775 0x2ea1e1d79cee350f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 90)
    (fun v ↦ residualKernel.profStage1 v 90) 90)

/-- The check of the node `90`. -/
theorem nodeLit90_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 90)
      (fun v ↦ residualKernel.profStage1 v 90) 90 nodeLit90 = true := by
  decide +kernel

/-- The packed pairings at the node `91`. -/
def nodeLit91 : ℕ := precomputed% 26775 0xefe4c99bbc235629
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 91)
    (fun v ↦ residualKernel.profStage1 v 91) 91)

/-- The check of the node `91`. -/
theorem nodeLit91_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 91)
      (fun v ↦ residualKernel.profStage1 v 91) 91 nodeLit91 = true := by
  decide +kernel

/-- The packed pairings at the node `92`. -/
def nodeLit92 : ℕ := precomputed% 26775 0xd13a008cdc0a0eb7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 92)
    (fun v ↦ residualKernel.profStage1 v 92) 92)

/-- The check of the node `92`. -/
theorem nodeLit92_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 92)
      (fun v ↦ residualKernel.profStage1 v 92) 92 nodeLit92 = true := by
  decide +kernel

/-- The packed pairings at the node `93`. -/
def nodeLit93 : ℕ := precomputed% 26775 0x3e502a0f74cd0706
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 93)
    (fun v ↦ residualKernel.profStage1 v 93) 93)

/-- The check of the node `93`. -/
theorem nodeLit93_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 93)
      (fun v ↦ residualKernel.profStage1 v 93) 93 nodeLit93 = true := by
  decide +kernel

/-- The packed pairings at the node `94`. -/
def nodeLit94 : ℕ := precomputed% 26775 0x9539f6bd299333ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 94)
    (fun v ↦ residualKernel.profStage1 v 94) 94)

/-- The check of the node `94`. -/
theorem nodeLit94_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 94)
      (fun v ↦ residualKernel.profStage1 v 94) 94 nodeLit94 = true := by
  decide +kernel

/-- The packed pairings at the node `95`. -/
def nodeLit95 : ℕ := precomputed% 26775 0xcde84b242d52b157
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 95)
    (fun v ↦ residualKernel.profStage1 v 95) 95)

/-- The check of the node `95`. -/
theorem nodeLit95_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 95)
      (fun v ↦ residualKernel.profStage1 v 95) 95 nodeLit95 = true := by
  decide +kernel

/-- The packed pairings at the node `96`. -/
def nodeLit96 : ℕ := precomputed% 26775 0x8ba99f723efb3e09
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 96)
    (fun v ↦ residualKernel.profStage1 v 96) 96)

/-- The check of the node `96`. -/
theorem nodeLit96_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 96)
      (fun v ↦ residualKernel.profStage1 v 96) 96 nodeLit96 = true := by
  decide +kernel

/-- The packed pairings at the node `97`. -/
def nodeLit97 : ℕ := precomputed% 26775 0x0b78cb94479902a5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 97)
    (fun v ↦ residualKernel.profStage1 v 97) 97)

/-- The check of the node `97`. -/
theorem nodeLit97_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 97)
      (fun v ↦ residualKernel.profStage1 v 97) 97 nodeLit97 = true := by
  decide +kernel

/-- The packed pairings at the node `98`. -/
def nodeLit98 : ℕ := precomputed% 26775 0xe61eb4796b442705
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 98)
    (fun v ↦ residualKernel.profStage1 v 98) 98)

/-- The check of the node `98`. -/
theorem nodeLit98_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 98)
      (fun v ↦ residualKernel.profStage1 v 98) 98 nodeLit98 = true := by
  decide +kernel

/-- The packed pairings at the node `99`. -/
def nodeLit99 : ℕ := precomputed% 26775 0x315bf11d4cfa5c79
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 99)
    (fun v ↦ residualKernel.profStage1 v 99) 99)

/-- The check of the node `99`. -/
theorem nodeLit99_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 99)
      (fun v ↦ residualKernel.profStage1 v 99) 99 nodeLit99 = true := by
  decide +kernel

/-- The packed pairings at the node `100`. -/
def nodeLit100 : ℕ := precomputed% 26775 0xe669aad36ef1112c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 100)
    (fun v ↦ residualKernel.profStage1 v 100) 100)

/-- The check of the node `100`. -/
theorem nodeLit100_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 100)
      (fun v ↦ residualKernel.profStage1 v 100) 100 nodeLit100 = true := by
  decide +kernel

/-- The packed pairings at the node `101`. -/
def nodeLit101 : ℕ := precomputed% 26775 0x9f86c48cd5a777dc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 101)
    (fun v ↦ residualKernel.profStage1 v 101) 101)

/-- The check of the node `101`. -/
theorem nodeLit101_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 101)
      (fun v ↦ residualKernel.profStage1 v 101) 101 nodeLit101 = true := by
  decide +kernel

/-- The packed pairings at the node `102`. -/
def nodeLit102 : ℕ := precomputed% 26775 0x092b86323fb1c1df
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 102)
    (fun v ↦ residualKernel.profStage1 v 102) 102)

/-- The check of the node `102`. -/
theorem nodeLit102_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 102)
      (fun v ↦ residualKernel.profStage1 v 102) 102 nodeLit102 = true := by
  decide +kernel

/-- The packed pairings at the node `103`. -/
def nodeLit103 : ℕ := precomputed% 26775 0x6cf6a82a7daaca69
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 103)
    (fun v ↦ residualKernel.profStage1 v 103) 103)

/-- The check of the node `103`. -/
theorem nodeLit103_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 103)
      (fun v ↦ residualKernel.profStage1 v 103) 103 nodeLit103 = true := by
  decide +kernel

/-- The packed pairings at the node `104`. -/
def nodeLit104 : ℕ := precomputed% 26775 0xfb1af8152a345380
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 104)
    (fun v ↦ residualKernel.profStage1 v 104) 104)

/-- The check of the node `104`. -/
theorem nodeLit104_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 104)
      (fun v ↦ residualKernel.profStage1 v 104) 104 nodeLit104 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
