/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the upper family at the nodes 90 to 119

For every node `j` of this range, `nodeLit90` to `nodeLit119` store the packed pairings of the 25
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

/-- The packed pairings at the node `105`. -/
def nodeLit105 : ℕ := precomputed% 26775 0x99269ea719a64d69
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 105)
    (fun v ↦ residualKernel.profStage1 v 105) 105)

/-- The check of the node `105`. -/
theorem nodeLit105_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 105)
      (fun v ↦ residualKernel.profStage1 v 105) 105 nodeLit105 = true := by
  decide +kernel

/-- The packed pairings at the node `106`. -/
def nodeLit106 : ℕ := precomputed% 26775 0x87d4bab0059a86f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 106)
    (fun v ↦ residualKernel.profStage1 v 106) 106)

/-- The check of the node `106`. -/
theorem nodeLit106_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 106)
      (fun v ↦ residualKernel.profStage1 v 106) 106 nodeLit106 = true := by
  decide +kernel

/-- The packed pairings at the node `107`. -/
def nodeLit107 : ℕ := precomputed% 26775 0x0f2b65aebf485330
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 107)
    (fun v ↦ residualKernel.profStage1 v 107) 107)

/-- The check of the node `107`. -/
theorem nodeLit107_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 107)
      (fun v ↦ residualKernel.profStage1 v 107) 107 nodeLit107 = true := by
  decide +kernel

/-- The packed pairings at the node `108`. -/
def nodeLit108 : ℕ := precomputed% 26775 0xd755a3b9c30add23
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 108)
    (fun v ↦ residualKernel.profStage1 v 108) 108)

/-- The check of the node `108`. -/
theorem nodeLit108_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 108)
      (fun v ↦ residualKernel.profStage1 v 108) 108 nodeLit108 = true := by
  decide +kernel

/-- The packed pairings at the node `109`. -/
def nodeLit109 : ℕ := precomputed% 26775 0x2447da6185956c26
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 109)
    (fun v ↦ residualKernel.profStage1 v 109) 109)

/-- The check of the node `109`. -/
theorem nodeLit109_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 109)
      (fun v ↦ residualKernel.profStage1 v 109) 109 nodeLit109 = true := by
  decide +kernel

/-- The packed pairings at the node `110`. -/
def nodeLit110 : ℕ := precomputed% 26775 0x726f1bb61ad0c165
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 110)
    (fun v ↦ residualKernel.profStage1 v 110) 110)

/-- The check of the node `110`. -/
theorem nodeLit110_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 110)
      (fun v ↦ residualKernel.profStage1 v 110) 110 nodeLit110 = true := by
  decide +kernel

/-- The packed pairings at the node `111`. -/
def nodeLit111 : ℕ := precomputed% 26775 0x77dfa5a56a0ea5be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 111)
    (fun v ↦ residualKernel.profStage1 v 111) 111)

/-- The check of the node `111`. -/
theorem nodeLit111_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 111)
      (fun v ↦ residualKernel.profStage1 v 111) 111 nodeLit111 = true := by
  decide +kernel

/-- The packed pairings at the node `112`. -/
def nodeLit112 : ℕ := precomputed% 26775 0xeb2de7e52b9f60fc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 112)
    (fun v ↦ residualKernel.profStage1 v 112) 112)

/-- The check of the node `112`. -/
theorem nodeLit112_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 112)
      (fun v ↦ residualKernel.profStage1 v 112) 112 nodeLit112 = true := by
  decide +kernel

/-- The packed pairings at the node `113`. -/
def nodeLit113 : ℕ := precomputed% 26775 0x1b0019ceedb76356
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 113)
    (fun v ↦ residualKernel.profStage1 v 113) 113)

/-- The check of the node `113`. -/
theorem nodeLit113_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 113)
      (fun v ↦ residualKernel.profStage1 v 113) 113 nodeLit113 = true := by
  decide +kernel

/-- The packed pairings at the node `114`. -/
def nodeLit114 : ℕ := precomputed% 26775 0xa50b34a103608c7f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 114)
    (fun v ↦ residualKernel.profStage1 v 114) 114)

/-- The check of the node `114`. -/
theorem nodeLit114_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 114)
      (fun v ↦ residualKernel.profStage1 v 114) 114 nodeLit114 = true := by
  decide +kernel

/-- The packed pairings at the node `115`. -/
def nodeLit115 : ℕ := precomputed% 26775 0x27beb2c17d5c49eb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 115)
    (fun v ↦ residualKernel.profStage1 v 115) 115)

/-- The check of the node `115`. -/
theorem nodeLit115_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 115)
      (fun v ↦ residualKernel.profStage1 v 115) 115 nodeLit115 = true := by
  decide +kernel

/-- The packed pairings at the node `116`. -/
def nodeLit116 : ℕ := precomputed% 26775 0x2e85ad9b8aa0ef49
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 116)
    (fun v ↦ residualKernel.profStage1 v 116) 116)

/-- The check of the node `116`. -/
theorem nodeLit116_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 116)
      (fun v ↦ residualKernel.profStage1 v 116) 116 nodeLit116 = true := by
  decide +kernel

/-- The packed pairings at the node `117`. -/
def nodeLit117 : ℕ := precomputed% 26775 0xea3095f00e299463
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 117)
    (fun v ↦ residualKernel.profStage1 v 117) 117)

/-- The check of the node `117`. -/
theorem nodeLit117_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 117)
      (fun v ↦ residualKernel.profStage1 v 117) 117 nodeLit117 = true := by
  decide +kernel

/-- The packed pairings at the node `118`. -/
def nodeLit118 : ℕ := precomputed% 26775 0xc98960c20d41f6b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 118)
    (fun v ↦ residualKernel.profStage1 v 118) 118)

/-- The check of the node `118`. -/
theorem nodeLit118_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 118)
      (fun v ↦ residualKernel.profStage1 v 118) 118 nodeLit118 = true := by
  decide +kernel

/-- The packed pairings at the node `119`. -/
def nodeLit119 : ℕ := precomputed% 26775 0x9b8accde33342b50
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 119)
    (fun v ↦ residualKernel.profStage1 v 119) 119)

/-- The check of the node `119`. -/
theorem nodeLit119_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 119)
      (fun v ↦ residualKernel.profStage1 v 119) 119 nodeLit119 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
