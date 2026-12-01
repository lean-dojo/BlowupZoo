/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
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
# The residual pairings of the lower family at the nodes 0 to 29

For every node `j` of this range, `nodeLit0` to `nodeLit29` store the packed pairings of the 25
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

/-- The packed pairings at the node `0`. -/
def nodeLit0 : ℕ := precomputed% 26775 0x8fbec37e26069fb2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 0)
    (fun v ↦ residualKernel.profStage1 v 0) 0)

/-- The check of the node `0`. -/
theorem nodeLit0_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 0)
      (fun v ↦ residualKernel.profStage1 v 0) 0 nodeLit0 = true := by
  decide +kernel

/-- The packed pairings at the node `1`. -/
def nodeLit1 : ℕ := precomputed% 26775 0x1e2d3c4cc49b6a41
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1)
    (fun v ↦ residualKernel.profStage1 v 1) 1)

/-- The check of the node `1`. -/
theorem nodeLit1_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1)
      (fun v ↦ residualKernel.profStage1 v 1) 1 nodeLit1 = true := by
  decide +kernel

/-- The packed pairings at the node `2`. -/
def nodeLit2 : ℕ := precomputed% 26775 0x3c660313dff3db71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 2)
    (fun v ↦ residualKernel.profStage1 v 2) 2)

/-- The check of the node `2`. -/
theorem nodeLit2_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 2)
      (fun v ↦ residualKernel.profStage1 v 2) 2 nodeLit2 = true := by
  decide +kernel

/-- The packed pairings at the node `3`. -/
def nodeLit3 : ℕ := precomputed% 26775 0x87d2f0fc0a72e7be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 3)
    (fun v ↦ residualKernel.profStage1 v 3) 3)

/-- The check of the node `3`. -/
theorem nodeLit3_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 3)
      (fun v ↦ residualKernel.profStage1 v 3) 3 nodeLit3 = true := by
  decide +kernel

/-- The packed pairings at the node `4`. -/
def nodeLit4 : ℕ := precomputed% 26775 0x3f5287048698e120
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 4)
    (fun v ↦ residualKernel.profStage1 v 4) 4)

/-- The check of the node `4`. -/
theorem nodeLit4_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 4)
      (fun v ↦ residualKernel.profStage1 v 4) 4 nodeLit4 = true := by
  decide +kernel

/-- The packed pairings at the node `5`. -/
def nodeLit5 : ℕ := precomputed% 26775 0x8f40ea17c7e26c11
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 5)
    (fun v ↦ residualKernel.profStage1 v 5) 5)

/-- The check of the node `5`. -/
theorem nodeLit5_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 5)
      (fun v ↦ residualKernel.profStage1 v 5) 5 nodeLit5 = true := by
  decide +kernel

/-- The packed pairings at the node `6`. -/
def nodeLit6 : ℕ := precomputed% 26775 0x17131addf41cdab2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 6)
    (fun v ↦ residualKernel.profStage1 v 6) 6)

/-- The check of the node `6`. -/
theorem nodeLit6_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 6)
      (fun v ↦ residualKernel.profStage1 v 6) 6 nodeLit6 = true := by
  decide +kernel

/-- The packed pairings at the node `7`. -/
def nodeLit7 : ℕ := precomputed% 26775 0x4492bf6b185d7775
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 7)
    (fun v ↦ residualKernel.profStage1 v 7) 7)

/-- The check of the node `7`. -/
theorem nodeLit7_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 7)
      (fun v ↦ residualKernel.profStage1 v 7) 7 nodeLit7 = true := by
  decide +kernel

/-- The packed pairings at the node `8`. -/
def nodeLit8 : ℕ := precomputed% 26775 0xafe0bc5eb2fa4954
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 8)
    (fun v ↦ residualKernel.profStage1 v 8) 8)

/-- The check of the node `8`. -/
theorem nodeLit8_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 8)
      (fun v ↦ residualKernel.profStage1 v 8) 8 nodeLit8 = true := by
  decide +kernel

/-- The packed pairings at the node `9`. -/
def nodeLit9 : ℕ := precomputed% 26775 0xc3139f865f4a2fa9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 9)
    (fun v ↦ residualKernel.profStage1 v 9) 9)

/-- The check of the node `9`. -/
theorem nodeLit9_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 9)
      (fun v ↦ residualKernel.profStage1 v 9) 9 nodeLit9 = true := by
  decide +kernel

/-- The packed pairings at the node `10`. -/
def nodeLit10 : ℕ := precomputed% 26775 0x24f4ab96b8b75675
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 10)
    (fun v ↦ residualKernel.profStage1 v 10) 10)

/-- The check of the node `10`. -/
theorem nodeLit10_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 10)
      (fun v ↦ residualKernel.profStage1 v 10) 10 nodeLit10 = true := by
  decide +kernel

/-- The packed pairings at the node `11`. -/
def nodeLit11 : ℕ := precomputed% 26775 0x349888b7c83e3cba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 11)
    (fun v ↦ residualKernel.profStage1 v 11) 11)

/-- The check of the node `11`. -/
theorem nodeLit11_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 11)
      (fun v ↦ residualKernel.profStage1 v 11) 11 nodeLit11 = true := by
  decide +kernel

/-- The packed pairings at the node `12`. -/
def nodeLit12 : ℕ := precomputed% 26775 0x34585d9674d42868
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 12)
    (fun v ↦ residualKernel.profStage1 v 12) 12)

/-- The check of the node `12`. -/
theorem nodeLit12_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 12)
      (fun v ↦ residualKernel.profStage1 v 12) 12 nodeLit12 = true := by
  decide +kernel

/-- The packed pairings at the node `13`. -/
def nodeLit13 : ℕ := precomputed% 26775 0xe4b6f504988d3ba7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 13)
    (fun v ↦ residualKernel.profStage1 v 13) 13)

/-- The check of the node `13`. -/
theorem nodeLit13_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 13)
      (fun v ↦ residualKernel.profStage1 v 13) 13 nodeLit13 = true := by
  decide +kernel

/-- The packed pairings at the node `14`. -/
def nodeLit14 : ℕ := precomputed% 26775 0x64828e4358f87761
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 14)
    (fun v ↦ residualKernel.profStage1 v 14) 14)

/-- The check of the node `14`. -/
theorem nodeLit14_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 14)
      (fun v ↦ residualKernel.profStage1 v 14) 14 nodeLit14 = true := by
  decide +kernel

/-- The packed pairings at the node `15`. -/
def nodeLit15 : ℕ := precomputed% 26775 0x931c82519ecfbec3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 15)
    (fun v ↦ residualKernel.profStage1 v 15) 15)

/-- The check of the node `15`. -/
theorem nodeLit15_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 15)
      (fun v ↦ residualKernel.profStage1 v 15) 15 nodeLit15 = true := by
  decide +kernel

/-- The packed pairings at the node `16`. -/
def nodeLit16 : ℕ := precomputed% 26775 0x9a95e5b4058091af
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 16)
    (fun v ↦ residualKernel.profStage1 v 16) 16)

/-- The check of the node `16`. -/
theorem nodeLit16_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 16)
      (fun v ↦ residualKernel.profStage1 v 16) 16 nodeLit16 = true := by
  decide +kernel

/-- The packed pairings at the node `17`. -/
def nodeLit17 : ℕ := precomputed% 26775 0x88360ca8ff0383b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 17)
    (fun v ↦ residualKernel.profStage1 v 17) 17)

/-- The check of the node `17`. -/
theorem nodeLit17_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 17)
      (fun v ↦ residualKernel.profStage1 v 17) 17 nodeLit17 = true := by
  decide +kernel

/-- The packed pairings at the node `18`. -/
def nodeLit18 : ℕ := precomputed% 26775 0x036ec8d7c2d3ce13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 18)
    (fun v ↦ residualKernel.profStage1 v 18) 18)

/-- The check of the node `18`. -/
theorem nodeLit18_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 18)
      (fun v ↦ residualKernel.profStage1 v 18) 18 nodeLit18 = true := by
  decide +kernel

/-- The packed pairings at the node `19`. -/
def nodeLit19 : ℕ := precomputed% 26775 0xbc38df48399f05e7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 19)
    (fun v ↦ residualKernel.profStage1 v 19) 19)

/-- The check of the node `19`. -/
theorem nodeLit19_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 19)
      (fun v ↦ residualKernel.profStage1 v 19) 19 nodeLit19 = true := by
  decide +kernel

/-- The packed pairings at the node `20`. -/
def nodeLit20 : ℕ := precomputed% 26775 0x3d648fd9586dcc65
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 20)
    (fun v ↦ residualKernel.profStage1 v 20) 20)

/-- The check of the node `20`. -/
theorem nodeLit20_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 20)
      (fun v ↦ residualKernel.profStage1 v 20) 20 nodeLit20 = true := by
  decide +kernel

/-- The packed pairings at the node `21`. -/
def nodeLit21 : ℕ := precomputed% 26775 0x57be2af5684bb4bc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 21)
    (fun v ↦ residualKernel.profStage1 v 21) 21)

/-- The check of the node `21`. -/
theorem nodeLit21_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 21)
      (fun v ↦ residualKernel.profStage1 v 21) 21 nodeLit21 = true := by
  decide +kernel

/-- The packed pairings at the node `22`. -/
def nodeLit22 : ℕ := precomputed% 26775 0x169693c2a56aaaa9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 22)
    (fun v ↦ residualKernel.profStage1 v 22) 22)

/-- The check of the node `22`. -/
theorem nodeLit22_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 22)
      (fun v ↦ residualKernel.profStage1 v 22) 22 nodeLit22 = true := by
  decide +kernel

/-- The packed pairings at the node `23`. -/
def nodeLit23 : ℕ := precomputed% 26775 0x5ac39c8fb20af20c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 23)
    (fun v ↦ residualKernel.profStage1 v 23) 23)

/-- The check of the node `23`. -/
theorem nodeLit23_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 23)
      (fun v ↦ residualKernel.profStage1 v 23) 23 nodeLit23 = true := by
  decide +kernel

/-- The packed pairings at the node `24`. -/
def nodeLit24 : ℕ := precomputed% 26775 0xb2ded3f0242bd4f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 24)
    (fun v ↦ residualKernel.profStage1 v 24) 24)

/-- The check of the node `24`. -/
theorem nodeLit24_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 24)
      (fun v ↦ residualKernel.profStage1 v 24) 24 nodeLit24 = true := by
  decide +kernel

/-- The packed pairings at the node `25`. -/
def nodeLit25 : ℕ := precomputed% 26775 0x57488d11c54f3cc1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 25)
    (fun v ↦ residualKernel.profStage1 v 25) 25)

/-- The check of the node `25`. -/
theorem nodeLit25_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 25)
      (fun v ↦ residualKernel.profStage1 v 25) 25 nodeLit25 = true := by
  decide +kernel

/-- The packed pairings at the node `26`. -/
def nodeLit26 : ℕ := precomputed% 26775 0xca494e5a8e069383
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 26)
    (fun v ↦ residualKernel.profStage1 v 26) 26)

/-- The check of the node `26`. -/
theorem nodeLit26_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 26)
      (fun v ↦ residualKernel.profStage1 v 26) 26 nodeLit26 = true := by
  decide +kernel

/-- The packed pairings at the node `27`. -/
def nodeLit27 : ℕ := precomputed% 26775 0xf8ba8ef82ae7a319
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 27)
    (fun v ↦ residualKernel.profStage1 v 27) 27)

/-- The check of the node `27`. -/
theorem nodeLit27_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 27)
      (fun v ↦ residualKernel.profStage1 v 27) 27 nodeLit27 = true := by
  decide +kernel

/-- The packed pairings at the node `28`. -/
def nodeLit28 : ℕ := precomputed% 26775 0x71616daed4bebfe5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 28)
    (fun v ↦ residualKernel.profStage1 v 28) 28)

/-- The check of the node `28`. -/
theorem nodeLit28_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 28)
      (fun v ↦ residualKernel.profStage1 v 28) 28 nodeLit28 = true := by
  decide +kernel

/-- The packed pairings at the node `29`. -/
def nodeLit29 : ℕ := precomputed% 26775 0x16b8d17e86c7f766
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 29)
    (fun v ↦ residualKernel.profStage1 v 29) 29)

/-- The check of the node `29`. -/
theorem nodeLit29_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 29)
      (fun v ↦ residualKernel.profStage1 v 29) 29 nodeLit29 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
