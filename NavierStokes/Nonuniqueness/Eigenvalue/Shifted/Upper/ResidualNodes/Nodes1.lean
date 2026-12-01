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
# The residual pairings of the upper family at the nodes 30 to 59

For every node `j` of this range, `nodeLit30` to `nodeLit59` store the packed pairings of the 25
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

/-- The packed pairings at the node `30`. -/
def nodeLit30 : ℕ := precomputed% 26775 0xc051eee980a39cc0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 30)
    (fun v ↦ residualKernel.profStage1 v 30) 30)

/-- The check of the node `30`. -/
theorem nodeLit30_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 30)
      (fun v ↦ residualKernel.profStage1 v 30) 30 nodeLit30 = true := by
  decide +kernel

/-- The packed pairings at the node `31`. -/
def nodeLit31 : ℕ := precomputed% 26775 0x7fd3cb36dd2928d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 31)
    (fun v ↦ residualKernel.profStage1 v 31) 31)

/-- The check of the node `31`. -/
theorem nodeLit31_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 31)
      (fun v ↦ residualKernel.profStage1 v 31) 31 nodeLit31 = true := by
  decide +kernel

/-- The packed pairings at the node `32`. -/
def nodeLit32 : ℕ := precomputed% 26775 0x92378a7a2fd1fe7d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 32)
    (fun v ↦ residualKernel.profStage1 v 32) 32)

/-- The check of the node `32`. -/
theorem nodeLit32_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 32)
      (fun v ↦ residualKernel.profStage1 v 32) 32 nodeLit32 = true := by
  decide +kernel

/-- The packed pairings at the node `33`. -/
def nodeLit33 : ℕ := precomputed% 26775 0x420d829557d3db1a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 33)
    (fun v ↦ residualKernel.profStage1 v 33) 33)

/-- The check of the node `33`. -/
theorem nodeLit33_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 33)
      (fun v ↦ residualKernel.profStage1 v 33) 33 nodeLit33 = true := by
  decide +kernel

/-- The packed pairings at the node `34`. -/
def nodeLit34 : ℕ := precomputed% 26775 0x36c353c86890ffd8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 34)
    (fun v ↦ residualKernel.profStage1 v 34) 34)

/-- The check of the node `34`. -/
theorem nodeLit34_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 34)
      (fun v ↦ residualKernel.profStage1 v 34) 34 nodeLit34 = true := by
  decide +kernel

/-- The packed pairings at the node `35`. -/
def nodeLit35 : ℕ := precomputed% 26775 0x6a5f562942c299ec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 35)
    (fun v ↦ residualKernel.profStage1 v 35) 35)

/-- The check of the node `35`. -/
theorem nodeLit35_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 35)
      (fun v ↦ residualKernel.profStage1 v 35) 35 nodeLit35 = true := by
  decide +kernel

/-- The packed pairings at the node `36`. -/
def nodeLit36 : ℕ := precomputed% 26775 0x581051430c357776
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 36)
    (fun v ↦ residualKernel.profStage1 v 36) 36)

/-- The check of the node `36`. -/
theorem nodeLit36_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 36)
      (fun v ↦ residualKernel.profStage1 v 36) 36 nodeLit36 = true := by
  decide +kernel

/-- The packed pairings at the node `37`. -/
def nodeLit37 : ℕ := precomputed% 26775 0x7bfae82a3b0dd98d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 37)
    (fun v ↦ residualKernel.profStage1 v 37) 37)

/-- The check of the node `37`. -/
theorem nodeLit37_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 37)
      (fun v ↦ residualKernel.profStage1 v 37) 37 nodeLit37 = true := by
  decide +kernel

/-- The packed pairings at the node `38`. -/
def nodeLit38 : ℕ := precomputed% 26775 0x29e00ba636a31fea
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 38)
    (fun v ↦ residualKernel.profStage1 v 38) 38)

/-- The check of the node `38`. -/
theorem nodeLit38_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 38)
      (fun v ↦ residualKernel.profStage1 v 38) 38 nodeLit38 = true := by
  decide +kernel

/-- The packed pairings at the node `39`. -/
def nodeLit39 : ℕ := precomputed% 26775 0xfd053770cf5a149d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 39)
    (fun v ↦ residualKernel.profStage1 v 39) 39)

/-- The check of the node `39`. -/
theorem nodeLit39_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 39)
      (fun v ↦ residualKernel.profStage1 v 39) 39 nodeLit39 = true := by
  decide +kernel

/-- The packed pairings at the node `40`. -/
def nodeLit40 : ℕ := precomputed% 26775 0x9766801932b625c4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 40)
    (fun v ↦ residualKernel.profStage1 v 40) 40)

/-- The check of the node `40`. -/
theorem nodeLit40_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 40)
      (fun v ↦ residualKernel.profStage1 v 40) 40 nodeLit40 = true := by
  decide +kernel

/-- The packed pairings at the node `41`. -/
def nodeLit41 : ℕ := precomputed% 26775 0xa518ff58ecf50fe8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 41)
    (fun v ↦ residualKernel.profStage1 v 41) 41)

/-- The check of the node `41`. -/
theorem nodeLit41_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 41)
      (fun v ↦ residualKernel.profStage1 v 41) 41 nodeLit41 = true := by
  decide +kernel

/-- The packed pairings at the node `42`. -/
def nodeLit42 : ℕ := precomputed% 26775 0x6c335a7b2a9148e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 42)
    (fun v ↦ residualKernel.profStage1 v 42) 42)

/-- The check of the node `42`. -/
theorem nodeLit42_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 42)
      (fun v ↦ residualKernel.profStage1 v 42) 42 nodeLit42 = true := by
  decide +kernel

/-- The packed pairings at the node `43`. -/
def nodeLit43 : ℕ := precomputed% 26775 0xb4cbc99bb9fd52f5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 43)
    (fun v ↦ residualKernel.profStage1 v 43) 43)

/-- The check of the node `43`. -/
theorem nodeLit43_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 43)
      (fun v ↦ residualKernel.profStage1 v 43) 43 nodeLit43 = true := by
  decide +kernel

/-- The packed pairings at the node `44`. -/
def nodeLit44 : ℕ := precomputed% 26775 0xb8276f7ae828b544
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 44)
    (fun v ↦ residualKernel.profStage1 v 44) 44)

/-- The check of the node `44`. -/
theorem nodeLit44_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 44)
      (fun v ↦ residualKernel.profStage1 v 44) 44 nodeLit44 = true := by
  decide +kernel

/-- The packed pairings at the node `45`. -/
def nodeLit45 : ℕ := precomputed% 26775 0x31e0465d4b63f328
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 45)
    (fun v ↦ residualKernel.profStage1 v 45) 45)

/-- The check of the node `45`. -/
theorem nodeLit45_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 45)
      (fun v ↦ residualKernel.profStage1 v 45) 45 nodeLit45 = true := by
  decide +kernel

/-- The packed pairings at the node `46`. -/
def nodeLit46 : ℕ := precomputed% 26775 0x7f9058b2dd3885ec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 46)
    (fun v ↦ residualKernel.profStage1 v 46) 46)

/-- The check of the node `46`. -/
theorem nodeLit46_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 46)
      (fun v ↦ residualKernel.profStage1 v 46) 46 nodeLit46 = true := by
  decide +kernel

/-- The packed pairings at the node `47`. -/
def nodeLit47 : ℕ := precomputed% 26775 0xfec1ca8b98cc6418
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 47)
    (fun v ↦ residualKernel.profStage1 v 47) 47)

/-- The check of the node `47`. -/
theorem nodeLit47_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 47)
      (fun v ↦ residualKernel.profStage1 v 47) 47 nodeLit47 = true := by
  decide +kernel

/-- The packed pairings at the node `48`. -/
def nodeLit48 : ℕ := precomputed% 26775 0x04086604477db0d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 48)
    (fun v ↦ residualKernel.profStage1 v 48) 48)

/-- The check of the node `48`. -/
theorem nodeLit48_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 48)
      (fun v ↦ residualKernel.profStage1 v 48) 48 nodeLit48 = true := by
  decide +kernel

/-- The packed pairings at the node `49`. -/
def nodeLit49 : ℕ := precomputed% 26775 0xb21a4c54d2b4122d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 49)
    (fun v ↦ residualKernel.profStage1 v 49) 49)

/-- The check of the node `49`. -/
theorem nodeLit49_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 49)
      (fun v ↦ residualKernel.profStage1 v 49) 49 nodeLit49 = true := by
  decide +kernel

/-- The packed pairings at the node `50`. -/
def nodeLit50 : ℕ := precomputed% 26775 0xc46855f77b865111
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 50)
    (fun v ↦ residualKernel.profStage1 v 50) 50)

/-- The check of the node `50`. -/
theorem nodeLit50_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 50)
      (fun v ↦ residualKernel.profStage1 v 50) 50 nodeLit50 = true := by
  decide +kernel

/-- The packed pairings at the node `51`. -/
def nodeLit51 : ℕ := precomputed% 26775 0x964b9c40d13af9ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 51)
    (fun v ↦ residualKernel.profStage1 v 51) 51)

/-- The check of the node `51`. -/
theorem nodeLit51_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 51)
      (fun v ↦ residualKernel.profStage1 v 51) 51 nodeLit51 = true := by
  decide +kernel

/-- The packed pairings at the node `52`. -/
def nodeLit52 : ℕ := precomputed% 26775 0xd613c5a4f820adb5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 52)
    (fun v ↦ residualKernel.profStage1 v 52) 52)

/-- The check of the node `52`. -/
theorem nodeLit52_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 52)
      (fun v ↦ residualKernel.profStage1 v 52) 52 nodeLit52 = true := by
  decide +kernel

/-- The packed pairings at the node `53`. -/
def nodeLit53 : ℕ := precomputed% 26775 0x33213cf2cbe450b0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 53)
    (fun v ↦ residualKernel.profStage1 v 53) 53)

/-- The check of the node `53`. -/
theorem nodeLit53_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 53)
      (fun v ↦ residualKernel.profStage1 v 53) 53 nodeLit53 = true := by
  decide +kernel

/-- The packed pairings at the node `54`. -/
def nodeLit54 : ℕ := precomputed% 26775 0x8b23980cdebdc513
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 54)
    (fun v ↦ residualKernel.profStage1 v 54) 54)

/-- The check of the node `54`. -/
theorem nodeLit54_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 54)
      (fun v ↦ residualKernel.profStage1 v 54) 54 nodeLit54 = true := by
  decide +kernel

/-- The packed pairings at the node `55`. -/
def nodeLit55 : ℕ := precomputed% 26775 0xac75ca2486c33b8b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 55)
    (fun v ↦ residualKernel.profStage1 v 55) 55)

/-- The check of the node `55`. -/
theorem nodeLit55_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 55)
      (fun v ↦ residualKernel.profStage1 v 55) 55 nodeLit55 = true := by
  decide +kernel

/-- The packed pairings at the node `56`. -/
def nodeLit56 : ℕ := precomputed% 26775 0xc984121a1d69d3b7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 56)
    (fun v ↦ residualKernel.profStage1 v 56) 56)

/-- The check of the node `56`. -/
theorem nodeLit56_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 56)
      (fun v ↦ residualKernel.profStage1 v 56) 56 nodeLit56 = true := by
  decide +kernel

/-- The packed pairings at the node `57`. -/
def nodeLit57 : ℕ := precomputed% 26775 0xb0d8716e75e44901
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 57)
    (fun v ↦ residualKernel.profStage1 v 57) 57)

/-- The check of the node `57`. -/
theorem nodeLit57_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 57)
      (fun v ↦ residualKernel.profStage1 v 57) 57 nodeLit57 = true := by
  decide +kernel

/-- The packed pairings at the node `58`. -/
def nodeLit58 : ℕ := precomputed% 26775 0xbb26c06a7ab8be17
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 58)
    (fun v ↦ residualKernel.profStage1 v 58) 58)

/-- The check of the node `58`. -/
theorem nodeLit58_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 58)
      (fun v ↦ residualKernel.profStage1 v 58) 58 nodeLit58 = true := by
  decide +kernel

/-- The packed pairings at the node `59`. -/
def nodeLit59 : ℕ := precomputed% 26775 0x7924818fedc616d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 59)
    (fun v ↦ residualKernel.profStage1 v 59) 59)

/-- The check of the node `59`. -/
theorem nodeLit59_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 59)
      (fun v ↦ residualKernel.profStage1 v 59) 59 nodeLit59 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
