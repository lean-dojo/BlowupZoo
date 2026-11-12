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
# The residual pairings of the lower family at the nodes 990 to 1004

For every node `j` of this range, `nodeLit990` to `nodeLit1004` store the packed pairings of the 25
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

/-- The packed pairings at the node `990`. -/
def nodeLit990 : ℕ := precomputed% 26775 0x15d00750a3617b01
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 990)
    (fun v ↦ residualKernel.profStage1 v 990) 990)

/-- The check of the node `990`. -/
theorem nodeLit990_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 990)
      (fun v ↦ residualKernel.profStage1 v 990) 990 nodeLit990 = true := by
  decide +kernel

/-- The packed pairings at the node `991`. -/
def nodeLit991 : ℕ := precomputed% 26775 0x530b075bb808967f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 991)
    (fun v ↦ residualKernel.profStage1 v 991) 991)

/-- The check of the node `991`. -/
theorem nodeLit991_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 991)
      (fun v ↦ residualKernel.profStage1 v 991) 991 nodeLit991 = true := by
  decide +kernel

/-- The packed pairings at the node `992`. -/
def nodeLit992 : ℕ := precomputed% 26775 0x937c6c10d5790db5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 992)
    (fun v ↦ residualKernel.profStage1 v 992) 992)

/-- The check of the node `992`. -/
theorem nodeLit992_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 992)
      (fun v ↦ residualKernel.profStage1 v 992) 992 nodeLit992 = true := by
  decide +kernel

/-- The packed pairings at the node `993`. -/
def nodeLit993 : ℕ := precomputed% 26775 0x7b49d887afa4701f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 993)
    (fun v ↦ residualKernel.profStage1 v 993) 993)

/-- The check of the node `993`. -/
theorem nodeLit993_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 993)
      (fun v ↦ residualKernel.profStage1 v 993) 993 nodeLit993 = true := by
  decide +kernel

/-- The packed pairings at the node `994`. -/
def nodeLit994 : ℕ := precomputed% 26775 0x2368bd07cb8a64e3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 994)
    (fun v ↦ residualKernel.profStage1 v 994) 994)

/-- The check of the node `994`. -/
theorem nodeLit994_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 994)
      (fun v ↦ residualKernel.profStage1 v 994) 994 nodeLit994 = true := by
  decide +kernel

/-- The packed pairings at the node `995`. -/
def nodeLit995 : ℕ := precomputed% 26775 0xa029bbda3e8847f1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 995)
    (fun v ↦ residualKernel.profStage1 v 995) 995)

/-- The check of the node `995`. -/
theorem nodeLit995_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 995)
      (fun v ↦ residualKernel.profStage1 v 995) 995 nodeLit995 = true := by
  decide +kernel

/-- The packed pairings at the node `996`. -/
def nodeLit996 : ℕ := precomputed% 26775 0x08664ababc58b130
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 996)
    (fun v ↦ residualKernel.profStage1 v 996) 996)

/-- The check of the node `996`. -/
theorem nodeLit996_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 996)
      (fun v ↦ residualKernel.profStage1 v 996) 996 nodeLit996 = true := by
  decide +kernel

/-- The packed pairings at the node `997`. -/
def nodeLit997 : ℕ := precomputed% 26775 0x3f22071aa889bf88
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 997)
    (fun v ↦ residualKernel.profStage1 v 997) 997)

/-- The check of the node `997`. -/
theorem nodeLit997_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 997)
      (fun v ↦ residualKernel.profStage1 v 997) 997 nodeLit997 = true := by
  decide +kernel

/-- The packed pairings at the node `998`. -/
def nodeLit998 : ℕ := precomputed% 26775 0x74c62e4a8d5e48ae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 998)
    (fun v ↦ residualKernel.profStage1 v 998) 998)

/-- The check of the node `998`. -/
theorem nodeLit998_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 998)
      (fun v ↦ residualKernel.profStage1 v 998) 998 nodeLit998 = true := by
  decide +kernel

/-- The packed pairings at the node `999`. -/
def nodeLit999 : ℕ := precomputed% 26775 0xe6394e1ef4af71ae
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 999)
    (fun v ↦ residualKernel.profStage1 v 999) 999)

/-- The check of the node `999`. -/
theorem nodeLit999_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 999)
      (fun v ↦ residualKernel.profStage1 v 999) 999 nodeLit999 = true := by
  decide +kernel

/-- The packed pairings at the node `1000`. -/
def nodeLit1000 : ℕ := precomputed% 26775 0xbfff3d1b67e8a9ff
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1000)
    (fun v ↦ residualKernel.profStage1 v 1000) 1000)

/-- The check of the node `1000`. -/
theorem nodeLit1000_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1000)
      (fun v ↦ residualKernel.profStage1 v 1000) 1000 nodeLit1000 = true := by
  decide +kernel

/-- The packed pairings at the node `1001`. -/
def nodeLit1001 : ℕ := precomputed% 26775 0xe1687dc9f643c87a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1001)
    (fun v ↦ residualKernel.profStage1 v 1001) 1001)

/-- The check of the node `1001`. -/
theorem nodeLit1001_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1001)
      (fun v ↦ residualKernel.profStage1 v 1001) 1001 nodeLit1001 = true := by
  decide +kernel

/-- The packed pairings at the node `1002`. -/
def nodeLit1002 : ℕ := precomputed% 26775 0xea6ff806798bf253
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1002)
    (fun v ↦ residualKernel.profStage1 v 1002) 1002)

/-- The check of the node `1002`. -/
theorem nodeLit1002_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1002)
      (fun v ↦ residualKernel.profStage1 v 1002) 1002 nodeLit1002 = true := by
  decide +kernel

/-- The packed pairings at the node `1003`. -/
def nodeLit1003 : ℕ := precomputed% 26775 0xe301bdac51c6650b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1003)
    (fun v ↦ residualKernel.profStage1 v 1003) 1003)

/-- The check of the node `1003`. -/
theorem nodeLit1003_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1003)
      (fun v ↦ residualKernel.profStage1 v 1003) 1003 nodeLit1003 = true := by
  decide +kernel

/-- The packed pairings at the node `1004`. -/
def nodeLit1004 : ℕ := precomputed% 26775 0x8b4df1239b2b81d6
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1004)
    (fun v ↦ residualKernel.profStage1 v 1004) 1004)

/-- The check of the node `1004`. -/
theorem nodeLit1004_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1004)
      (fun v ↦ residualKernel.profStage1 v 1004) 1004 nodeLit1004 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
