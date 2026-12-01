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
# The residual pairings of the upper family at the nodes 990 to 1019

For every node `j` of this range, `nodeLit990` to `nodeLit1019` store the packed pairings of the 25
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

/-- The packed pairings at the node `990`. -/
def nodeLit990 : ℕ := precomputed% 26775 0x28f59d60f60af4ec
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 990)
    (fun v ↦ residualKernel.profStage1 v 990) 990)

/-- The check of the node `990`. -/
theorem nodeLit990_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 990)
      (fun v ↦ residualKernel.profStage1 v 990) 990 nodeLit990 = true := by
  decide +kernel

/-- The packed pairings at the node `991`. -/
def nodeLit991 : ℕ := precomputed% 26775 0xa68b481ee1c9cc98
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 991)
    (fun v ↦ residualKernel.profStage1 v 991) 991)

/-- The check of the node `991`. -/
theorem nodeLit991_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 991)
      (fun v ↦ residualKernel.profStage1 v 991) 991 nodeLit991 = true := by
  decide +kernel

/-- The packed pairings at the node `992`. -/
def nodeLit992 : ℕ := precomputed% 26775 0x7497492ceebe2510
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 992)
    (fun v ↦ residualKernel.profStage1 v 992) 992)

/-- The check of the node `992`. -/
theorem nodeLit992_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 992)
      (fun v ↦ residualKernel.profStage1 v 992) 992 nodeLit992 = true := by
  decide +kernel

/-- The packed pairings at the node `993`. -/
def nodeLit993 : ℕ := precomputed% 26775 0x49c765bf754d8f11
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 993)
    (fun v ↦ residualKernel.profStage1 v 993) 993)

/-- The check of the node `993`. -/
theorem nodeLit993_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 993)
      (fun v ↦ residualKernel.profStage1 v 993) 993 nodeLit993 = true := by
  decide +kernel

/-- The packed pairings at the node `994`. -/
def nodeLit994 : ℕ := precomputed% 26775 0x59903fdc340aeeef
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 994)
    (fun v ↦ residualKernel.profStage1 v 994) 994)

/-- The check of the node `994`. -/
theorem nodeLit994_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 994)
      (fun v ↦ residualKernel.profStage1 v 994) 994 nodeLit994 = true := by
  decide +kernel

/-- The packed pairings at the node `995`. -/
def nodeLit995 : ℕ := precomputed% 26775 0xee962da96f512baa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 995)
    (fun v ↦ residualKernel.profStage1 v 995) 995)

/-- The check of the node `995`. -/
theorem nodeLit995_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 995)
      (fun v ↦ residualKernel.profStage1 v 995) 995 nodeLit995 = true := by
  decide +kernel

/-- The packed pairings at the node `996`. -/
def nodeLit996 : ℕ := precomputed% 26775 0x5c2cd0e7ff66f21d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 996)
    (fun v ↦ residualKernel.profStage1 v 996) 996)

/-- The check of the node `996`. -/
theorem nodeLit996_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 996)
      (fun v ↦ residualKernel.profStage1 v 996) 996 nodeLit996 = true := by
  decide +kernel

/-- The packed pairings at the node `997`. -/
def nodeLit997 : ℕ := precomputed% 26775 0x69cc2ebd842b3a71
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 997)
    (fun v ↦ residualKernel.profStage1 v 997) 997)

/-- The check of the node `997`. -/
theorem nodeLit997_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 997)
      (fun v ↦ residualKernel.profStage1 v 997) 997 nodeLit997 = true := by
  decide +kernel

/-- The packed pairings at the node `998`. -/
def nodeLit998 : ℕ := precomputed% 26775 0xd1ef1e95393993c9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 998)
    (fun v ↦ residualKernel.profStage1 v 998) 998)

/-- The check of the node `998`. -/
theorem nodeLit998_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 998)
      (fun v ↦ residualKernel.profStage1 v 998) 998 nodeLit998 = true := by
  decide +kernel

/-- The packed pairings at the node `999`. -/
def nodeLit999 : ℕ := precomputed% 26775 0xe3ab19865c74ecc7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 999)
    (fun v ↦ residualKernel.profStage1 v 999) 999)

/-- The check of the node `999`. -/
theorem nodeLit999_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 999)
      (fun v ↦ residualKernel.profStage1 v 999) 999 nodeLit999 = true := by
  decide +kernel

/-- The packed pairings at the node `1000`. -/
def nodeLit1000 : ℕ := precomputed% 26775 0xecd82cd7938c233a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1000)
    (fun v ↦ residualKernel.profStage1 v 1000) 1000)

/-- The check of the node `1000`. -/
theorem nodeLit1000_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1000)
      (fun v ↦ residualKernel.profStage1 v 1000) 1000 nodeLit1000 = true := by
  decide +kernel

/-- The packed pairings at the node `1001`. -/
def nodeLit1001 : ℕ := precomputed% 26775 0xa6aa338a752f426a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1001)
    (fun v ↦ residualKernel.profStage1 v 1001) 1001)

/-- The check of the node `1001`. -/
theorem nodeLit1001_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1001)
      (fun v ↦ residualKernel.profStage1 v 1001) 1001 nodeLit1001 = true := by
  decide +kernel

/-- The packed pairings at the node `1002`. -/
def nodeLit1002 : ℕ := precomputed% 26775 0x0d2ba9ced70f158b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1002)
    (fun v ↦ residualKernel.profStage1 v 1002) 1002)

/-- The check of the node `1002`. -/
theorem nodeLit1002_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1002)
      (fun v ↦ residualKernel.profStage1 v 1002) 1002 nodeLit1002 = true := by
  decide +kernel

/-- The packed pairings at the node `1003`. -/
def nodeLit1003 : ℕ := precomputed% 26775 0xff67b728026dffd8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1003)
    (fun v ↦ residualKernel.profStage1 v 1003) 1003)

/-- The check of the node `1003`. -/
theorem nodeLit1003_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1003)
      (fun v ↦ residualKernel.profStage1 v 1003) 1003 nodeLit1003 = true := by
  decide +kernel

/-- The packed pairings at the node `1004`. -/
def nodeLit1004 : ℕ := precomputed% 26775 0xfba766c9d9b6f7be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1004)
    (fun v ↦ residualKernel.profStage1 v 1004) 1004)

/-- The check of the node `1004`. -/
theorem nodeLit1004_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1004)
      (fun v ↦ residualKernel.profStage1 v 1004) 1004 nodeLit1004 = true := by
  decide +kernel

/-- The packed pairings at the node `1005`. -/
def nodeLit1005 : ℕ := precomputed% 26775 0x364f67ca12a09ec4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1005)
    (fun v ↦ residualKernel.profStage1 v 1005) 1005)

/-- The check of the node `1005`. -/
theorem nodeLit1005_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1005)
      (fun v ↦ residualKernel.profStage1 v 1005) 1005 nodeLit1005 = true := by
  decide +kernel

/-- The packed pairings at the node `1006`. -/
def nodeLit1006 : ℕ := precomputed% 26775 0xc0a4a1a3d72e8866
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1006)
    (fun v ↦ residualKernel.profStage1 v 1006) 1006)

/-- The check of the node `1006`. -/
theorem nodeLit1006_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1006)
      (fun v ↦ residualKernel.profStage1 v 1006) 1006 nodeLit1006 = true := by
  decide +kernel

/-- The packed pairings at the node `1007`. -/
def nodeLit1007 : ℕ := precomputed% 26775 0x52348610c0331dd1
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1007)
    (fun v ↦ residualKernel.profStage1 v 1007) 1007)

/-- The check of the node `1007`. -/
theorem nodeLit1007_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1007)
      (fun v ↦ residualKernel.profStage1 v 1007) 1007 nodeLit1007 = true := by
  decide +kernel

/-- The packed pairings at the node `1008`. -/
def nodeLit1008 : ℕ := precomputed% 26775 0x926cb377e55df872
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1008)
    (fun v ↦ residualKernel.profStage1 v 1008) 1008)

/-- The check of the node `1008`. -/
theorem nodeLit1008_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1008)
      (fun v ↦ residualKernel.profStage1 v 1008) 1008 nodeLit1008 = true := by
  decide +kernel

/-- The packed pairings at the node `1009`. -/
def nodeLit1009 : ℕ := precomputed% 26775 0xdb9b1ee0642c6b25
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1009)
    (fun v ↦ residualKernel.profStage1 v 1009) 1009)

/-- The check of the node `1009`. -/
theorem nodeLit1009_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1009)
      (fun v ↦ residualKernel.profStage1 v 1009) 1009 nodeLit1009 = true := by
  decide +kernel

/-- The packed pairings at the node `1010`. -/
def nodeLit1010 : ℕ := precomputed% 26775 0x59a8566eaf7d0b06
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1010)
    (fun v ↦ residualKernel.profStage1 v 1010) 1010)

/-- The check of the node `1010`. -/
theorem nodeLit1010_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1010)
      (fun v ↦ residualKernel.profStage1 v 1010) 1010 nodeLit1010 = true := by
  decide +kernel

/-- The packed pairings at the node `1011`. -/
def nodeLit1011 : ℕ := precomputed% 26775 0xbad0d8f7b8213ceb
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1011)
    (fun v ↦ residualKernel.profStage1 v 1011) 1011)

/-- The check of the node `1011`. -/
theorem nodeLit1011_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1011)
      (fun v ↦ residualKernel.profStage1 v 1011) 1011 nodeLit1011 = true := by
  decide +kernel

/-- The packed pairings at the node `1012`. -/
def nodeLit1012 : ℕ := precomputed% 26775 0xf4293fc3a60f9cf7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1012)
    (fun v ↦ residualKernel.profStage1 v 1012) 1012)

/-- The check of the node `1012`. -/
theorem nodeLit1012_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1012)
      (fun v ↦ residualKernel.profStage1 v 1012) 1012 nodeLit1012 = true := by
  decide +kernel

/-- The packed pairings at the node `1013`. -/
def nodeLit1013 : ℕ := precomputed% 26775 0x661020bfac9797f7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1013)
    (fun v ↦ residualKernel.profStage1 v 1013) 1013)

/-- The check of the node `1013`. -/
theorem nodeLit1013_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1013)
      (fun v ↦ residualKernel.profStage1 v 1013) 1013 nodeLit1013 = true := by
  decide +kernel

/-- The packed pairings at the node `1014`. -/
def nodeLit1014 : ℕ := precomputed% 26775 0x340a7814147c89f7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1014)
    (fun v ↦ residualKernel.profStage1 v 1014) 1014)

/-- The check of the node `1014`. -/
theorem nodeLit1014_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1014)
      (fun v ↦ residualKernel.profStage1 v 1014) 1014 nodeLit1014 = true := by
  decide +kernel

/-- The packed pairings at the node `1015`. -/
def nodeLit1015 : ℕ := precomputed% 26775 0x1b50794a56106eb3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1015)
    (fun v ↦ residualKernel.profStage1 v 1015) 1015)

/-- The check of the node `1015`. -/
theorem nodeLit1015_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1015)
      (fun v ↦ residualKernel.profStage1 v 1015) 1015 nodeLit1015 = true := by
  decide +kernel

/-- The packed pairings at the node `1016`. -/
def nodeLit1016 : ℕ := precomputed% 26775 0x8763aad8d8ab9287
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1016)
    (fun v ↦ residualKernel.profStage1 v 1016) 1016)

/-- The check of the node `1016`. -/
theorem nodeLit1016_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1016)
      (fun v ↦ residualKernel.profStage1 v 1016) 1016 nodeLit1016 = true := by
  decide +kernel

/-- The packed pairings at the node `1017`. -/
def nodeLit1017 : ℕ := precomputed% 26775 0x2ee7014967a27505
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1017)
    (fun v ↦ residualKernel.profStage1 v 1017) 1017)

/-- The check of the node `1017`. -/
theorem nodeLit1017_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1017)
      (fun v ↦ residualKernel.profStage1 v 1017) 1017 nodeLit1017 = true := by
  decide +kernel

/-- The packed pairings at the node `1018`. -/
def nodeLit1018 : ℕ := precomputed% 26775 0xca35d9f55885b2aa
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1018)
    (fun v ↦ residualKernel.profStage1 v 1018) 1018)

/-- The check of the node `1018`. -/
theorem nodeLit1018_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1018)
      (fun v ↦ residualKernel.profStage1 v 1018) 1018 nodeLit1018 = true := by
  decide +kernel

/-- The packed pairings at the node `1019`. -/
def nodeLit1019 : ℕ := precomputed% 26775 0x67003d1453fe9cfc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1019)
    (fun v ↦ residualKernel.profStage1 v 1019) 1019)

/-- The check of the node `1019`. -/
theorem nodeLit1019_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 1019)
      (fun v ↦ residualKernel.profStage1 v 1019) 1019 nodeLit1019 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
