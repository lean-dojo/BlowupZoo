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
# The residual pairings of the upper family at the nodes 615 to 629

For every node `j` of this range, `nodeLit615` to `nodeLit629` store the packed pairings of the 25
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

/-- The packed pairings at the node `615`. -/
def nodeLit615 : ℕ := precomputed% 26775 0xdf98b074a6fcad57
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 615)
    (fun v ↦ residualKernel.profStage1 v 615) 615)

/-- The check of the node `615`. -/
theorem nodeLit615_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 615)
      (fun v ↦ residualKernel.profStage1 v 615) 615 nodeLit615 = true := by
  decide +kernel

/-- The packed pairings at the node `616`. -/
def nodeLit616 : ℕ := precomputed% 26775 0x032fca50c46d637c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 616)
    (fun v ↦ residualKernel.profStage1 v 616) 616)

/-- The check of the node `616`. -/
theorem nodeLit616_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 616)
      (fun v ↦ residualKernel.profStage1 v 616) 616 nodeLit616 = true := by
  decide +kernel

/-- The packed pairings at the node `617`. -/
def nodeLit617 : ℕ := precomputed% 26775 0x751f4699e684e766
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 617)
    (fun v ↦ residualKernel.profStage1 v 617) 617)

/-- The check of the node `617`. -/
theorem nodeLit617_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 617)
      (fun v ↦ residualKernel.profStage1 v 617) 617 nodeLit617 = true := by
  decide +kernel

/-- The packed pairings at the node `618`. -/
def nodeLit618 : ℕ := precomputed% 26775 0xd943b5f7a100ea74
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 618)
    (fun v ↦ residualKernel.profStage1 v 618) 618)

/-- The check of the node `618`. -/
theorem nodeLit618_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 618)
      (fun v ↦ residualKernel.profStage1 v 618) 618 nodeLit618 = true := by
  decide +kernel

/-- The packed pairings at the node `619`. -/
def nodeLit619 : ℕ := precomputed% 26775 0x7e271ea9945c948e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 619)
    (fun v ↦ residualKernel.profStage1 v 619) 619)

/-- The check of the node `619`. -/
theorem nodeLit619_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 619)
      (fun v ↦ residualKernel.profStage1 v 619) 619 nodeLit619 = true := by
  decide +kernel

/-- The packed pairings at the node `620`. -/
def nodeLit620 : ℕ := precomputed% 26775 0x00800f39260224ba
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 620)
    (fun v ↦ residualKernel.profStage1 v 620) 620)

/-- The check of the node `620`. -/
theorem nodeLit620_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 620)
      (fun v ↦ residualKernel.profStage1 v 620) 620 nodeLit620 = true := by
  decide +kernel

/-- The packed pairings at the node `621`. -/
def nodeLit621 : ℕ := precomputed% 26775 0xd80d25eaf39e10b4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 621)
    (fun v ↦ residualKernel.profStage1 v 621) 621)

/-- The check of the node `621`. -/
theorem nodeLit621_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 621)
      (fun v ↦ residualKernel.profStage1 v 621) 621 nodeLit621 = true := by
  decide +kernel

/-- The packed pairings at the node `622`. -/
def nodeLit622 : ℕ := precomputed% 26775 0x62dc6d4db23b71d2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 622)
    (fun v ↦ residualKernel.profStage1 v 622) 622)

/-- The check of the node `622`. -/
theorem nodeLit622_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 622)
      (fun v ↦ residualKernel.profStage1 v 622) 622 nodeLit622 = true := by
  decide +kernel

/-- The packed pairings at the node `623`. -/
def nodeLit623 : ℕ := precomputed% 26775 0x6a9ef7621a12cf28
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 623)
    (fun v ↦ residualKernel.profStage1 v 623) 623)

/-- The check of the node `623`. -/
theorem nodeLit623_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 623)
      (fun v ↦ residualKernel.profStage1 v 623) 623 nodeLit623 = true := by
  decide +kernel

/-- The packed pairings at the node `624`. -/
def nodeLit624 : ℕ := precomputed% 26775 0xcff8c9778620c26f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 624)
    (fun v ↦ residualKernel.profStage1 v 624) 624)

/-- The check of the node `624`. -/
theorem nodeLit624_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 624)
      (fun v ↦ residualKernel.profStage1 v 624) 624 nodeLit624 = true := by
  decide +kernel

/-- The packed pairings at the node `625`. -/
def nodeLit625 : ℕ := precomputed% 26775 0x692a0dd2ab665eee
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 625)
    (fun v ↦ residualKernel.profStage1 v 625) 625)

/-- The check of the node `625`. -/
theorem nodeLit625_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 625)
      (fun v ↦ residualKernel.profStage1 v 625) 625 nodeLit625 = true := by
  decide +kernel

/-- The packed pairings at the node `626`. -/
def nodeLit626 : ℕ := precomputed% 26775 0x168ca34fd764d391
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 626)
    (fun v ↦ residualKernel.profStage1 v 626) 626)

/-- The check of the node `626`. -/
theorem nodeLit626_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 626)
      (fun v ↦ residualKernel.profStage1 v 626) 626 nodeLit626 = true := by
  decide +kernel

/-- The packed pairings at the node `627`. -/
def nodeLit627 : ℕ := precomputed% 26775 0x779ede49df8067db
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 627)
    (fun v ↦ residualKernel.profStage1 v 627) 627)

/-- The check of the node `627`. -/
theorem nodeLit627_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 627)
      (fun v ↦ residualKernel.profStage1 v 627) 627 nodeLit627 = true := by
  decide +kernel

/-- The packed pairings at the node `628`. -/
def nodeLit628 : ℕ := precomputed% 26775 0xdc2414588d64b64f
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 628)
    (fun v ↦ residualKernel.profStage1 v 628) 628)

/-- The check of the node `628`. -/
theorem nodeLit628_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 628)
      (fun v ↦ residualKernel.profStage1 v 628) 628 nodeLit628 = true := by
  decide +kernel

/-- The packed pairings at the node `629`. -/
def nodeLit629 : ℕ := precomputed% 26775 0x4a9b22a73f7cf468
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 629)
    (fun v ↦ residualKernel.profStage1 v 629) 629)

/-- The check of the node `629`. -/
theorem nodeLit629_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 629)
      (fun v ↦ residualKernel.profStage1 v 629) 629 nodeLit629 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
