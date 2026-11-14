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
# The residual pairings of the upper family at the nodes 720 to 734

For every node `j` of this range, `nodeLit720` to `nodeLit734` store the packed pairings of the 25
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

/-- The packed pairings at the node `720`. -/
def nodeLit720 : ℕ := precomputed% 26775 0x86cfd0884fe6d517
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 720)
    (fun v ↦ residualKernel.profStage1 v 720) 720)

/-- The check of the node `720`. -/
theorem nodeLit720_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 720)
      (fun v ↦ residualKernel.profStage1 v 720) 720 nodeLit720 = true := by
  decide +kernel

/-- The packed pairings at the node `721`. -/
def nodeLit721 : ℕ := precomputed% 26775 0x6f4b80e85284de19
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 721)
    (fun v ↦ residualKernel.profStage1 v 721) 721)

/-- The check of the node `721`. -/
theorem nodeLit721_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 721)
      (fun v ↦ residualKernel.profStage1 v 721) 721 nodeLit721 = true := by
  decide +kernel

/-- The packed pairings at the node `722`. -/
def nodeLit722 : ℕ := precomputed% 26775 0x71799618abbf2268
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 722)
    (fun v ↦ residualKernel.profStage1 v 722) 722)

/-- The check of the node `722`. -/
theorem nodeLit722_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 722)
      (fun v ↦ residualKernel.profStage1 v 722) 722 nodeLit722 = true := by
  decide +kernel

/-- The packed pairings at the node `723`. -/
def nodeLit723 : ℕ := precomputed% 26775 0x91f4bc63ad4efb13
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 723)
    (fun v ↦ residualKernel.profStage1 v 723) 723)

/-- The check of the node `723`. -/
theorem nodeLit723_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 723)
      (fun v ↦ residualKernel.profStage1 v 723) 723 nodeLit723 = true := by
  decide +kernel

/-- The packed pairings at the node `724`. -/
def nodeLit724 : ℕ := precomputed% 26775 0xab173d11f5eae8ac
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 724)
    (fun v ↦ residualKernel.profStage1 v 724) 724)

/-- The check of the node `724`. -/
theorem nodeLit724_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 724)
      (fun v ↦ residualKernel.profStage1 v 724) 724 nodeLit724 = true := by
  decide +kernel

/-- The packed pairings at the node `725`. -/
def nodeLit725 : ℕ := precomputed% 26775 0x24b6d4e0a66aeb6d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 725)
    (fun v ↦ residualKernel.profStage1 v 725) 725)

/-- The check of the node `725`. -/
theorem nodeLit725_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 725)
      (fun v ↦ residualKernel.profStage1 v 725) 725 nodeLit725 = true := by
  decide +kernel

/-- The packed pairings at the node `726`. -/
def nodeLit726 : ℕ := precomputed% 26775 0x661e4e4f406c47c5
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 726)
    (fun v ↦ residualKernel.profStage1 v 726) 726)

/-- The check of the node `726`. -/
theorem nodeLit726_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 726)
      (fun v ↦ residualKernel.profStage1 v 726) 726 nodeLit726 = true := by
  decide +kernel

/-- The packed pairings at the node `727`. -/
def nodeLit727 : ℕ := precomputed% 26775 0x079c34da0c1df9dc
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 727)
    (fun v ↦ residualKernel.profStage1 v 727) 727)

/-- The check of the node `727`. -/
theorem nodeLit727_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 727)
      (fun v ↦ residualKernel.profStage1 v 727) 727 nodeLit727 = true := by
  decide +kernel

/-- The packed pairings at the node `728`. -/
def nodeLit728 : ℕ := precomputed% 26775 0x9da71e7a25e69b72
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 728)
    (fun v ↦ residualKernel.profStage1 v 728) 728)

/-- The check of the node `728`. -/
theorem nodeLit728_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 728)
      (fun v ↦ residualKernel.profStage1 v 728) 728 nodeLit728 = true := by
  decide +kernel

/-- The packed pairings at the node `729`. -/
def nodeLit729 : ℕ := precomputed% 26775 0xf77c4154ab332af2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 729)
    (fun v ↦ residualKernel.profStage1 v 729) 729)

/-- The check of the node `729`. -/
theorem nodeLit729_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 729)
      (fun v ↦ residualKernel.profStage1 v 729) 729 nodeLit729 = true := by
  decide +kernel

/-- The packed pairings at the node `730`. -/
def nodeLit730 : ℕ := precomputed% 26775 0x37bcee2d8c67ee3d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 730)
    (fun v ↦ residualKernel.profStage1 v 730) 730)

/-- The check of the node `730`. -/
theorem nodeLit730_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 730)
      (fun v ↦ residualKernel.profStage1 v 730) 730 nodeLit730 = true := by
  decide +kernel

/-- The packed pairings at the node `731`. -/
def nodeLit731 : ℕ := precomputed% 26775 0x54f0d3dc42f6e07c
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 731)
    (fun v ↦ residualKernel.profStage1 v 731) 731)

/-- The check of the node `731`. -/
theorem nodeLit731_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 731)
      (fun v ↦ residualKernel.profStage1 v 731) 731 nodeLit731 = true := by
  decide +kernel

/-- The packed pairings at the node `732`. -/
def nodeLit732 : ℕ := precomputed% 26775 0xf5ad3aa828b65677
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 732)
    (fun v ↦ residualKernel.profStage1 v 732) 732)

/-- The check of the node `732`. -/
theorem nodeLit732_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 732)
      (fun v ↦ residualKernel.profStage1 v 732) 732 nodeLit732 = true := by
  decide +kernel

/-- The packed pairings at the node `733`. -/
def nodeLit733 : ℕ := precomputed% 26775 0xf7e0cf1ad3ef4ce2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 733)
    (fun v ↦ residualKernel.profStage1 v 733) 733)

/-- The check of the node `733`. -/
theorem nodeLit733_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 733)
      (fun v ↦ residualKernel.profStage1 v 733) 733 nodeLit733 = true := by
  decide +kernel

/-- The packed pairings at the node `734`. -/
def nodeLit734 : ℕ := precomputed% 26775 0x210fcfd165be03d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 734)
    (fun v ↦ residualKernel.profStage1 v 734) 734)

/-- The check of the node `734`. -/
theorem nodeLit734_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 734)
      (fun v ↦ residualKernel.profStage1 v 734) 734 nodeLit734 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
