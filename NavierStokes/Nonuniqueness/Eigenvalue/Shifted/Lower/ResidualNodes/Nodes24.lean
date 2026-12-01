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
# The residual pairings of the lower family at the nodes 720 to 749

For every node `j` of this range, `nodeLit720` to `nodeLit749` store the packed pairings of the 25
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

/-- The packed pairings at the node `720`. -/
def nodeLit720 : ℕ := precomputed% 26775 0x0985177a0946a79a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 720)
    (fun v ↦ residualKernel.profStage1 v 720) 720)

/-- The check of the node `720`. -/
theorem nodeLit720_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 720)
      (fun v ↦ residualKernel.profStage1 v 720) 720 nodeLit720 = true := by
  decide +kernel

/-- The packed pairings at the node `721`. -/
def nodeLit721 : ℕ := precomputed% 26775 0xc81f4086b9f3c5f0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 721)
    (fun v ↦ residualKernel.profStage1 v 721) 721)

/-- The check of the node `721`. -/
theorem nodeLit721_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 721)
      (fun v ↦ residualKernel.profStage1 v 721) 721 nodeLit721 = true := by
  decide +kernel

/-- The packed pairings at the node `722`. -/
def nodeLit722 : ℕ := precomputed% 26775 0xe91f5fcaf6e2cc1a
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 722)
    (fun v ↦ residualKernel.profStage1 v 722) 722)

/-- The check of the node `722`. -/
theorem nodeLit722_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 722)
      (fun v ↦ residualKernel.profStage1 v 722) 722 nodeLit722 = true := by
  decide +kernel

/-- The packed pairings at the node `723`. -/
def nodeLit723 : ℕ := precomputed% 26775 0x31e8dd28684556ab
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 723)
    (fun v ↦ residualKernel.profStage1 v 723) 723)

/-- The check of the node `723`. -/
theorem nodeLit723_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 723)
      (fun v ↦ residualKernel.profStage1 v 723) 723 nodeLit723 = true := by
  decide +kernel

/-- The packed pairings at the node `724`. -/
def nodeLit724 : ℕ := precomputed% 26775 0x2d8d9fc7aea74b63
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 724)
    (fun v ↦ residualKernel.profStage1 v 724) 724)

/-- The check of the node `724`. -/
theorem nodeLit724_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 724)
      (fun v ↦ residualKernel.profStage1 v 724) 724 nodeLit724 = true := by
  decide +kernel

/-- The packed pairings at the node `725`. -/
def nodeLit725 : ℕ := precomputed% 26775 0x21c42f96aea5b4d3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 725)
    (fun v ↦ residualKernel.profStage1 v 725) 725)

/-- The check of the node `725`. -/
theorem nodeLit725_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 725)
      (fun v ↦ residualKernel.profStage1 v 725) 725 nodeLit725 = true := by
  decide +kernel

/-- The packed pairings at the node `726`. -/
def nodeLit726 : ℕ := precomputed% 26775 0xdbfedc153ddaa194
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 726)
    (fun v ↦ residualKernel.profStage1 v 726) 726)

/-- The check of the node `726`. -/
theorem nodeLit726_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 726)
      (fun v ↦ residualKernel.profStage1 v 726) 726 nodeLit726 = true := by
  decide +kernel

/-- The packed pairings at the node `727`. -/
def nodeLit727 : ℕ := precomputed% 26775 0x434aa46c5f8f6db9
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 727)
    (fun v ↦ residualKernel.profStage1 v 727) 727)

/-- The check of the node `727`. -/
theorem nodeLit727_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 727)
      (fun v ↦ residualKernel.profStage1 v 727) 727 nodeLit727 = true := by
  decide +kernel

/-- The packed pairings at the node `728`. -/
def nodeLit728 : ℕ := precomputed% 26775 0xbae2a92551bbacc2
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 728)
    (fun v ↦ residualKernel.profStage1 v 728) 728)

/-- The check of the node `728`. -/
theorem nodeLit728_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 728)
      (fun v ↦ residualKernel.profStage1 v 728) 728 nodeLit728 = true := by
  decide +kernel

/-- The packed pairings at the node `729`. -/
def nodeLit729 : ℕ := precomputed% 26775 0xa0685a12bb0bf7d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 729)
    (fun v ↦ residualKernel.profStage1 v 729) 729)

/-- The check of the node `729`. -/
theorem nodeLit729_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 729)
      (fun v ↦ residualKernel.profStage1 v 729) 729 nodeLit729 = true := by
  decide +kernel

/-- The packed pairings at the node `730`. -/
def nodeLit730 : ℕ := precomputed% 26775 0xa00c7404f64fbc0d
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 730)
    (fun v ↦ residualKernel.profStage1 v 730) 730)

/-- The check of the node `730`. -/
theorem nodeLit730_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 730)
      (fun v ↦ residualKernel.profStage1 v 730) 730 nodeLit730 = true := by
  decide +kernel

/-- The packed pairings at the node `731`. -/
def nodeLit731 : ℕ := precomputed% 26775 0x182ed964d90ca3d0
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 731)
    (fun v ↦ residualKernel.profStage1 v 731) 731)

/-- The check of the node `731`. -/
theorem nodeLit731_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 731)
      (fun v ↦ residualKernel.profStage1 v 731) 731 nodeLit731 = true := by
  decide +kernel

/-- The packed pairings at the node `732`. -/
def nodeLit732 : ℕ := precomputed% 26775 0x2f997900d0c58c81
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 732)
    (fun v ↦ residualKernel.profStage1 v 732) 732)

/-- The check of the node `732`. -/
theorem nodeLit732_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 732)
      (fun v ↦ residualKernel.profStage1 v 732) 732 nodeLit732 = true := by
  decide +kernel

/-- The packed pairings at the node `733`. -/
def nodeLit733 : ℕ := precomputed% 26775 0x62aa3a61f93ea0e3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 733)
    (fun v ↦ residualKernel.profStage1 v 733) 733)

/-- The check of the node `733`. -/
theorem nodeLit733_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 733)
      (fun v ↦ residualKernel.profStage1 v 733) 733 nodeLit733 = true := by
  decide +kernel

/-- The packed pairings at the node `734`. -/
def nodeLit734 : ℕ := precomputed% 26775 0x37103741427b40c7
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 734)
    (fun v ↦ residualKernel.profStage1 v 734) 734)

/-- The check of the node `734`. -/
theorem nodeLit734_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 734)
      (fun v ↦ residualKernel.profStage1 v 734) 734 nodeLit734 = true := by
  decide +kernel

/-- The packed pairings at the node `735`. -/
def nodeLit735 : ℕ := precomputed% 26775 0x5429db31f2dce04b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 735)
    (fun v ↦ residualKernel.profStage1 v 735) 735)

/-- The check of the node `735`. -/
theorem nodeLit735_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 735)
      (fun v ↦ residualKernel.profStage1 v 735) 735 nodeLit735 = true := by
  decide +kernel

/-- The packed pairings at the node `736`. -/
def nodeLit736 : ℕ := precomputed% 26775 0xeddd81b273980005
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 736)
    (fun v ↦ residualKernel.profStage1 v 736) 736)

/-- The check of the node `736`. -/
theorem nodeLit736_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 736)
      (fun v ↦ residualKernel.profStage1 v 736) 736 nodeLit736 = true := by
  decide +kernel

/-- The packed pairings at the node `737`. -/
def nodeLit737 : ℕ := precomputed% 26775 0x242c4d68d7e18ba3
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 737)
    (fun v ↦ residualKernel.profStage1 v 737) 737)

/-- The check of the node `737`. -/
theorem nodeLit737_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 737)
      (fun v ↦ residualKernel.profStage1 v 737) 737 nodeLit737 = true := by
  decide +kernel

/-- The packed pairings at the node `738`. -/
def nodeLit738 : ℕ := precomputed% 26775 0x158b76103ae536d4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 738)
    (fun v ↦ residualKernel.profStage1 v 738) 738)

/-- The check of the node `738`. -/
theorem nodeLit738_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 738)
      (fun v ↦ residualKernel.profStage1 v 738) 738 nodeLit738 = true := by
  decide +kernel

/-- The packed pairings at the node `739`. -/
def nodeLit739 : ℕ := precomputed% 26775 0x996be51e18a531be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 739)
    (fun v ↦ residualKernel.profStage1 v 739) 739)

/-- The check of the node `739`. -/
theorem nodeLit739_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 739)
      (fun v ↦ residualKernel.profStage1 v 739) 739 nodeLit739 = true := by
  decide +kernel

/-- The packed pairings at the node `740`. -/
def nodeLit740 : ℕ := precomputed% 26775 0x3af480d4c615e5e8
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 740)
    (fun v ↦ residualKernel.profStage1 v 740) 740)

/-- The check of the node `740`. -/
theorem nodeLit740_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 740)
      (fun v ↦ residualKernel.profStage1 v 740) 740 nodeLit740 = true := by
  decide +kernel

/-- The packed pairings at the node `741`. -/
def nodeLit741 : ℕ := precomputed% 26775 0xb1af61e011669777
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 741)
    (fun v ↦ residualKernel.profStage1 v 741) 741)

/-- The check of the node `741`. -/
theorem nodeLit741_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 741)
      (fun v ↦ residualKernel.profStage1 v 741) 741 nodeLit741 = true := by
  decide +kernel

/-- The packed pairings at the node `742`. -/
def nodeLit742 : ℕ := precomputed% 26775 0xd2579ec425d405e4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 742)
    (fun v ↦ residualKernel.profStage1 v 742) 742)

/-- The check of the node `742`. -/
theorem nodeLit742_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 742)
      (fun v ↦ residualKernel.profStage1 v 742) 742 nodeLit742 = true := by
  decide +kernel

/-- The packed pairings at the node `743`. -/
def nodeLit743 : ℕ := precomputed% 26775 0x09ef1bc5466be8a4
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 743)
    (fun v ↦ residualKernel.profStage1 v 743) 743)

/-- The check of the node `743`. -/
theorem nodeLit743_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 743)
      (fun v ↦ residualKernel.profStage1 v 743) 743 nodeLit743 = true := by
  decide +kernel

/-- The packed pairings at the node `744`. -/
def nodeLit744 : ℕ := precomputed% 26775 0x8f115994cb50061e
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 744)
    (fun v ↦ residualKernel.profStage1 v 744) 744)

/-- The check of the node `744`. -/
theorem nodeLit744_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 744)
      (fun v ↦ residualKernel.profStage1 v 744) 744 nodeLit744 = true := by
  decide +kernel

/-- The packed pairings at the node `745`. -/
def nodeLit745 : ℕ := precomputed% 26775 0xfeb970e9a0af9850
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 745)
    (fun v ↦ residualKernel.profStage1 v 745) 745)

/-- The check of the node `745`. -/
theorem nodeLit745_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 745)
      (fun v ↦ residualKernel.profStage1 v 745) 745 nodeLit745 = true := by
  decide +kernel

/-- The packed pairings at the node `746`. -/
def nodeLit746 : ℕ := precomputed% 26775 0x7200a21cb936304b
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 746)
    (fun v ↦ residualKernel.profStage1 v 746) 746)

/-- The check of the node `746`. -/
theorem nodeLit746_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 746)
      (fun v ↦ residualKernel.profStage1 v 746) 746 nodeLit746 = true := by
  decide +kernel

/-- The packed pairings at the node `747`. -/
def nodeLit747 : ℕ := precomputed% 26775 0xa55a34cbb7c119be
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 747)
    (fun v ↦ residualKernel.profStage1 v 747) 747)

/-- The check of the node `747`. -/
theorem nodeLit747_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 747)
      (fun v ↦ residualKernel.profStage1 v 747) 747 nodeLit747 = true := by
  decide +kernel

/-- The packed pairings at the node `748`. -/
def nodeLit748 : ℕ := precomputed% 26775 0x8e829718f08e34dd
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 748)
    (fun v ↦ residualKernel.profStage1 v 748) 748)

/-- The check of the node `748`. -/
theorem nodeLit748_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 748)
      (fun v ↦ residualKernel.profStage1 v 748) 748 nodeLit748 = true := by
  decide +kernel

/-- The packed pairings at the node `749`. -/
def nodeLit749 : ℕ := precomputed% 26775 0xbe0f188868287d26
  nat_literal% ((residualRowsOf dataLists dataSums).nodePack
    (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 749)
    (fun v ↦ residualKernel.profStage1 v 749) 749)

/-- The check of the node `749`. -/
theorem nodeLit749_check :
    residualRows.nodeCheck (fun v ↦ (residualKernelOf dataLists dataSums).stage1 v 749)
      (fun v ↦ residualKernel.profStage1 v 749) 749 nodeLit749 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
