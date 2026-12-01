/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Instance
public import CAS.Numerics.NatLiteral
public import NavierStokes.Nonuniqueness.Precomputed

-- Compiled producers for precomputed% verify/write; read mode checks the source term.
meta import NavierStokes.Nonuniqueness.Precomputed -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Instance -- shake: keep

/-!
# The even residual pairings at the nodes 725 to 749

For every node `j` of this range, `evNode j` stores the packed pairings of the 19 stored even
fields, each with itself, and the squared norms of their rounded rows at `β = jπ/3612` (computed
beforehand by the compiled code of `evNodePack` and read from its data file by `precomputed%`), and
the kernel checks `evNodeCheck` with it: the bounds of the node constants, the guards of the
scalars, of the series and of the rounded residual rows, and the packed values equal to the stored
value. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The packed values at the node `725`. -/
def evNode725 : ℕ := precomputed% 2280 0x359b3205ecc3d644
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 725)
    (fun v ↦ evenKernel.profStage1 v 725) 725)

/-- At `β = 725π/3612`, the stored values `evNode725` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode725_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 725)
      (fun v ↦ evenKernel.profStage1 v 725) 725 evNode725 = true := by
  decide +kernel

/-- The packed values at the node `726`. -/
def evNode726 : ℕ := precomputed% 2280 0x7c1fabb885dd1e80
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 726)
    (fun v ↦ evenKernel.profStage1 v 726) 726)

/-- At `β = 726π/3612`, the stored values `evNode726` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode726_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 726)
      (fun v ↦ evenKernel.profStage1 v 726) 726 evNode726 = true := by
  decide +kernel

/-- The packed values at the node `727`. -/
def evNode727 : ℕ := precomputed% 2280 0xc6c762cd2a85f9f9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 727)
    (fun v ↦ evenKernel.profStage1 v 727) 727)

/-- At `β = 727π/3612`, the stored values `evNode727` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode727_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 727)
      (fun v ↦ evenKernel.profStage1 v 727) 727 evNode727 = true := by
  decide +kernel

/-- The packed values at the node `728`. -/
def evNode728 : ℕ := precomputed% 2280 0xd3441c7e65158bf4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 728)
    (fun v ↦ evenKernel.profStage1 v 728) 728)

/-- At `β = 728π/3612`, the stored values `evNode728` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode728_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 728)
      (fun v ↦ evenKernel.profStage1 v 728) 728 evNode728 = true := by
  decide +kernel

/-- The packed values at the node `729`. -/
def evNode729 : ℕ := precomputed% 2280 0xb32d5c626b7912d3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 729)
    (fun v ↦ evenKernel.profStage1 v 729) 729)

/-- At `β = 729π/3612`, the stored values `evNode729` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode729_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 729)
      (fun v ↦ evenKernel.profStage1 v 729) 729 evNode729 = true := by
  decide +kernel

/-- The packed values at the node `730`. -/
def evNode730 : ℕ := precomputed% 2280 0xca44002b3abc5ff0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 730)
    (fun v ↦ evenKernel.profStage1 v 730) 730)

/-- At `β = 730π/3612`, the stored values `evNode730` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode730_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 730)
      (fun v ↦ evenKernel.profStage1 v 730) 730 evNode730 = true := by
  decide +kernel

/-- The packed values at the node `731`. -/
def evNode731 : ℕ := precomputed% 2280 0x9ffadd461ad1d9b7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 731)
    (fun v ↦ evenKernel.profStage1 v 731) 731)

/-- At `β = 731π/3612`, the stored values `evNode731` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode731_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 731)
      (fun v ↦ evenKernel.profStage1 v 731) 731 evNode731 = true := by
  decide +kernel

/-- The packed values at the node `732`. -/
def evNode732 : ℕ := precomputed% 2280 0xb9d875ecc8239ab2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 732)
    (fun v ↦ evenKernel.profStage1 v 732) 732)

/-- At `β = 732π/3612`, the stored values `evNode732` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode732_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 732)
      (fun v ↦ evenKernel.profStage1 v 732) 732 evNode732 = true := by
  decide +kernel

/-- The packed values at the node `733`. -/
def evNode733 : ℕ := precomputed% 2280 0xd3c263d2fa3487c3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 733)
    (fun v ↦ evenKernel.profStage1 v 733) 733)

/-- At `β = 733π/3612`, the stored values `evNode733` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode733_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 733)
      (fun v ↦ evenKernel.profStage1 v 733) 733 evNode733 = true := by
  decide +kernel

/-- The packed values at the node `734`. -/
def evNode734 : ℕ := precomputed% 2280 0x4add64f6801459a6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 734)
    (fun v ↦ evenKernel.profStage1 v 734) 734)

/-- At `β = 734π/3612`, the stored values `evNode734` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode734_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 734)
      (fun v ↦ evenKernel.profStage1 v 734) 734 evNode734 = true := by
  decide +kernel

/-- The packed values at the node `735`. -/
def evNode735 : ℕ := precomputed% 2280 0xcf076b6f6062ac90
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 735)
    (fun v ↦ evenKernel.profStage1 v 735) 735)

/-- At `β = 735π/3612`, the stored values `evNode735` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode735_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 735)
      (fun v ↦ evenKernel.profStage1 v 735) 735 evNode735 = true := by
  decide +kernel

/-- The packed values at the node `736`. -/
def evNode736 : ℕ := precomputed% 2280 0xf518982e9b288445
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 736)
    (fun v ↦ evenKernel.profStage1 v 736) 736)

/-- At `β = 736π/3612`, the stored values `evNode736` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode736_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 736)
      (fun v ↦ evenKernel.profStage1 v 736) 736 evNode736 = true := by
  decide +kernel

/-- The packed values at the node `737`. -/
def evNode737 : ℕ := precomputed% 2280 0x56ea95cda29c66a0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 737)
    (fun v ↦ evenKernel.profStage1 v 737) 737)

/-- At `β = 737π/3612`, the stored values `evNode737` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode737_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 737)
      (fun v ↦ evenKernel.profStage1 v 737) 737 evNode737 = true := by
  decide +kernel

/-- The packed values at the node `738`. -/
def evNode738 : ℕ := precomputed% 2280 0x13044c8815e6a11d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 738)
    (fun v ↦ evenKernel.profStage1 v 738) 738)

/-- At `β = 738π/3612`, the stored values `evNode738` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode738_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 738)
      (fun v ↦ evenKernel.profStage1 v 738) 738 evNode738 = true := by
  decide +kernel

/-- The packed values at the node `739`. -/
def evNode739 : ℕ := precomputed% 2280 0x89ff470bbe7de683
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 739)
    (fun v ↦ evenKernel.profStage1 v 739) 739)

/-- At `β = 739π/3612`, the stored values `evNode739` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode739_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 739)
      (fun v ↦ evenKernel.profStage1 v 739) 739 evNode739 = true := by
  decide +kernel

/-- The packed values at the node `740`. -/
def evNode740 : ℕ := precomputed% 2280 0xa22af8eabd1903b6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 740)
    (fun v ↦ evenKernel.profStage1 v 740) 740)

/-- At `β = 740π/3612`, the stored values `evNode740` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode740_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 740)
      (fun v ↦ evenKernel.profStage1 v 740) 740 evNode740 = true := by
  decide +kernel

/-- The packed values at the node `741`. -/
def evNode741 : ℕ := precomputed% 2280 0x1a7de571f44f379a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 741)
    (fun v ↦ evenKernel.profStage1 v 741) 741)

/-- At `β = 741π/3612`, the stored values `evNode741` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode741_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 741)
      (fun v ↦ evenKernel.profStage1 v 741) 741 evNode741 = true := by
  decide +kernel

/-- The packed values at the node `742`. -/
def evNode742 : ℕ := precomputed% 2280 0xc837f93ce68eb54e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 742)
    (fun v ↦ evenKernel.profStage1 v 742) 742)

/-- At `β = 742π/3612`, the stored values `evNode742` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode742_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 742)
      (fun v ↦ evenKernel.profStage1 v 742) 742 evNode742 = true := by
  decide +kernel

/-- The packed values at the node `743`. -/
def evNode743 : ℕ := precomputed% 2280 0xea828386355e9db4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 743)
    (fun v ↦ evenKernel.profStage1 v 743) 743)

/-- At `β = 743π/3612`, the stored values `evNode743` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode743_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 743)
      (fun v ↦ evenKernel.profStage1 v 743) 743 evNode743 = true := by
  decide +kernel

/-- The packed values at the node `744`. -/
def evNode744 : ℕ := precomputed% 2280 0x9902d2601a827cb0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 744)
    (fun v ↦ evenKernel.profStage1 v 744) 744)

/-- At `β = 744π/3612`, the stored values `evNode744` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode744_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 744)
      (fun v ↦ evenKernel.profStage1 v 744) 744 evNode744 = true := by
  decide +kernel

/-- The packed values at the node `745`. -/
def evNode745 : ℕ := precomputed% 2280 0xdac78fb5fcf2b959
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 745)
    (fun v ↦ evenKernel.profStage1 v 745) 745)

/-- At `β = 745π/3612`, the stored values `evNode745` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode745_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 745)
      (fun v ↦ evenKernel.profStage1 v 745) 745 evNode745 = true := by
  decide +kernel

/-- The packed values at the node `746`. -/
def evNode746 : ℕ := precomputed% 2280 0x59fc58cb51d097b0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 746)
    (fun v ↦ evenKernel.profStage1 v 746) 746)

/-- At `β = 746π/3612`, the stored values `evNode746` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode746_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 746)
      (fun v ↦ evenKernel.profStage1 v 746) 746 evNode746 = true := by
  decide +kernel

/-- The packed values at the node `747`. -/
def evNode747 : ℕ := precomputed% 2280 0xccd49d2944df6bdd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 747)
    (fun v ↦ evenKernel.profStage1 v 747) 747)

/-- At `β = 747π/3612`, the stored values `evNode747` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode747_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 747)
      (fun v ↦ evenKernel.profStage1 v 747) 747 evNode747 = true := by
  decide +kernel

/-- The packed values at the node `748`. -/
def evNode748 : ℕ := precomputed% 2280 0xcd4a2a3d659cc736
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 748)
    (fun v ↦ evenKernel.profStage1 v 748) 748)

/-- At `β = 748π/3612`, the stored values `evNode748` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode748_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 748)
      (fun v ↦ evenKernel.profStage1 v 748) 748 evNode748 = true := by
  decide +kernel

/-- The packed values at the node `749`. -/
def evNode749 : ℕ := precomputed% 2280 0x787a44fdfa3a74f9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 749)
    (fun v ↦ evenKernel.profStage1 v 749) 749)

/-- At `β = 749π/3612`, the stored values `evNode749` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode749_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 749)
      (fun v ↦ evenKernel.profStage1 v 749) 749 evNode749 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
