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
# The even residual pairings at the nodes 775 to 799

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

/-- The packed values at the node `775`. -/
def evNode775 : ℕ := precomputed% 2280 0xad6d9562d36f93ea
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 775)
    (fun v ↦ evenKernel.profStage1 v 775) 775)

/-- At `β = 775π/3612`, the stored values `evNode775` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode775_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 775)
      (fun v ↦ evenKernel.profStage1 v 775) 775 evNode775 = true := by
  decide +kernel

/-- The packed values at the node `776`. -/
def evNode776 : ℕ := precomputed% 2280 0x91428e088b4b429b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 776)
    (fun v ↦ evenKernel.profStage1 v 776) 776)

/-- At `β = 776π/3612`, the stored values `evNode776` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode776_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 776)
      (fun v ↦ evenKernel.profStage1 v 776) 776 evNode776 = true := by
  decide +kernel

/-- The packed values at the node `777`. -/
def evNode777 : ℕ := precomputed% 2280 0xd9eec460025f2994
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 777)
    (fun v ↦ evenKernel.profStage1 v 777) 777)

/-- At `β = 777π/3612`, the stored values `evNode777` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode777_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 777)
      (fun v ↦ evenKernel.profStage1 v 777) 777 evNode777 = true := by
  decide +kernel

/-- The packed values at the node `778`. -/
def evNode778 : ℕ := precomputed% 2280 0x9687b7ee094141e1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 778)
    (fun v ↦ evenKernel.profStage1 v 778) 778)

/-- At `β = 778π/3612`, the stored values `evNode778` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode778_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 778)
      (fun v ↦ evenKernel.profStage1 v 778) 778 evNode778 = true := by
  decide +kernel

/-- The packed values at the node `779`. -/
def evNode779 : ℕ := precomputed% 2280 0x8d71836ba0604b48
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 779)
    (fun v ↦ evenKernel.profStage1 v 779) 779)

/-- At `β = 779π/3612`, the stored values `evNode779` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode779_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 779)
      (fun v ↦ evenKernel.profStage1 v 779) 779 evNode779 = true := by
  decide +kernel

/-- The packed values at the node `780`. -/
def evNode780 : ℕ := precomputed% 2280 0x7cf210419d514800
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 780)
    (fun v ↦ evenKernel.profStage1 v 780) 780)

/-- At `β = 780π/3612`, the stored values `evNode780` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode780_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 780)
      (fun v ↦ evenKernel.profStage1 v 780) 780 evNode780 = true := by
  decide +kernel

/-- The packed values at the node `781`. -/
def evNode781 : ℕ := precomputed% 2280 0xbf998ba7efd70ffa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 781)
    (fun v ↦ evenKernel.profStage1 v 781) 781)

/-- At `β = 781π/3612`, the stored values `evNode781` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode781_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 781)
      (fun v ↦ evenKernel.profStage1 v 781) 781 evNode781 = true := by
  decide +kernel

/-- The packed values at the node `782`. -/
def evNode782 : ℕ := precomputed% 2280 0xd38e1e7f50350fa9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 782)
    (fun v ↦ evenKernel.profStage1 v 782) 782)

/-- At `β = 782π/3612`, the stored values `evNode782` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode782_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 782)
      (fun v ↦ evenKernel.profStage1 v 782) 782 evNode782 = true := by
  decide +kernel

/-- The packed values at the node `783`. -/
def evNode783 : ℕ := precomputed% 2280 0xbfcf76a73d4438ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 783)
    (fun v ↦ evenKernel.profStage1 v 783) 783)

/-- At `β = 783π/3612`, the stored values `evNode783` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode783_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 783)
      (fun v ↦ evenKernel.profStage1 v 783) 783 evNode783 = true := by
  decide +kernel

/-- The packed values at the node `784`. -/
def evNode784 : ℕ := precomputed% 2280 0x1291cf9e7a8f5a68
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 784)
    (fun v ↦ evenKernel.profStage1 v 784) 784)

/-- At `β = 784π/3612`, the stored values `evNode784` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode784_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 784)
      (fun v ↦ evenKernel.profStage1 v 784) 784 evNode784 = true := by
  decide +kernel

/-- The packed values at the node `785`. -/
def evNode785 : ℕ := precomputed% 2280 0xb7a5f0510d609571
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 785)
    (fun v ↦ evenKernel.profStage1 v 785) 785)

/-- At `β = 785π/3612`, the stored values `evNode785` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode785_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 785)
      (fun v ↦ evenKernel.profStage1 v 785) 785 evNode785 = true := by
  decide +kernel

/-- The packed values at the node `786`. -/
def evNode786 : ℕ := precomputed% 2280 0x98f60425512c9ae2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 786)
    (fun v ↦ evenKernel.profStage1 v 786) 786)

/-- At `β = 786π/3612`, the stored values `evNode786` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode786_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 786)
      (fun v ↦ evenKernel.profStage1 v 786) 786 evNode786 = true := by
  decide +kernel

/-- The packed values at the node `787`. -/
def evNode787 : ℕ := precomputed% 2280 0x2f292b4b48888479
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 787)
    (fun v ↦ evenKernel.profStage1 v 787) 787)

/-- At `β = 787π/3612`, the stored values `evNode787` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode787_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 787)
      (fun v ↦ evenKernel.profStage1 v 787) 787 evNode787 = true := by
  decide +kernel

/-- The packed values at the node `788`. -/
def evNode788 : ℕ := precomputed% 2280 0x17514eee4d5f4584
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 788)
    (fun v ↦ evenKernel.profStage1 v 788) 788)

/-- At `β = 788π/3612`, the stored values `evNode788` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode788_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 788)
      (fun v ↦ evenKernel.profStage1 v 788) 788 evNode788 = true := by
  decide +kernel

/-- The packed values at the node `789`. -/
def evNode789 : ℕ := precomputed% 2280 0xce6a1b3464436bb6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 789)
    (fun v ↦ evenKernel.profStage1 v 789) 789)

/-- At `β = 789π/3612`, the stored values `evNode789` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode789_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 789)
      (fun v ↦ evenKernel.profStage1 v 789) 789 evNode789 = true := by
  decide +kernel

/-- The packed values at the node `790`. -/
def evNode790 : ℕ := precomputed% 2280 0x7ba3fce544e76495
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 790)
    (fun v ↦ evenKernel.profStage1 v 790) 790)

/-- At `β = 790π/3612`, the stored values `evNode790` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode790_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 790)
      (fun v ↦ evenKernel.profStage1 v 790) 790 evNode790 = true := by
  decide +kernel

/-- The packed values at the node `791`. -/
def evNode791 : ℕ := precomputed% 2280 0x45cb79a516565400
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 791)
    (fun v ↦ evenKernel.profStage1 v 791) 791)

/-- At `β = 791π/3612`, the stored values `evNode791` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode791_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 791)
      (fun v ↦ evenKernel.profStage1 v 791) 791 evNode791 = true := by
  decide +kernel

/-- The packed values at the node `792`. -/
def evNode792 : ℕ := precomputed% 2280 0x9aadbcfdfbcaed1b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 792)
    (fun v ↦ evenKernel.profStage1 v 792) 792)

/-- At `β = 792π/3612`, the stored values `evNode792` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode792_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 792)
      (fun v ↦ evenKernel.profStage1 v 792) 792 evNode792 = true := by
  decide +kernel

/-- The packed values at the node `793`. -/
def evNode793 : ℕ := precomputed% 2280 0x94f44078deb1fcc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 793)
    (fun v ↦ evenKernel.profStage1 v 793) 793)

/-- At `β = 793π/3612`, the stored values `evNode793` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode793_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 793)
      (fun v ↦ evenKernel.profStage1 v 793) 793 evNode793 = true := by
  decide +kernel

/-- The packed values at the node `794`. -/
def evNode794 : ℕ := precomputed% 2280 0x6c492c5bc3d0b26a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 794)
    (fun v ↦ evenKernel.profStage1 v 794) 794)

/-- At `β = 794π/3612`, the stored values `evNode794` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode794_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 794)
      (fun v ↦ evenKernel.profStage1 v 794) 794 evNode794 = true := by
  decide +kernel

/-- The packed values at the node `795`. -/
def evNode795 : ℕ := precomputed% 2280 0x69d23c0743d08c31
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 795)
    (fun v ↦ evenKernel.profStage1 v 795) 795)

/-- At `β = 795π/3612`, the stored values `evNode795` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode795_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 795)
      (fun v ↦ evenKernel.profStage1 v 795) 795 evNode795 = true := by
  decide +kernel

/-- The packed values at the node `796`. -/
def evNode796 : ℕ := precomputed% 2280 0xac4ca6098dd5b1f4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 796)
    (fun v ↦ evenKernel.profStage1 v 796) 796)

/-- At `β = 796π/3612`, the stored values `evNode796` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode796_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 796)
      (fun v ↦ evenKernel.profStage1 v 796) 796 evNode796 = true := by
  decide +kernel

/-- The packed values at the node `797`. -/
def evNode797 : ℕ := precomputed% 2280 0x4378027acd007bb9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 797)
    (fun v ↦ evenKernel.profStage1 v 797) 797)

/-- At `β = 797π/3612`, the stored values `evNode797` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode797_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 797)
      (fun v ↦ evenKernel.profStage1 v 797) 797 evNode797 = true := by
  decide +kernel

/-- The packed values at the node `798`. -/
def evNode798 : ℕ := precomputed% 2280 0xb834791a2908f9b9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 798)
    (fun v ↦ evenKernel.profStage1 v 798) 798)

/-- At `β = 798π/3612`, the stored values `evNode798` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode798_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 798)
      (fun v ↦ evenKernel.profStage1 v 798) 798 evNode798 = true := by
  decide +kernel

/-- The packed values at the node `799`. -/
def evNode799 : ℕ := precomputed% 2280 0xda8b01511a904aec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 799)
    (fun v ↦ evenKernel.profStage1 v 799) 799)

/-- At `β = 799π/3612`, the stored values `evNode799` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode799_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 799)
      (fun v ↦ evenKernel.profStage1 v 799) 799 evNode799 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
