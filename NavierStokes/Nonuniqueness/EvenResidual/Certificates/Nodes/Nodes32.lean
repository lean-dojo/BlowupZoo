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
# The even residual pairings at the nodes 800 to 824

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

/-- The packed values at the node `800`. -/
def evNode800 : ℕ := precomputed% 2280 0x24abeba1bb1efdf4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 800)
    (fun v ↦ evenKernel.profStage1 v 800) 800)

/-- At `β = 800π/3612`, the stored values `evNode800` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode800_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 800)
      (fun v ↦ evenKernel.profStage1 v 800) 800 evNode800 = true := by
  decide +kernel

/-- The packed values at the node `801`. -/
def evNode801 : ℕ := precomputed% 2280 0x0e59c8ce5429b1e1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 801)
    (fun v ↦ evenKernel.profStage1 v 801) 801)

/-- At `β = 801π/3612`, the stored values `evNode801` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode801_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 801)
      (fun v ↦ evenKernel.profStage1 v 801) 801 evNode801 = true := by
  decide +kernel

/-- The packed values at the node `802`. -/
def evNode802 : ℕ := precomputed% 2280 0xd03000690b5bc114
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 802)
    (fun v ↦ evenKernel.profStage1 v 802) 802)

/-- At `β = 802π/3612`, the stored values `evNode802` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode802_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 802)
      (fun v ↦ evenKernel.profStage1 v 802) 802 evNode802 = true := by
  decide +kernel

/-- The packed values at the node `803`. -/
def evNode803 : ℕ := precomputed% 2280 0x13c197ff3d6fb27a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 803)
    (fun v ↦ evenKernel.profStage1 v 803) 803)

/-- At `β = 803π/3612`, the stored values `evNode803` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode803_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 803)
      (fun v ↦ evenKernel.profStage1 v 803) 803 evNode803 = true := by
  decide +kernel

/-- The packed values at the node `804`. -/
def evNode804 : ℕ := precomputed% 2280 0xae644fd2529b1b07
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 804)
    (fun v ↦ evenKernel.profStage1 v 804) 804)

/-- At `β = 804π/3612`, the stored values `evNode804` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode804_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 804)
      (fun v ↦ evenKernel.profStage1 v 804) 804 evNode804 = true := by
  decide +kernel

/-- The packed values at the node `805`. -/
def evNode805 : ℕ := precomputed% 2280 0x9041053a2e0c348a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 805)
    (fun v ↦ evenKernel.profStage1 v 805) 805)

/-- At `β = 805π/3612`, the stored values `evNode805` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode805_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 805)
      (fun v ↦ evenKernel.profStage1 v 805) 805 evNode805 = true := by
  decide +kernel

/-- The packed values at the node `806`. -/
def evNode806 : ℕ := precomputed% 2280 0xbf3cf516a0770ef9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 806)
    (fun v ↦ evenKernel.profStage1 v 806) 806)

/-- At `β = 806π/3612`, the stored values `evNode806` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode806_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 806)
      (fun v ↦ evenKernel.profStage1 v 806) 806 evNode806 = true := by
  decide +kernel

/-- The packed values at the node `807`. -/
def evNode807 : ℕ := precomputed% 2280 0x83379ad2e73e8348
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 807)
    (fun v ↦ evenKernel.profStage1 v 807) 807)

/-- At `β = 807π/3612`, the stored values `evNode807` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode807_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 807)
      (fun v ↦ evenKernel.profStage1 v 807) 807 evNode807 = true := by
  decide +kernel

/-- The packed values at the node `808`. -/
def evNode808 : ℕ := precomputed% 2280 0x0cdd9e07001df20d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 808)
    (fun v ↦ evenKernel.profStage1 v 808) 808)

/-- At `β = 808π/3612`, the stored values `evNode808` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode808_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 808)
      (fun v ↦ evenKernel.profStage1 v 808) 808 evNode808 = true := by
  decide +kernel

/-- The packed values at the node `809`. -/
def evNode809 : ℕ := precomputed% 2280 0x67b8a9bbae7160df
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 809)
    (fun v ↦ evenKernel.profStage1 v 809) 809)

/-- At `β = 809π/3612`, the stored values `evNode809` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode809_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 809)
      (fun v ↦ evenKernel.profStage1 v 809) 809 evNode809 = true := by
  decide +kernel

/-- The packed values at the node `810`. -/
def evNode810 : ℕ := precomputed% 2280 0x121d33e969b5a191
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 810)
    (fun v ↦ evenKernel.profStage1 v 810) 810)

/-- At `β = 810π/3612`, the stored values `evNode810` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode810_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 810)
      (fun v ↦ evenKernel.profStage1 v 810) 810 evNode810 = true := by
  decide +kernel

/-- The packed values at the node `811`. -/
def evNode811 : ℕ := precomputed% 2280 0x836785969e2d79a7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 811)
    (fun v ↦ evenKernel.profStage1 v 811) 811)

/-- At `β = 811π/3612`, the stored values `evNode811` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode811_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 811)
      (fun v ↦ evenKernel.profStage1 v 811) 811 evNode811 = true := by
  decide +kernel

/-- The packed values at the node `812`. -/
def evNode812 : ℕ := precomputed% 2280 0x47102922ffd51be3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 812)
    (fun v ↦ evenKernel.profStage1 v 812) 812)

/-- At `β = 812π/3612`, the stored values `evNode812` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode812_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 812)
      (fun v ↦ evenKernel.profStage1 v 812) 812 evNode812 = true := by
  decide +kernel

/-- The packed values at the node `813`. -/
def evNode813 : ℕ := precomputed% 2280 0xdd18606dea2263a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 813)
    (fun v ↦ evenKernel.profStage1 v 813) 813)

/-- At `β = 813π/3612`, the stored values `evNode813` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode813_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 813)
      (fun v ↦ evenKernel.profStage1 v 813) 813 evNode813 = true := by
  decide +kernel

/-- The packed values at the node `814`. -/
def evNode814 : ℕ := precomputed% 2280 0x9d1249e1427832d5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 814)
    (fun v ↦ evenKernel.profStage1 v 814) 814)

/-- At `β = 814π/3612`, the stored values `evNode814` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode814_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 814)
      (fun v ↦ evenKernel.profStage1 v 814) 814 evNode814 = true := by
  decide +kernel

/-- The packed values at the node `815`. -/
def evNode815 : ℕ := precomputed% 2280 0x122d165d9c7c780b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 815)
    (fun v ↦ evenKernel.profStage1 v 815) 815)

/-- At `β = 815π/3612`, the stored values `evNode815` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode815_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 815)
      (fun v ↦ evenKernel.profStage1 v 815) 815 evNode815 = true := by
  decide +kernel

/-- The packed values at the node `816`. -/
def evNode816 : ℕ := precomputed% 2280 0x4ccba58bb25d677b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 816)
    (fun v ↦ evenKernel.profStage1 v 816) 816)

/-- At `β = 816π/3612`, the stored values `evNode816` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode816_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 816)
      (fun v ↦ evenKernel.profStage1 v 816) 816 evNode816 = true := by
  decide +kernel

/-- The packed values at the node `817`. -/
def evNode817 : ℕ := precomputed% 2280 0x2888a6285b0ffe22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 817)
    (fun v ↦ evenKernel.profStage1 v 817) 817)

/-- At `β = 817π/3612`, the stored values `evNode817` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode817_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 817)
      (fun v ↦ evenKernel.profStage1 v 817) 817 evNode817 = true := by
  decide +kernel

/-- The packed values at the node `818`. -/
def evNode818 : ℕ := precomputed% 2280 0xe1485f228ffff124
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 818)
    (fun v ↦ evenKernel.profStage1 v 818) 818)

/-- At `β = 818π/3612`, the stored values `evNode818` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode818_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 818)
      (fun v ↦ evenKernel.profStage1 v 818) 818 evNode818 = true := by
  decide +kernel

/-- The packed values at the node `819`. -/
def evNode819 : ℕ := precomputed% 2280 0xa8a94b04934db34e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 819)
    (fun v ↦ evenKernel.profStage1 v 819) 819)

/-- At `β = 819π/3612`, the stored values `evNode819` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode819_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 819)
      (fun v ↦ evenKernel.profStage1 v 819) 819 evNode819 = true := by
  decide +kernel

/-- The packed values at the node `820`. -/
def evNode820 : ℕ := precomputed% 2280 0xf30dd8eb7cfdefde
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 820)
    (fun v ↦ evenKernel.profStage1 v 820) 820)

/-- At `β = 820π/3612`, the stored values `evNode820` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode820_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 820)
      (fun v ↦ evenKernel.profStage1 v 820) 820 evNode820 = true := by
  decide +kernel

/-- The packed values at the node `821`. -/
def evNode821 : ℕ := precomputed% 2280 0x648cc9230f24f86b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 821)
    (fun v ↦ evenKernel.profStage1 v 821) 821)

/-- At `β = 821π/3612`, the stored values `evNode821` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode821_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 821)
      (fun v ↦ evenKernel.profStage1 v 821) 821 evNode821 = true := by
  decide +kernel

/-- The packed values at the node `822`. -/
def evNode822 : ℕ := precomputed% 2280 0x0ad73a0c40660c21
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 822)
    (fun v ↦ evenKernel.profStage1 v 822) 822)

/-- At `β = 822π/3612`, the stored values `evNode822` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode822_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 822)
      (fun v ↦ evenKernel.profStage1 v 822) 822 evNode822 = true := by
  decide +kernel

/-- The packed values at the node `823`. -/
def evNode823 : ℕ := precomputed% 2280 0x5fc91893aa7639a1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 823)
    (fun v ↦ evenKernel.profStage1 v 823) 823)

/-- At `β = 823π/3612`, the stored values `evNode823` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode823_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 823)
      (fun v ↦ evenKernel.profStage1 v 823) 823 evNode823 = true := by
  decide +kernel

/-- The packed values at the node `824`. -/
def evNode824 : ℕ := precomputed% 2280 0x415b2e6a64573212
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 824)
    (fun v ↦ evenKernel.profStage1 v 824) 824)

/-- At `β = 824π/3612`, the stored values `evNode824` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode824_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 824)
      (fun v ↦ evenKernel.profStage1 v 824) 824 evNode824 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
