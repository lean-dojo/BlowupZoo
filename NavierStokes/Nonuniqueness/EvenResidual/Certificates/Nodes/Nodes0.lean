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
# The even residual pairings at the nodes 0 to 24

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

/-- The packed values at the node `0`. -/
def evNode0 : ℕ := precomputed% 2280 0x1b5145e54668bfe0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 0)
    (fun v ↦ evenKernel.profStage1 v 0) 0)

/-- At `β = 0π/3612`, the stored values `evNode0` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode0_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 0)
      (fun v ↦ evenKernel.profStage1 v 0) 0 evNode0 = true := by
  decide +kernel

/-- The packed values at the node `1`. -/
def evNode1 : ℕ := precomputed% 2280 0x94462a1c87e1ce11
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1)
    (fun v ↦ evenKernel.profStage1 v 1) 1)

/-- At `β = 1π/3612`, the stored values `evNode1` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode1_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1)
      (fun v ↦ evenKernel.profStage1 v 1) 1 evNode1 = true := by
  decide +kernel

/-- The packed values at the node `2`. -/
def evNode2 : ℕ := precomputed% 2280 0x29ddeb7db8608ab6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 2)
    (fun v ↦ evenKernel.profStage1 v 2) 2)

/-- At `β = 2π/3612`, the stored values `evNode2` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode2_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 2)
      (fun v ↦ evenKernel.profStage1 v 2) 2 evNode2 = true := by
  decide +kernel

/-- The packed values at the node `3`. -/
def evNode3 : ℕ := precomputed% 2280 0x9052e43a15441dbd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 3)
    (fun v ↦ evenKernel.profStage1 v 3) 3)

/-- At `β = 3π/3612`, the stored values `evNode3` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode3_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 3)
      (fun v ↦ evenKernel.profStage1 v 3) 3 evNode3 = true := by
  decide +kernel

/-- The packed values at the node `4`. -/
def evNode4 : ℕ := precomputed% 2280 0x61a22e12191eb820
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 4)
    (fun v ↦ evenKernel.profStage1 v 4) 4)

/-- At `β = 4π/3612`, the stored values `evNode4` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode4_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 4)
      (fun v ↦ evenKernel.profStage1 v 4) 4 evNode4 = true := by
  decide +kernel

/-- The packed values at the node `5`. -/
def evNode5 : ℕ := precomputed% 2280 0xdf55abfeaacfa61b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 5)
    (fun v ↦ evenKernel.profStage1 v 5) 5)

/-- At `β = 5π/3612`, the stored values `evNode5` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode5_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 5)
      (fun v ↦ evenKernel.profStage1 v 5) 5 evNode5 = true := by
  decide +kernel

/-- The packed values at the node `6`. -/
def evNode6 : ℕ := precomputed% 2280 0xd1602f0372692084
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 6)
    (fun v ↦ evenKernel.profStage1 v 6) 6)

/-- At `β = 6π/3612`, the stored values `evNode6` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode6_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 6)
      (fun v ↦ evenKernel.profStage1 v 6) 6 evNode6 = true := by
  decide +kernel

/-- The packed values at the node `7`. -/
def evNode7 : ℕ := precomputed% 2280 0x7cead7a3499fd49e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 7)
    (fun v ↦ evenKernel.profStage1 v 7) 7)

/-- At `β = 7π/3612`, the stored values `evNode7` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode7_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 7)
      (fun v ↦ evenKernel.profStage1 v 7) 7 evNode7 = true := by
  decide +kernel

/-- The packed values at the node `8`. -/
def evNode8 : ℕ := precomputed% 2280 0x9b8b459693fdbebe
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 8)
    (fun v ↦ evenKernel.profStage1 v 8) 8)

/-- At `β = 8π/3612`, the stored values `evNode8` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode8_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 8)
      (fun v ↦ evenKernel.profStage1 v 8) 8 evNode8 = true := by
  decide +kernel

/-- The packed values at the node `9`. -/
def evNode9 : ℕ := precomputed% 2280 0x971a737ad3153c2d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 9)
    (fun v ↦ evenKernel.profStage1 v 9) 9)

/-- At `β = 9π/3612`, the stored values `evNode9` equal the packed even node values; the coefficient
bounds and the profile series and field guards, including the rounded residual rows, hold. -/
theorem evNode9_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 9)
      (fun v ↦ evenKernel.profStage1 v 9) 9 evNode9 = true := by
  decide +kernel

/-- The packed values at the node `10`. -/
def evNode10 : ℕ := precomputed% 2280 0x14764ddc3890e06d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 10)
    (fun v ↦ evenKernel.profStage1 v 10) 10)

/-- At `β = 10π/3612`, the stored values `evNode10` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode10_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 10)
      (fun v ↦ evenKernel.profStage1 v 10) 10 evNode10 = true := by
  decide +kernel

/-- The packed values at the node `11`. -/
def evNode11 : ℕ := precomputed% 2280 0x9a059087aa7a4263
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 11)
    (fun v ↦ evenKernel.profStage1 v 11) 11)

/-- At `β = 11π/3612`, the stored values `evNode11` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode11_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 11)
      (fun v ↦ evenKernel.profStage1 v 11) 11 evNode11 = true := by
  decide +kernel

/-- The packed values at the node `12`. -/
def evNode12 : ℕ := precomputed% 2280 0xb52df2fddbf81029
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 12)
    (fun v ↦ evenKernel.profStage1 v 12) 12)

/-- At `β = 12π/3612`, the stored values `evNode12` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode12_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 12)
      (fun v ↦ evenKernel.profStage1 v 12) 12 evNode12 = true := by
  decide +kernel

/-- The packed values at the node `13`. -/
def evNode13 : ℕ := precomputed% 2280 0x84cc94bc7496c186
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 13)
    (fun v ↦ evenKernel.profStage1 v 13) 13)

/-- At `β = 13π/3612`, the stored values `evNode13` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode13_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 13)
      (fun v ↦ evenKernel.profStage1 v 13) 13 evNode13 = true := by
  decide +kernel

/-- The packed values at the node `14`. -/
def evNode14 : ℕ := precomputed% 2280 0xe2df2809688d3a99
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 14)
    (fun v ↦ evenKernel.profStage1 v 14) 14)

/-- At `β = 14π/3612`, the stored values `evNode14` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode14_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 14)
      (fun v ↦ evenKernel.profStage1 v 14) 14 evNode14 = true := by
  decide +kernel

/-- The packed values at the node `15`. -/
def evNode15 : ℕ := precomputed% 2280 0xe3a6d1ab7717783b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 15)
    (fun v ↦ evenKernel.profStage1 v 15) 15)

/-- At `β = 15π/3612`, the stored values `evNode15` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode15_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 15)
      (fun v ↦ evenKernel.profStage1 v 15) 15 evNode15 = true := by
  decide +kernel

/-- The packed values at the node `16`. -/
def evNode16 : ℕ := precomputed% 2280 0xd5e701d1be0e9519
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 16)
    (fun v ↦ evenKernel.profStage1 v 16) 16)

/-- At `β = 16π/3612`, the stored values `evNode16` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode16_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 16)
      (fun v ↦ evenKernel.profStage1 v 16) 16 evNode16 = true := by
  decide +kernel

/-- The packed values at the node `17`. -/
def evNode17 : ℕ := precomputed% 2280 0x4a3a9274a72940b1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 17)
    (fun v ↦ evenKernel.profStage1 v 17) 17)

/-- At `β = 17π/3612`, the stored values `evNode17` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode17_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 17)
      (fun v ↦ evenKernel.profStage1 v 17) 17 evNode17 = true := by
  decide +kernel

/-- The packed values at the node `18`. -/
def evNode18 : ℕ := precomputed% 2280 0x51558b50dbf43618
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 18)
    (fun v ↦ evenKernel.profStage1 v 18) 18)

/-- At `β = 18π/3612`, the stored values `evNode18` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode18_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 18)
      (fun v ↦ evenKernel.profStage1 v 18) 18 evNode18 = true := by
  decide +kernel

/-- The packed values at the node `19`. -/
def evNode19 : ℕ := precomputed% 2280 0xe151b6ea8bd86af4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 19)
    (fun v ↦ evenKernel.profStage1 v 19) 19)

/-- At `β = 19π/3612`, the stored values `evNode19` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode19_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 19)
      (fun v ↦ evenKernel.profStage1 v 19) 19 evNode19 = true := by
  decide +kernel

/-- The packed values at the node `20`. -/
def evNode20 : ℕ := precomputed% 2280 0x1f6034355e6ec1aa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 20)
    (fun v ↦ evenKernel.profStage1 v 20) 20)

/-- At `β = 20π/3612`, the stored values `evNode20` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode20_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 20)
      (fun v ↦ evenKernel.profStage1 v 20) 20 evNode20 = true := by
  decide +kernel

/-- The packed values at the node `21`. -/
def evNode21 : ℕ := precomputed% 2280 0x32b594c4e8ec4d81
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 21)
    (fun v ↦ evenKernel.profStage1 v 21) 21)

/-- At `β = 21π/3612`, the stored values `evNode21` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode21_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 21)
      (fun v ↦ evenKernel.profStage1 v 21) 21 evNode21 = true := by
  decide +kernel

/-- The packed values at the node `22`. -/
def evNode22 : ℕ := precomputed% 2280 0x9a74f7797cf39cde
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 22)
    (fun v ↦ evenKernel.profStage1 v 22) 22)

/-- At `β = 22π/3612`, the stored values `evNode22` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode22_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 22)
      (fun v ↦ evenKernel.profStage1 v 22) 22 evNode22 = true := by
  decide +kernel

/-- The packed values at the node `23`. -/
def evNode23 : ℕ := precomputed% 2280 0x8003212e938db50e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 23)
    (fun v ↦ evenKernel.profStage1 v 23) 23)

/-- At `β = 23π/3612`, the stored values `evNode23` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode23_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 23)
      (fun v ↦ evenKernel.profStage1 v 23) 23 evNode23 = true := by
  decide +kernel

/-- The packed values at the node `24`. -/
def evNode24 : ℕ := precomputed% 2280 0xa1dadd2fc375f2b5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 24)
    (fun v ↦ evenKernel.profStage1 v 24) 24)

/-- At `β = 24π/3612`, the stored values `evNode24` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode24_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 24)
      (fun v ↦ evenKernel.profStage1 v 24) 24 evNode24 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
