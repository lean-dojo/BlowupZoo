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
# The even residual pairings at the nodes 75 to 99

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

/-- The packed values at the node `75`. -/
def evNode75 : ℕ := precomputed% 2280 0x69a440ede60cbb22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 75)
    (fun v ↦ evenKernel.profStage1 v 75) 75)

/-- At `β = 75π/3612`, the stored values `evNode75` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode75_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 75)
      (fun v ↦ evenKernel.profStage1 v 75) 75 evNode75 = true := by
  decide +kernel

/-- The packed values at the node `76`. -/
def evNode76 : ℕ := precomputed% 2280 0x48db1cd93da9639e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 76)
    (fun v ↦ evenKernel.profStage1 v 76) 76)

/-- At `β = 76π/3612`, the stored values `evNode76` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode76_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 76)
      (fun v ↦ evenKernel.profStage1 v 76) 76 evNode76 = true := by
  decide +kernel

/-- The packed values at the node `77`. -/
def evNode77 : ℕ := precomputed% 2280 0x708a4760a9be69bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 77)
    (fun v ↦ evenKernel.profStage1 v 77) 77)

/-- At `β = 77π/3612`, the stored values `evNode77` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode77_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 77)
      (fun v ↦ evenKernel.profStage1 v 77) 77 evNode77 = true := by
  decide +kernel

/-- The packed values at the node `78`. -/
def evNode78 : ℕ := precomputed% 2280 0x012a467c0ec34700
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 78)
    (fun v ↦ evenKernel.profStage1 v 78) 78)

/-- At `β = 78π/3612`, the stored values `evNode78` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode78_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 78)
      (fun v ↦ evenKernel.profStage1 v 78) 78 evNode78 = true := by
  decide +kernel

/-- The packed values at the node `79`. -/
def evNode79 : ℕ := precomputed% 2280 0x4f8e507922c429b9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 79)
    (fun v ↦ evenKernel.profStage1 v 79) 79)

/-- At `β = 79π/3612`, the stored values `evNode79` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode79_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 79)
      (fun v ↦ evenKernel.profStage1 v 79) 79 evNode79 = true := by
  decide +kernel

/-- The packed values at the node `80`. -/
def evNode80 : ℕ := precomputed% 2280 0x5931e362949b4b6e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 80)
    (fun v ↦ evenKernel.profStage1 v 80) 80)

/-- At `β = 80π/3612`, the stored values `evNode80` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode80_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 80)
      (fun v ↦ evenKernel.profStage1 v 80) 80 evNode80 = true := by
  decide +kernel

/-- The packed values at the node `81`. -/
def evNode81 : ℕ := precomputed% 2280 0x8275c5b7d4be0367
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 81)
    (fun v ↦ evenKernel.profStage1 v 81) 81)

/-- At `β = 81π/3612`, the stored values `evNode81` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode81_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 81)
      (fun v ↦ evenKernel.profStage1 v 81) 81 evNode81 = true := by
  decide +kernel

/-- The packed values at the node `82`. -/
def evNode82 : ℕ := precomputed% 2280 0x1e3ab8fe8f0ac7b8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 82)
    (fun v ↦ evenKernel.profStage1 v 82) 82)

/-- At `β = 82π/3612`, the stored values `evNode82` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode82_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 82)
      (fun v ↦ evenKernel.profStage1 v 82) 82 evNode82 = true := by
  decide +kernel

/-- The packed values at the node `83`. -/
def evNode83 : ℕ := precomputed% 2280 0xc7a748964b6b0233
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 83)
    (fun v ↦ evenKernel.profStage1 v 83) 83)

/-- At `β = 83π/3612`, the stored values `evNode83` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode83_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 83)
      (fun v ↦ evenKernel.profStage1 v 83) 83 evNode83 = true := by
  decide +kernel

/-- The packed values at the node `84`. -/
def evNode84 : ℕ := precomputed% 2280 0xef9b2bd4bcdf81cc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 84)
    (fun v ↦ evenKernel.profStage1 v 84) 84)

/-- At `β = 84π/3612`, the stored values `evNode84` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode84_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 84)
      (fun v ↦ evenKernel.profStage1 v 84) 84 evNode84 = true := by
  decide +kernel

/-- The packed values at the node `85`. -/
def evNode85 : ℕ := precomputed% 2280 0xfb795a75bc38bac6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 85)
    (fun v ↦ evenKernel.profStage1 v 85) 85)

/-- At `β = 85π/3612`, the stored values `evNode85` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode85_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 85)
      (fun v ↦ evenKernel.profStage1 v 85) 85 evNode85 = true := by
  decide +kernel

/-- The packed values at the node `86`. -/
def evNode86 : ℕ := precomputed% 2280 0xcb6be8ed6cc67b6d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 86)
    (fun v ↦ evenKernel.profStage1 v 86) 86)

/-- At `β = 86π/3612`, the stored values `evNode86` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode86_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 86)
      (fun v ↦ evenKernel.profStage1 v 86) 86 evNode86 = true := by
  decide +kernel

/-- The packed values at the node `87`. -/
def evNode87 : ℕ := precomputed% 2280 0x18438e01c832729b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 87)
    (fun v ↦ evenKernel.profStage1 v 87) 87)

/-- At `β = 87π/3612`, the stored values `evNode87` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode87_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 87)
      (fun v ↦ evenKernel.profStage1 v 87) 87 evNode87 = true := by
  decide +kernel

/-- The packed values at the node `88`. -/
def evNode88 : ℕ := precomputed% 2280 0xf0d1aba0c6e8d051
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 88)
    (fun v ↦ evenKernel.profStage1 v 88) 88)

/-- At `β = 88π/3612`, the stored values `evNode88` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode88_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 88)
      (fun v ↦ evenKernel.profStage1 v 88) 88 evNode88 = true := by
  decide +kernel

/-- The packed values at the node `89`. -/
def evNode89 : ℕ := precomputed% 2280 0x4df395164c9792d2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 89)
    (fun v ↦ evenKernel.profStage1 v 89) 89)

/-- At `β = 89π/3612`, the stored values `evNode89` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode89_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 89)
      (fun v ↦ evenKernel.profStage1 v 89) 89 evNode89 = true := by
  decide +kernel

/-- The packed values at the node `90`. -/
def evNode90 : ℕ := precomputed% 2280 0x5de062c99edab094
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 90)
    (fun v ↦ evenKernel.profStage1 v 90) 90)

/-- At `β = 90π/3612`, the stored values `evNode90` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode90_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 90)
      (fun v ↦ evenKernel.profStage1 v 90) 90 evNode90 = true := by
  decide +kernel

/-- The packed values at the node `91`. -/
def evNode91 : ℕ := precomputed% 2280 0x8412f9e61c0117c9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 91)
    (fun v ↦ evenKernel.profStage1 v 91) 91)

/-- At `β = 91π/3612`, the stored values `evNode91` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode91_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 91)
      (fun v ↦ evenKernel.profStage1 v 91) 91 evNode91 = true := by
  decide +kernel

/-- The packed values at the node `92`. -/
def evNode92 : ℕ := precomputed% 2280 0x5754c2c746c8bf4f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 92)
    (fun v ↦ evenKernel.profStage1 v 92) 92)

/-- At `β = 92π/3612`, the stored values `evNode92` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode92_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 92)
      (fun v ↦ evenKernel.profStage1 v 92) 92 evNode92 = true := by
  decide +kernel

/-- The packed values at the node `93`. -/
def evNode93 : ℕ := precomputed% 2280 0xf7233e0ea63fa1b5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 93)
    (fun v ↦ evenKernel.profStage1 v 93) 93)

/-- At `β = 93π/3612`, the stored values `evNode93` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode93_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 93)
      (fun v ↦ evenKernel.profStage1 v 93) 93 evNode93 = true := by
  decide +kernel

/-- The packed values at the node `94`. -/
def evNode94 : ℕ := precomputed% 2280 0xa78b3cfb7931ad74
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 94)
    (fun v ↦ evenKernel.profStage1 v 94) 94)

/-- At `β = 94π/3612`, the stored values `evNode94` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode94_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 94)
      (fun v ↦ evenKernel.profStage1 v 94) 94 evNode94 = true := by
  decide +kernel

/-- The packed values at the node `95`. -/
def evNode95 : ℕ := precomputed% 2280 0x78d5eb97fe9cd44c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 95)
    (fun v ↦ evenKernel.profStage1 v 95) 95)

/-- At `β = 95π/3612`, the stored values `evNode95` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode95_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 95)
      (fun v ↦ evenKernel.profStage1 v 95) 95 evNode95 = true := by
  decide +kernel

/-- The packed values at the node `96`. -/
def evNode96 : ℕ := precomputed% 2280 0x9220ec7ff4159f52
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 96)
    (fun v ↦ evenKernel.profStage1 v 96) 96)

/-- At `β = 96π/3612`, the stored values `evNode96` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode96_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 96)
      (fun v ↦ evenKernel.profStage1 v 96) 96 evNode96 = true := by
  decide +kernel

/-- The packed values at the node `97`. -/
def evNode97 : ℕ := precomputed% 2280 0x451782e4b9e30a6c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 97)
    (fun v ↦ evenKernel.profStage1 v 97) 97)

/-- At `β = 97π/3612`, the stored values `evNode97` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode97_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 97)
      (fun v ↦ evenKernel.profStage1 v 97) 97 evNode97 = true := by
  decide +kernel

/-- The packed values at the node `98`. -/
def evNode98 : ℕ := precomputed% 2280 0x348b91f57c6d06cf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 98)
    (fun v ↦ evenKernel.profStage1 v 98) 98)

/-- At `β = 98π/3612`, the stored values `evNode98` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode98_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 98)
      (fun v ↦ evenKernel.profStage1 v 98) 98 evNode98 = true := by
  decide +kernel

/-- The packed values at the node `99`. -/
def evNode99 : ℕ := precomputed% 2280 0xdf666d6741df54ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 99)
    (fun v ↦ evenKernel.profStage1 v 99) 99)

/-- At `β = 99π/3612`, the stored values `evNode99` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode99_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 99)
      (fun v ↦ evenKernel.profStage1 v 99) 99 evNode99 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
