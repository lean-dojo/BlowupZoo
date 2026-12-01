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
# The even residual pairings at the nodes 50 to 74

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

/-- The packed values at the node `50`. -/
def evNode50 : ℕ := precomputed% 2280 0xef86ef0bd4d64327
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 50)
    (fun v ↦ evenKernel.profStage1 v 50) 50)

/-- At `β = 50π/3612`, the stored values `evNode50` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode50_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 50)
      (fun v ↦ evenKernel.profStage1 v 50) 50 evNode50 = true := by
  decide +kernel

/-- The packed values at the node `51`. -/
def evNode51 : ℕ := precomputed% 2280 0x8fd3d52e870ceea9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 51)
    (fun v ↦ evenKernel.profStage1 v 51) 51)

/-- At `β = 51π/3612`, the stored values `evNode51` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode51_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 51)
      (fun v ↦ evenKernel.profStage1 v 51) 51 evNode51 = true := by
  decide +kernel

/-- The packed values at the node `52`. -/
def evNode52 : ℕ := precomputed% 2280 0xc5538fd50521d1bb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 52)
    (fun v ↦ evenKernel.profStage1 v 52) 52)

/-- At `β = 52π/3612`, the stored values `evNode52` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode52_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 52)
      (fun v ↦ evenKernel.profStage1 v 52) 52 evNode52 = true := by
  decide +kernel

/-- The packed values at the node `53`. -/
def evNode53 : ℕ := precomputed% 2280 0x18a0a3eb75d14890
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 53)
    (fun v ↦ evenKernel.profStage1 v 53) 53)

/-- At `β = 53π/3612`, the stored values `evNode53` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode53_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 53)
      (fun v ↦ evenKernel.profStage1 v 53) 53 evNode53 = true := by
  decide +kernel

/-- The packed values at the node `54`. -/
def evNode54 : ℕ := precomputed% 2280 0x2c8b10053d07a95e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 54)
    (fun v ↦ evenKernel.profStage1 v 54) 54)

/-- At `β = 54π/3612`, the stored values `evNode54` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode54_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 54)
      (fun v ↦ evenKernel.profStage1 v 54) 54 evNode54 = true := by
  decide +kernel

/-- The packed values at the node `55`. -/
def evNode55 : ℕ := precomputed% 2280 0x947eef50acc64424
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 55)
    (fun v ↦ evenKernel.profStage1 v 55) 55)

/-- At `β = 55π/3612`, the stored values `evNode55` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode55_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 55)
      (fun v ↦ evenKernel.profStage1 v 55) 55 evNode55 = true := by
  decide +kernel

/-- The packed values at the node `56`. -/
def evNode56 : ℕ := precomputed% 2280 0x1d5c310fe33b3c2f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 56)
    (fun v ↦ evenKernel.profStage1 v 56) 56)

/-- At `β = 56π/3612`, the stored values `evNode56` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode56_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 56)
      (fun v ↦ evenKernel.profStage1 v 56) 56 evNode56 = true := by
  decide +kernel

/-- The packed values at the node `57`. -/
def evNode57 : ℕ := precomputed% 2280 0xb833a713ff8317e6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 57)
    (fun v ↦ evenKernel.profStage1 v 57) 57)

/-- At `β = 57π/3612`, the stored values `evNode57` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode57_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 57)
      (fun v ↦ evenKernel.profStage1 v 57) 57 evNode57 = true := by
  decide +kernel

/-- The packed values at the node `58`. -/
def evNode58 : ℕ := precomputed% 2280 0xccf6bede73253641
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 58)
    (fun v ↦ evenKernel.profStage1 v 58) 58)

/-- At `β = 58π/3612`, the stored values `evNode58` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode58_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 58)
      (fun v ↦ evenKernel.profStage1 v 58) 58 evNode58 = true := by
  decide +kernel

/-- The packed values at the node `59`. -/
def evNode59 : ℕ := precomputed% 2280 0xbe6daca7b16fa3d7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 59)
    (fun v ↦ evenKernel.profStage1 v 59) 59)

/-- At `β = 59π/3612`, the stored values `evNode59` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode59_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 59)
      (fun v ↦ evenKernel.profStage1 v 59) 59 evNode59 = true := by
  decide +kernel

/-- The packed values at the node `60`. -/
def evNode60 : ℕ := precomputed% 2280 0x22863aa9d3c021c4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 60)
    (fun v ↦ evenKernel.profStage1 v 60) 60)

/-- At `β = 60π/3612`, the stored values `evNode60` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode60_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 60)
      (fun v ↦ evenKernel.profStage1 v 60) 60 evNode60 = true := by
  decide +kernel

/-- The packed values at the node `61`. -/
def evNode61 : ℕ := precomputed% 2280 0x74128d14f9e10663
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 61)
    (fun v ↦ evenKernel.profStage1 v 61) 61)

/-- At `β = 61π/3612`, the stored values `evNode61` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode61_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 61)
      (fun v ↦ evenKernel.profStage1 v 61) 61 evNode61 = true := by
  decide +kernel

/-- The packed values at the node `62`. -/
def evNode62 : ℕ := precomputed% 2280 0x0564eac5eedcf66c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 62)
    (fun v ↦ evenKernel.profStage1 v 62) 62)

/-- At `β = 62π/3612`, the stored values `evNode62` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode62_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 62)
      (fun v ↦ evenKernel.profStage1 v 62) 62 evNode62 = true := by
  decide +kernel

/-- The packed values at the node `63`. -/
def evNode63 : ℕ := precomputed% 2280 0x9b6d802fafa6f2cd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 63)
    (fun v ↦ evenKernel.profStage1 v 63) 63)

/-- At `β = 63π/3612`, the stored values `evNode63` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode63_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 63)
      (fun v ↦ evenKernel.profStage1 v 63) 63 evNode63 = true := by
  decide +kernel

/-- The packed values at the node `64`. -/
def evNode64 : ℕ := precomputed% 2280 0xcb06400f5f4180ba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 64)
    (fun v ↦ evenKernel.profStage1 v 64) 64)

/-- At `β = 64π/3612`, the stored values `evNode64` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode64_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 64)
      (fun v ↦ evenKernel.profStage1 v 64) 64 evNode64 = true := by
  decide +kernel

/-- The packed values at the node `65`. -/
def evNode65 : ℕ := precomputed% 2280 0xb81e28853158602b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 65)
    (fun v ↦ evenKernel.profStage1 v 65) 65)

/-- At `β = 65π/3612`, the stored values `evNode65` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode65_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 65)
      (fun v ↦ evenKernel.profStage1 v 65) 65 evNode65 = true := by
  decide +kernel

/-- The packed values at the node `66`. -/
def evNode66 : ℕ := precomputed% 2280 0xabf07e8590e4a8ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 66)
    (fun v ↦ evenKernel.profStage1 v 66) 66)

/-- At `β = 66π/3612`, the stored values `evNode66` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode66_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 66)
      (fun v ↦ evenKernel.profStage1 v 66) 66 evNode66 = true := by
  decide +kernel

/-- The packed values at the node `67`. -/
def evNode67 : ℕ := precomputed% 2280 0x24e8bf222bb4e57e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 67)
    (fun v ↦ evenKernel.profStage1 v 67) 67)

/-- At `β = 67π/3612`, the stored values `evNode67` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode67_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 67)
      (fun v ↦ evenKernel.profStage1 v 67) 67 evNode67 = true := by
  decide +kernel

/-- The packed values at the node `68`. -/
def evNode68 : ℕ := precomputed% 2280 0x87558ff27e331bfa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 68)
    (fun v ↦ evenKernel.profStage1 v 68) 68)

/-- At `β = 68π/3612`, the stored values `evNode68` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode68_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 68)
      (fun v ↦ evenKernel.profStage1 v 68) 68 evNode68 = true := by
  decide +kernel

/-- The packed values at the node `69`. -/
def evNode69 : ℕ := precomputed% 2280 0x9c38bf44590b1bfd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 69)
    (fun v ↦ evenKernel.profStage1 v 69) 69)

/-- At `β = 69π/3612`, the stored values `evNode69` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode69_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 69)
      (fun v ↦ evenKernel.profStage1 v 69) 69 evNode69 = true := by
  decide +kernel

/-- The packed values at the node `70`. -/
def evNode70 : ℕ := precomputed% 2280 0x62b4bd35bd9bb25e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 70)
    (fun v ↦ evenKernel.profStage1 v 70) 70)

/-- At `β = 70π/3612`, the stored values `evNode70` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode70_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 70)
      (fun v ↦ evenKernel.profStage1 v 70) 70 evNode70 = true := by
  decide +kernel

/-- The packed values at the node `71`. -/
def evNode71 : ℕ := precomputed% 2280 0xf4040bc723324c86
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 71)
    (fun v ↦ evenKernel.profStage1 v 71) 71)

/-- At `β = 71π/3612`, the stored values `evNode71` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode71_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 71)
      (fun v ↦ evenKernel.profStage1 v 71) 71 evNode71 = true := by
  decide +kernel

/-- The packed values at the node `72`. -/
def evNode72 : ℕ := precomputed% 2280 0xc8e5b429e1dfaa2a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 72)
    (fun v ↦ evenKernel.profStage1 v 72) 72)

/-- At `β = 72π/3612`, the stored values `evNode72` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode72_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 72)
      (fun v ↦ evenKernel.profStage1 v 72) 72 evNode72 = true := by
  decide +kernel

/-- The packed values at the node `73`. -/
def evNode73 : ℕ := precomputed% 2280 0x82eb4eb5c83833a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 73)
    (fun v ↦ evenKernel.profStage1 v 73) 73)

/-- At `β = 73π/3612`, the stored values `evNode73` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode73_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 73)
      (fun v ↦ evenKernel.profStage1 v 73) 73 evNode73 = true := by
  decide +kernel

/-- The packed values at the node `74`. -/
def evNode74 : ℕ := precomputed% 2280 0xa294c5e502dc3c70
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 74)
    (fun v ↦ evenKernel.profStage1 v 74) 74)

/-- At `β = 74π/3612`, the stored values `evNode74` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode74_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 74)
      (fun v ↦ evenKernel.profStage1 v 74) 74 evNode74 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
