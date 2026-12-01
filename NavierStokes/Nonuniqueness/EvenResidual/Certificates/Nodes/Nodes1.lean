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
# The even residual pairings at the nodes 25 to 49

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

/-- The packed values at the node `25`. -/
def evNode25 : ℕ := precomputed% 2280 0x48d1442e866f3076
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 25)
    (fun v ↦ evenKernel.profStage1 v 25) 25)

/-- At `β = 25π/3612`, the stored values `evNode25` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode25_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 25)
      (fun v ↦ evenKernel.profStage1 v 25) 25 evNode25 = true := by
  decide +kernel

/-- The packed values at the node `26`. -/
def evNode26 : ℕ := precomputed% 2280 0xced3eaab076f7365
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 26)
    (fun v ↦ evenKernel.profStage1 v 26) 26)

/-- At `β = 26π/3612`, the stored values `evNode26` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode26_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 26)
      (fun v ↦ evenKernel.profStage1 v 26) 26 evNode26 = true := by
  decide +kernel

/-- The packed values at the node `27`. -/
def evNode27 : ℕ := precomputed% 2280 0x39725bacc23b96ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 27)
    (fun v ↦ evenKernel.profStage1 v 27) 27)

/-- At `β = 27π/3612`, the stored values `evNode27` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode27_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 27)
      (fun v ↦ evenKernel.profStage1 v 27) 27 evNode27 = true := by
  decide +kernel

/-- The packed values at the node `28`. -/
def evNode28 : ℕ := precomputed% 2280 0xfc9397db388646da
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 28)
    (fun v ↦ evenKernel.profStage1 v 28) 28)

/-- At `β = 28π/3612`, the stored values `evNode28` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode28_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 28)
      (fun v ↦ evenKernel.profStage1 v 28) 28 evNode28 = true := by
  decide +kernel

/-- The packed values at the node `29`. -/
def evNode29 : ℕ := precomputed% 2280 0x4fd15d984793719f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 29)
    (fun v ↦ evenKernel.profStage1 v 29) 29)

/-- At `β = 29π/3612`, the stored values `evNode29` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode29_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 29)
      (fun v ↦ evenKernel.profStage1 v 29) 29 evNode29 = true := by
  decide +kernel

/-- The packed values at the node `30`. -/
def evNode30 : ℕ := precomputed% 2280 0xc5d3828b80dcc157
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 30)
    (fun v ↦ evenKernel.profStage1 v 30) 30)

/-- At `β = 30π/3612`, the stored values `evNode30` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode30_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 30)
      (fun v ↦ evenKernel.profStage1 v 30) 30 evNode30 = true := by
  decide +kernel

/-- The packed values at the node `31`. -/
def evNode31 : ℕ := precomputed% 2280 0xef54a413d7941a2a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 31)
    (fun v ↦ evenKernel.profStage1 v 31) 31)

/-- At `β = 31π/3612`, the stored values `evNode31` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode31_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 31)
      (fun v ↦ evenKernel.profStage1 v 31) 31 evNode31 = true := by
  decide +kernel

/-- The packed values at the node `32`. -/
def evNode32 : ℕ := precomputed% 2280 0xdbbc71f68689603c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 32)
    (fun v ↦ evenKernel.profStage1 v 32) 32)

/-- At `β = 32π/3612`, the stored values `evNode32` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode32_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 32)
      (fun v ↦ evenKernel.profStage1 v 32) 32 evNode32 = true := by
  decide +kernel

/-- The packed values at the node `33`. -/
def evNode33 : ℕ := precomputed% 2280 0x2b37a7a40bae145d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 33)
    (fun v ↦ evenKernel.profStage1 v 33) 33)

/-- At `β = 33π/3612`, the stored values `evNode33` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode33_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 33)
      (fun v ↦ evenKernel.profStage1 v 33) 33 evNode33 = true := by
  decide +kernel

/-- The packed values at the node `34`. -/
def evNode34 : ℕ := precomputed% 2280 0x448dad6c56ee8975
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 34)
    (fun v ↦ evenKernel.profStage1 v 34) 34)

/-- At `β = 34π/3612`, the stored values `evNode34` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode34_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 34)
      (fun v ↦ evenKernel.profStage1 v 34) 34 evNode34 = true := by
  decide +kernel

/-- The packed values at the node `35`. -/
def evNode35 : ℕ := precomputed% 2280 0x8acb50154b058a7a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 35)
    (fun v ↦ evenKernel.profStage1 v 35) 35)

/-- At `β = 35π/3612`, the stored values `evNode35` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode35_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 35)
      (fun v ↦ evenKernel.profStage1 v 35) 35 evNode35 = true := by
  decide +kernel

/-- The packed values at the node `36`. -/
def evNode36 : ℕ := precomputed% 2280 0xfececd406e10bad7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 36)
    (fun v ↦ evenKernel.profStage1 v 36) 36)

/-- At `β = 36π/3612`, the stored values `evNode36` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode36_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 36)
      (fun v ↦ evenKernel.profStage1 v 36) 36 evNode36 = true := by
  decide +kernel

/-- The packed values at the node `37`. -/
def evNode37 : ℕ := precomputed% 2280 0x00b6ed00c783e56b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 37)
    (fun v ↦ evenKernel.profStage1 v 37) 37)

/-- At `β = 37π/3612`, the stored values `evNode37` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode37_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 37)
      (fun v ↦ evenKernel.profStage1 v 37) 37 evNode37 = true := by
  decide +kernel

/-- The packed values at the node `38`. -/
def evNode38 : ℕ := precomputed% 2280 0xcfbe42db66dfcbc0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 38)
    (fun v ↦ evenKernel.profStage1 v 38) 38)

/-- At `β = 38π/3612`, the stored values `evNode38` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode38_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 38)
      (fun v ↦ evenKernel.profStage1 v 38) 38 evNode38 = true := by
  decide +kernel

/-- The packed values at the node `39`. -/
def evNode39 : ℕ := precomputed% 2280 0x818603b2f7925eb9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 39)
    (fun v ↦ evenKernel.profStage1 v 39) 39)

/-- At `β = 39π/3612`, the stored values `evNode39` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode39_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 39)
      (fun v ↦ evenKernel.profStage1 v 39) 39 evNode39 = true := by
  decide +kernel

/-- The packed values at the node `40`. -/
def evNode40 : ℕ := precomputed% 2280 0x70756aeb18ed1685
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 40)
    (fun v ↦ evenKernel.profStage1 v 40) 40)

/-- At `β = 40π/3612`, the stored values `evNode40` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode40_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 40)
      (fun v ↦ evenKernel.profStage1 v 40) 40 evNode40 = true := by
  decide +kernel

/-- The packed values at the node `41`. -/
def evNode41 : ℕ := precomputed% 2280 0x57b9a5258c7bb406
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 41)
    (fun v ↦ evenKernel.profStage1 v 41) 41)

/-- At `β = 41π/3612`, the stored values `evNode41` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode41_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 41)
      (fun v ↦ evenKernel.profStage1 v 41) 41 evNode41 = true := by
  decide +kernel

/-- The packed values at the node `42`. -/
def evNode42 : ℕ := precomputed% 2280 0x20d9d1ddf0e1506e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 42)
    (fun v ↦ evenKernel.profStage1 v 42) 42)

/-- At `β = 42π/3612`, the stored values `evNode42` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode42_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 42)
      (fun v ↦ evenKernel.profStage1 v 42) 42 evNode42 = true := by
  decide +kernel

/-- The packed values at the node `43`. -/
def evNode43 : ℕ := precomputed% 2280 0x009e2ee6765771d7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 43)
    (fun v ↦ evenKernel.profStage1 v 43) 43)

/-- At `β = 43π/3612`, the stored values `evNode43` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode43_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 43)
      (fun v ↦ evenKernel.profStage1 v 43) 43 evNode43 = true := by
  decide +kernel

/-- The packed values at the node `44`. -/
def evNode44 : ℕ := precomputed% 2280 0x853cc56b97b38d8a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 44)
    (fun v ↦ evenKernel.profStage1 v 44) 44)

/-- At `β = 44π/3612`, the stored values `evNode44` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode44_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 44)
      (fun v ↦ evenKernel.profStage1 v 44) 44 evNode44 = true := by
  decide +kernel

/-- The packed values at the node `45`. -/
def evNode45 : ℕ := precomputed% 2280 0x0b5e9daac79eaeb2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 45)
    (fun v ↦ evenKernel.profStage1 v 45) 45)

/-- At `β = 45π/3612`, the stored values `evNode45` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode45_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 45)
      (fun v ↦ evenKernel.profStage1 v 45) 45 evNode45 = true := by
  decide +kernel

/-- The packed values at the node `46`. -/
def evNode46 : ℕ := precomputed% 2280 0x87997811c0d07dde
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 46)
    (fun v ↦ evenKernel.profStage1 v 46) 46)

/-- At `β = 46π/3612`, the stored values `evNode46` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode46_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 46)
      (fun v ↦ evenKernel.profStage1 v 46) 46 evNode46 = true := by
  decide +kernel

/-- The packed values at the node `47`. -/
def evNode47 : ℕ := precomputed% 2280 0xdc8eaebfdac75125
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 47)
    (fun v ↦ evenKernel.profStage1 v 47) 47)

/-- At `β = 47π/3612`, the stored values `evNode47` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode47_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 47)
      (fun v ↦ evenKernel.profStage1 v 47) 47 evNode47 = true := by
  decide +kernel

/-- The packed values at the node `48`. -/
def evNode48 : ℕ := precomputed% 2280 0x1282abfb400b512b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 48)
    (fun v ↦ evenKernel.profStage1 v 48) 48)

/-- At `β = 48π/3612`, the stored values `evNode48` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode48_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 48)
      (fun v ↦ evenKernel.profStage1 v 48) 48 evNode48 = true := by
  decide +kernel

/-- The packed values at the node `49`. -/
def evNode49 : ℕ := precomputed% 2280 0x88122b14ef420f70
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 49)
    (fun v ↦ evenKernel.profStage1 v 49) 49)

/-- At `β = 49π/3612`, the stored values `evNode49` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode49_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 49)
      (fun v ↦ evenKernel.profStage1 v 49) 49 evNode49 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
