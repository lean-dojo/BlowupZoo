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
# The even residual pairings at the nodes 200 to 224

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

/-- The packed values at the node `200`. -/
def evNode200 : ℕ := precomputed% 2280 0xd7a3b9ed955cb44b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 200)
    (fun v ↦ evenKernel.profStage1 v 200) 200)

/-- At `β = 200π/3612`, the stored values `evNode200` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode200_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 200)
      (fun v ↦ evenKernel.profStage1 v 200) 200 evNode200 = true := by
  decide +kernel

/-- The packed values at the node `201`. -/
def evNode201 : ℕ := precomputed% 2280 0x63e6592aa91c09ec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 201)
    (fun v ↦ evenKernel.profStage1 v 201) 201)

/-- At `β = 201π/3612`, the stored values `evNode201` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode201_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 201)
      (fun v ↦ evenKernel.profStage1 v 201) 201 evNode201 = true := by
  decide +kernel

/-- The packed values at the node `202`. -/
def evNode202 : ℕ := precomputed% 2280 0x7503a60ae1f80b54
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 202)
    (fun v ↦ evenKernel.profStage1 v 202) 202)

/-- At `β = 202π/3612`, the stored values `evNode202` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode202_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 202)
      (fun v ↦ evenKernel.profStage1 v 202) 202 evNode202 = true := by
  decide +kernel

/-- The packed values at the node `203`. -/
def evNode203 : ℕ := precomputed% 2280 0x90881a3ae86f9e01
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 203)
    (fun v ↦ evenKernel.profStage1 v 203) 203)

/-- At `β = 203π/3612`, the stored values `evNode203` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode203_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 203)
      (fun v ↦ evenKernel.profStage1 v 203) 203 evNode203 = true := by
  decide +kernel

/-- The packed values at the node `204`. -/
def evNode204 : ℕ := precomputed% 2280 0x9d07b7d4f6e79bfb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 204)
    (fun v ↦ evenKernel.profStage1 v 204) 204)

/-- At `β = 204π/3612`, the stored values `evNode204` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode204_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 204)
      (fun v ↦ evenKernel.profStage1 v 204) 204 evNode204 = true := by
  decide +kernel

/-- The packed values at the node `205`. -/
def evNode205 : ℕ := precomputed% 2280 0x1a0f291597a2064b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 205)
    (fun v ↦ evenKernel.profStage1 v 205) 205)

/-- At `β = 205π/3612`, the stored values `evNode205` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode205_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 205)
      (fun v ↦ evenKernel.profStage1 v 205) 205 evNode205 = true := by
  decide +kernel

/-- The packed values at the node `206`. -/
def evNode206 : ℕ := precomputed% 2280 0xb79fd5fa9844561f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 206)
    (fun v ↦ evenKernel.profStage1 v 206) 206)

/-- At `β = 206π/3612`, the stored values `evNode206` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode206_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 206)
      (fun v ↦ evenKernel.profStage1 v 206) 206 evNode206 = true := by
  decide +kernel

/-- The packed values at the node `207`. -/
def evNode207 : ℕ := precomputed% 2280 0x3845803429ff2df7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 207)
    (fun v ↦ evenKernel.profStage1 v 207) 207)

/-- At `β = 207π/3612`, the stored values `evNode207` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode207_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 207)
      (fun v ↦ evenKernel.profStage1 v 207) 207 evNode207 = true := by
  decide +kernel

/-- The packed values at the node `208`. -/
def evNode208 : ℕ := precomputed% 2280 0x425378b5ad524232
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 208)
    (fun v ↦ evenKernel.profStage1 v 208) 208)

/-- At `β = 208π/3612`, the stored values `evNode208` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode208_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 208)
      (fun v ↦ evenKernel.profStage1 v 208) 208 evNode208 = true := by
  decide +kernel

/-- The packed values at the node `209`. -/
def evNode209 : ℕ := precomputed% 2280 0xddc7852643561b5a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 209)
    (fun v ↦ evenKernel.profStage1 v 209) 209)

/-- At `β = 209π/3612`, the stored values `evNode209` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode209_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 209)
      (fun v ↦ evenKernel.profStage1 v 209) 209 evNode209 = true := by
  decide +kernel

/-- The packed values at the node `210`. -/
def evNode210 : ℕ := precomputed% 2280 0xd7ba92eba3ce76d6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 210)
    (fun v ↦ evenKernel.profStage1 v 210) 210)

/-- At `β = 210π/3612`, the stored values `evNode210` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode210_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 210)
      (fun v ↦ evenKernel.profStage1 v 210) 210 evNode210 = true := by
  decide +kernel

/-- The packed values at the node `211`. -/
def evNode211 : ℕ := precomputed% 2280 0xe77bc2814cb10f6d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 211)
    (fun v ↦ evenKernel.profStage1 v 211) 211)

/-- At `β = 211π/3612`, the stored values `evNode211` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode211_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 211)
      (fun v ↦ evenKernel.profStage1 v 211) 211 evNode211 = true := by
  decide +kernel

/-- The packed values at the node `212`. -/
def evNode212 : ℕ := precomputed% 2280 0x722e215e5a57ee24
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 212)
    (fun v ↦ evenKernel.profStage1 v 212) 212)

/-- At `β = 212π/3612`, the stored values `evNode212` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode212_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 212)
      (fun v ↦ evenKernel.profStage1 v 212) 212 evNode212 = true := by
  decide +kernel

/-- The packed values at the node `213`. -/
def evNode213 : ℕ := precomputed% 2280 0x00dfdf5b01d983ee
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 213)
    (fun v ↦ evenKernel.profStage1 v 213) 213)

/-- At `β = 213π/3612`, the stored values `evNode213` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode213_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 213)
      (fun v ↦ evenKernel.profStage1 v 213) 213 evNode213 = true := by
  decide +kernel

/-- The packed values at the node `214`. -/
def evNode214 : ℕ := precomputed% 2280 0x41bb92ec485e8be8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 214)
    (fun v ↦ evenKernel.profStage1 v 214) 214)

/-- At `β = 214π/3612`, the stored values `evNode214` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode214_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 214)
      (fun v ↦ evenKernel.profStage1 v 214) 214 evNode214 = true := by
  decide +kernel

/-- The packed values at the node `215`. -/
def evNode215 : ℕ := precomputed% 2280 0x4e2e393ff22da9c1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 215)
    (fun v ↦ evenKernel.profStage1 v 215) 215)

/-- At `β = 215π/3612`, the stored values `evNode215` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode215_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 215)
      (fun v ↦ evenKernel.profStage1 v 215) 215 evNode215 = true := by
  decide +kernel

/-- The packed values at the node `216`. -/
def evNode216 : ℕ := precomputed% 2280 0x78c8dd1318bf5f4e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 216)
    (fun v ↦ evenKernel.profStage1 v 216) 216)

/-- At `β = 216π/3612`, the stored values `evNode216` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode216_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 216)
      (fun v ↦ evenKernel.profStage1 v 216) 216 evNode216 = true := by
  decide +kernel

/-- The packed values at the node `217`. -/
def evNode217 : ℕ := precomputed% 2280 0xe2e2ca267aa89793
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 217)
    (fun v ↦ evenKernel.profStage1 v 217) 217)

/-- At `β = 217π/3612`, the stored values `evNode217` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode217_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 217)
      (fun v ↦ evenKernel.profStage1 v 217) 217 evNode217 = true := by
  decide +kernel

/-- The packed values at the node `218`. -/
def evNode218 : ℕ := precomputed% 2280 0x7a211b76fca3c9e4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 218)
    (fun v ↦ evenKernel.profStage1 v 218) 218)

/-- At `β = 218π/3612`, the stored values `evNode218` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode218_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 218)
      (fun v ↦ evenKernel.profStage1 v 218) 218 evNode218 = true := by
  decide +kernel

/-- The packed values at the node `219`. -/
def evNode219 : ℕ := precomputed% 2280 0xdf706219d8533bdc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 219)
    (fun v ↦ evenKernel.profStage1 v 219) 219)

/-- At `β = 219π/3612`, the stored values `evNode219` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode219_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 219)
      (fun v ↦ evenKernel.profStage1 v 219) 219 evNode219 = true := by
  decide +kernel

/-- The packed values at the node `220`. -/
def evNode220 : ℕ := precomputed% 2280 0x4f0c7af1230d407b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 220)
    (fun v ↦ evenKernel.profStage1 v 220) 220)

/-- At `β = 220π/3612`, the stored values `evNode220` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode220_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 220)
      (fun v ↦ evenKernel.profStage1 v 220) 220 evNode220 = true := by
  decide +kernel

/-- The packed values at the node `221`. -/
def evNode221 : ℕ := precomputed% 2280 0x86cb71abe14df154
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 221)
    (fun v ↦ evenKernel.profStage1 v 221) 221)

/-- At `β = 221π/3612`, the stored values `evNode221` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode221_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 221)
      (fun v ↦ evenKernel.profStage1 v 221) 221 evNode221 = true := by
  decide +kernel

/-- The packed values at the node `222`. -/
def evNode222 : ℕ := precomputed% 2280 0xa1987a4008c5704a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 222)
    (fun v ↦ evenKernel.profStage1 v 222) 222)

/-- At `β = 222π/3612`, the stored values `evNode222` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode222_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 222)
      (fun v ↦ evenKernel.profStage1 v 222) 222 evNode222 = true := by
  decide +kernel

/-- The packed values at the node `223`. -/
def evNode223 : ℕ := precomputed% 2280 0x852e817bbbeef304
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 223)
    (fun v ↦ evenKernel.profStage1 v 223) 223)

/-- At `β = 223π/3612`, the stored values `evNode223` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode223_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 223)
      (fun v ↦ evenKernel.profStage1 v 223) 223 evNode223 = true := by
  decide +kernel

/-- The packed values at the node `224`. -/
def evNode224 : ℕ := precomputed% 2280 0xcd65b736e17a63da
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 224)
    (fun v ↦ evenKernel.profStage1 v 224) 224)

/-- At `β = 224π/3612`, the stored values `evNode224` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode224_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 224)
      (fun v ↦ evenKernel.profStage1 v 224) 224 evNode224 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
