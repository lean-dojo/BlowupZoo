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
# The even residual pairings at the nodes 300 to 324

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

/-- The packed values at the node `300`. -/
def evNode300 : ℕ := precomputed% 2280 0x9f2ec826e0cd73cb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 300)
    (fun v ↦ evenKernel.profStage1 v 300) 300)

/-- At `β = 300π/3612`, the stored values `evNode300` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode300_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 300)
      (fun v ↦ evenKernel.profStage1 v 300) 300 evNode300 = true := by
  decide +kernel

/-- The packed values at the node `301`. -/
def evNode301 : ℕ := precomputed% 2280 0x75a8710cd9faa831
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 301)
    (fun v ↦ evenKernel.profStage1 v 301) 301)

/-- At `β = 301π/3612`, the stored values `evNode301` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode301_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 301)
      (fun v ↦ evenKernel.profStage1 v 301) 301 evNode301 = true := by
  decide +kernel

/-- The packed values at the node `302`. -/
def evNode302 : ℕ := precomputed% 2280 0xeae54cf3fad98677
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 302)
    (fun v ↦ evenKernel.profStage1 v 302) 302)

/-- At `β = 302π/3612`, the stored values `evNode302` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode302_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 302)
      (fun v ↦ evenKernel.profStage1 v 302) 302 evNode302 = true := by
  decide +kernel

/-- The packed values at the node `303`. -/
def evNode303 : ℕ := precomputed% 2280 0xdf7592f6dd9c97c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 303)
    (fun v ↦ evenKernel.profStage1 v 303) 303)

/-- At `β = 303π/3612`, the stored values `evNode303` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode303_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 303)
      (fun v ↦ evenKernel.profStage1 v 303) 303 evNode303 = true := by
  decide +kernel

/-- The packed values at the node `304`. -/
def evNode304 : ℕ := precomputed% 2280 0x2e04a499b2499d5e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 304)
    (fun v ↦ evenKernel.profStage1 v 304) 304)

/-- At `β = 304π/3612`, the stored values `evNode304` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode304_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 304)
      (fun v ↦ evenKernel.profStage1 v 304) 304 evNode304 = true := by
  decide +kernel

/-- The packed values at the node `305`. -/
def evNode305 : ℕ := precomputed% 2280 0x12057c737c46ec3d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 305)
    (fun v ↦ evenKernel.profStage1 v 305) 305)

/-- At `β = 305π/3612`, the stored values `evNode305` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode305_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 305)
      (fun v ↦ evenKernel.profStage1 v 305) 305 evNode305 = true := by
  decide +kernel

/-- The packed values at the node `306`. -/
def evNode306 : ℕ := precomputed% 2280 0x157b14d2e3b58539
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 306)
    (fun v ↦ evenKernel.profStage1 v 306) 306)

/-- At `β = 306π/3612`, the stored values `evNode306` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode306_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 306)
      (fun v ↦ evenKernel.profStage1 v 306) 306 evNode306 = true := by
  decide +kernel

/-- The packed values at the node `307`. -/
def evNode307 : ℕ := precomputed% 2280 0x3ced17b09b7e5410
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 307)
    (fun v ↦ evenKernel.profStage1 v 307) 307)

/-- At `β = 307π/3612`, the stored values `evNode307` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode307_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 307)
      (fun v ↦ evenKernel.profStage1 v 307) 307 evNode307 = true := by
  decide +kernel

/-- The packed values at the node `308`. -/
def evNode308 : ℕ := precomputed% 2280 0xe30db2b0acc1eba3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 308)
    (fun v ↦ evenKernel.profStage1 v 308) 308)

/-- At `β = 308π/3612`, the stored values `evNode308` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode308_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 308)
      (fun v ↦ evenKernel.profStage1 v 308) 308 evNode308 = true := by
  decide +kernel

/-- The packed values at the node `309`. -/
def evNode309 : ℕ := precomputed% 2280 0x096aedb52db328ab
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 309)
    (fun v ↦ evenKernel.profStage1 v 309) 309)

/-- At `β = 309π/3612`, the stored values `evNode309` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode309_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 309)
      (fun v ↦ evenKernel.profStage1 v 309) 309 evNode309 = true := by
  decide +kernel

/-- The packed values at the node `310`. -/
def evNode310 : ℕ := precomputed% 2280 0x7e7b1a727c46a321
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 310)
    (fun v ↦ evenKernel.profStage1 v 310) 310)

/-- At `β = 310π/3612`, the stored values `evNode310` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode310_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 310)
      (fun v ↦ evenKernel.profStage1 v 310) 310 evNode310 = true := by
  decide +kernel

/-- The packed values at the node `311`. -/
def evNode311 : ℕ := precomputed% 2280 0x1ae82ff8c1cd723d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 311)
    (fun v ↦ evenKernel.profStage1 v 311) 311)

/-- At `β = 311π/3612`, the stored values `evNode311` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode311_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 311)
      (fun v ↦ evenKernel.profStage1 v 311) 311 evNode311 = true := by
  decide +kernel

/-- The packed values at the node `312`. -/
def evNode312 : ℕ := precomputed% 2280 0xef902ccb6117e7a5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 312)
    (fun v ↦ evenKernel.profStage1 v 312) 312)

/-- At `β = 312π/3612`, the stored values `evNode312` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode312_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 312)
      (fun v ↦ evenKernel.profStage1 v 312) 312 evNode312 = true := by
  decide +kernel

/-- The packed values at the node `313`. -/
def evNode313 : ℕ := precomputed% 2280 0xf47655d88d66c93d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 313)
    (fun v ↦ evenKernel.profStage1 v 313) 313)

/-- At `β = 313π/3612`, the stored values `evNode313` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode313_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 313)
      (fun v ↦ evenKernel.profStage1 v 313) 313 evNode313 = true := by
  decide +kernel

/-- The packed values at the node `314`. -/
def evNode314 : ℕ := precomputed% 2280 0x9b8b1a0656b6aec4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 314)
    (fun v ↦ evenKernel.profStage1 v 314) 314)

/-- At `β = 314π/3612`, the stored values `evNode314` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode314_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 314)
      (fun v ↦ evenKernel.profStage1 v 314) 314 evNode314 = true := by
  decide +kernel

/-- The packed values at the node `315`. -/
def evNode315 : ℕ := precomputed% 2280 0x8858ae18611ee6e5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 315)
    (fun v ↦ evenKernel.profStage1 v 315) 315)

/-- At `β = 315π/3612`, the stored values `evNode315` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode315_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 315)
      (fun v ↦ evenKernel.profStage1 v 315) 315 evNode315 = true := by
  decide +kernel

/-- The packed values at the node `316`. -/
def evNode316 : ℕ := precomputed% 2280 0x5e5256cf3d2d4679
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 316)
    (fun v ↦ evenKernel.profStage1 v 316) 316)

/-- At `β = 316π/3612`, the stored values `evNode316` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode316_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 316)
      (fun v ↦ evenKernel.profStage1 v 316) 316 evNode316 = true := by
  decide +kernel

/-- The packed values at the node `317`. -/
def evNode317 : ℕ := precomputed% 2280 0xbb1adc637be6b3f0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 317)
    (fun v ↦ evenKernel.profStage1 v 317) 317)

/-- At `β = 317π/3612`, the stored values `evNode317` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode317_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 317)
      (fun v ↦ evenKernel.profStage1 v 317) 317 evNode317 = true := by
  decide +kernel

/-- The packed values at the node `318`. -/
def evNode318 : ℕ := precomputed% 2280 0xcfb133ad9ff06c69
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 318)
    (fun v ↦ evenKernel.profStage1 v 318) 318)

/-- At `β = 318π/3612`, the stored values `evNode318` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode318_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 318)
      (fun v ↦ evenKernel.profStage1 v 318) 318 evNode318 = true := by
  decide +kernel

/-- The packed values at the node `319`. -/
def evNode319 : ℕ := precomputed% 2280 0xae79efe7ba7c1538
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 319)
    (fun v ↦ evenKernel.profStage1 v 319) 319)

/-- At `β = 319π/3612`, the stored values `evNode319` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode319_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 319)
      (fun v ↦ evenKernel.profStage1 v 319) 319 evNode319 = true := by
  decide +kernel

/-- The packed values at the node `320`. -/
def evNode320 : ℕ := precomputed% 2280 0x65090109ea102bb1
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 320)
    (fun v ↦ evenKernel.profStage1 v 320) 320)

/-- At `β = 320π/3612`, the stored values `evNode320` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode320_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 320)
      (fun v ↦ evenKernel.profStage1 v 320) 320 evNode320 = true := by
  decide +kernel

/-- The packed values at the node `321`. -/
def evNode321 : ℕ := precomputed% 2280 0x4903a14c57cd027b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 321)
    (fun v ↦ evenKernel.profStage1 v 321) 321)

/-- At `β = 321π/3612`, the stored values `evNode321` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode321_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 321)
      (fun v ↦ evenKernel.profStage1 v 321) 321 evNode321 = true := by
  decide +kernel

/-- The packed values at the node `322`. -/
def evNode322 : ℕ := precomputed% 2280 0xff0cdc916f49d7aa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 322)
    (fun v ↦ evenKernel.profStage1 v 322) 322)

/-- At `β = 322π/3612`, the stored values `evNode322` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode322_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 322)
      (fun v ↦ evenKernel.profStage1 v 322) 322 evNode322 = true := by
  decide +kernel

/-- The packed values at the node `323`. -/
def evNode323 : ℕ := precomputed% 2280 0x705ccd36e5fcafca
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 323)
    (fun v ↦ evenKernel.profStage1 v 323) 323)

/-- At `β = 323π/3612`, the stored values `evNode323` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode323_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 323)
      (fun v ↦ evenKernel.profStage1 v 323) 323 evNode323 = true := by
  decide +kernel

/-- The packed values at the node `324`. -/
def evNode324 : ℕ := precomputed% 2280 0xce8f00d5a2c0f0bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 324)
    (fun v ↦ evenKernel.profStage1 v 324) 324)

/-- At `β = 324π/3612`, the stored values `evNode324` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode324_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 324)
      (fun v ↦ evenKernel.profStage1 v 324) 324 evNode324 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
