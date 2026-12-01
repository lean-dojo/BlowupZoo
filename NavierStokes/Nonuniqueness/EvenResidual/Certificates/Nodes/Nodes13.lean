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
# The even residual pairings at the nodes 325 to 349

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

/-- The packed values at the node `325`. -/
def evNode325 : ℕ := precomputed% 2280 0x7139c7684e1f2c7f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 325)
    (fun v ↦ evenKernel.profStage1 v 325) 325)

/-- At `β = 325π/3612`, the stored values `evNode325` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode325_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 325)
      (fun v ↦ evenKernel.profStage1 v 325) 325 evNode325 = true := by
  decide +kernel

/-- The packed values at the node `326`. -/
def evNode326 : ℕ := precomputed% 2280 0xbc0509da87b61087
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 326)
    (fun v ↦ evenKernel.profStage1 v 326) 326)

/-- At `β = 326π/3612`, the stored values `evNode326` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode326_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 326)
      (fun v ↦ evenKernel.profStage1 v 326) 326 evNode326 = true := by
  decide +kernel

/-- The packed values at the node `327`. -/
def evNode327 : ℕ := precomputed% 2280 0xbd348e21ebf3a118
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 327)
    (fun v ↦ evenKernel.profStage1 v 327) 327)

/-- At `β = 327π/3612`, the stored values `evNode327` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode327_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 327)
      (fun v ↦ evenKernel.profStage1 v 327) 327 evNode327 = true := by
  decide +kernel

/-- The packed values at the node `328`. -/
def evNode328 : ℕ := precomputed% 2280 0x640ada1b412108c7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 328)
    (fun v ↦ evenKernel.profStage1 v 328) 328)

/-- At `β = 328π/3612`, the stored values `evNode328` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode328_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 328)
      (fun v ↦ evenKernel.profStage1 v 328) 328 evNode328 = true := by
  decide +kernel

/-- The packed values at the node `329`. -/
def evNode329 : ℕ := precomputed% 2280 0x9674348fb76e1040
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 329)
    (fun v ↦ evenKernel.profStage1 v 329) 329)

/-- At `β = 329π/3612`, the stored values `evNode329` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode329_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 329)
      (fun v ↦ evenKernel.profStage1 v 329) 329 evNode329 = true := by
  decide +kernel

/-- The packed values at the node `330`. -/
def evNode330 : ℕ := precomputed% 2280 0xc3205eec74b1ee65
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 330)
    (fun v ↦ evenKernel.profStage1 v 330) 330)

/-- At `β = 330π/3612`, the stored values `evNode330` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode330_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 330)
      (fun v ↦ evenKernel.profStage1 v 330) 330 evNode330 = true := by
  decide +kernel

/-- The packed values at the node `331`. -/
def evNode331 : ℕ := precomputed% 2280 0x3317ac63ec4ddaaa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 331)
    (fun v ↦ evenKernel.profStage1 v 331) 331)

/-- At `β = 331π/3612`, the stored values `evNode331` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode331_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 331)
      (fun v ↦ evenKernel.profStage1 v 331) 331 evNode331 = true := by
  decide +kernel

/-- The packed values at the node `332`. -/
def evNode332 : ℕ := precomputed% 2280 0x53b468bc319248ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 332)
    (fun v ↦ evenKernel.profStage1 v 332) 332)

/-- At `β = 332π/3612`, the stored values `evNode332` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode332_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 332)
      (fun v ↦ evenKernel.profStage1 v 332) 332 evNode332 = true := by
  decide +kernel

/-- The packed values at the node `333`. -/
def evNode333 : ℕ := precomputed% 2280 0x0520b6e393f92b41
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 333)
    (fun v ↦ evenKernel.profStage1 v 333) 333)

/-- At `β = 333π/3612`, the stored values `evNode333` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode333_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 333)
      (fun v ↦ evenKernel.profStage1 v 333) 333 evNode333 = true := by
  decide +kernel

/-- The packed values at the node `334`. -/
def evNode334 : ℕ := precomputed% 2280 0xd417ac197d5cf6b9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 334)
    (fun v ↦ evenKernel.profStage1 v 334) 334)

/-- At `β = 334π/3612`, the stored values `evNode334` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode334_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 334)
      (fun v ↦ evenKernel.profStage1 v 334) 334 evNode334 = true := by
  decide +kernel

/-- The packed values at the node `335`. -/
def evNode335 : ℕ := precomputed% 2280 0x624bf02fc205bca3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 335)
    (fun v ↦ evenKernel.profStage1 v 335) 335)

/-- At `β = 335π/3612`, the stored values `evNode335` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode335_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 335)
      (fun v ↦ evenKernel.profStage1 v 335) 335 evNode335 = true := by
  decide +kernel

/-- The packed values at the node `336`. -/
def evNode336 : ℕ := precomputed% 2280 0x4602439debac26bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 336)
    (fun v ↦ evenKernel.profStage1 v 336) 336)

/-- At `β = 336π/3612`, the stored values `evNode336` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode336_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 336)
      (fun v ↦ evenKernel.profStage1 v 336) 336 evNode336 = true := by
  decide +kernel

/-- The packed values at the node `337`. -/
def evNode337 : ℕ := precomputed% 2280 0x4ffa84dcfa283b9c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 337)
    (fun v ↦ evenKernel.profStage1 v 337) 337)

/-- At `β = 337π/3612`, the stored values `evNode337` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode337_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 337)
      (fun v ↦ evenKernel.profStage1 v 337) 337 evNode337 = true := by
  decide +kernel

/-- The packed values at the node `338`. -/
def evNode338 : ℕ := precomputed% 2280 0x930f9a2bffc4cb5a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 338)
    (fun v ↦ evenKernel.profStage1 v 338) 338)

/-- At `β = 338π/3612`, the stored values `evNode338` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode338_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 338)
      (fun v ↦ evenKernel.profStage1 v 338) 338 evNode338 = true := by
  decide +kernel

/-- The packed values at the node `339`. -/
def evNode339 : ℕ := precomputed% 2280 0x25bdaa25c1cfea12
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 339)
    (fun v ↦ evenKernel.profStage1 v 339) 339)

/-- At `β = 339π/3612`, the stored values `evNode339` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode339_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 339)
      (fun v ↦ evenKernel.profStage1 v 339) 339 evNode339 = true := by
  decide +kernel

/-- The packed values at the node `340`. -/
def evNode340 : ℕ := precomputed% 2280 0x909e875ff0f2bfc8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 340)
    (fun v ↦ evenKernel.profStage1 v 340) 340)

/-- At `β = 340π/3612`, the stored values `evNode340` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode340_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 340)
      (fun v ↦ evenKernel.profStage1 v 340) 340 evNode340 = true := by
  decide +kernel

/-- The packed values at the node `341`. -/
def evNode341 : ℕ := precomputed% 2280 0xed2698c73af7b4cb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 341)
    (fun v ↦ evenKernel.profStage1 v 341) 341)

/-- At `β = 341π/3612`, the stored values `evNode341` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode341_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 341)
      (fun v ↦ evenKernel.profStage1 v 341) 341 evNode341 = true := by
  decide +kernel

/-- The packed values at the node `342`. -/
def evNode342 : ℕ := precomputed% 2280 0x75930015dc4fe4b3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 342)
    (fun v ↦ evenKernel.profStage1 v 342) 342)

/-- At `β = 342π/3612`, the stored values `evNode342` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode342_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 342)
      (fun v ↦ evenKernel.profStage1 v 342) 342 evNode342 = true := by
  decide +kernel

/-- The packed values at the node `343`. -/
def evNode343 : ℕ := precomputed% 2280 0xb0caca3fec1d6337
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 343)
    (fun v ↦ evenKernel.profStage1 v 343) 343)

/-- At `β = 343π/3612`, the stored values `evNode343` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode343_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 343)
      (fun v ↦ evenKernel.profStage1 v 343) 343 evNode343 = true := by
  decide +kernel

/-- The packed values at the node `344`. -/
def evNode344 : ℕ := precomputed% 2280 0x62fdf52c0c0a1758
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 344)
    (fun v ↦ evenKernel.profStage1 v 344) 344)

/-- At `β = 344π/3612`, the stored values `evNode344` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode344_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 344)
      (fun v ↦ evenKernel.profStage1 v 344) 344 evNode344 = true := by
  decide +kernel

/-- The packed values at the node `345`. -/
def evNode345 : ℕ := precomputed% 2280 0xf5976dfb4078321f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 345)
    (fun v ↦ evenKernel.profStage1 v 345) 345)

/-- At `β = 345π/3612`, the stored values `evNode345` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode345_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 345)
      (fun v ↦ evenKernel.profStage1 v 345) 345 evNode345 = true := by
  decide +kernel

/-- The packed values at the node `346`. -/
def evNode346 : ℕ := precomputed% 2280 0x01ec9e080e3db09d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 346)
    (fun v ↦ evenKernel.profStage1 v 346) 346)

/-- At `β = 346π/3612`, the stored values `evNode346` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode346_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 346)
      (fun v ↦ evenKernel.profStage1 v 346) 346 evNode346 = true := by
  decide +kernel

/-- The packed values at the node `347`. -/
def evNode347 : ℕ := precomputed% 2280 0x79cafb82e9815e13
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 347)
    (fun v ↦ evenKernel.profStage1 v 347) 347)

/-- At `β = 347π/3612`, the stored values `evNode347` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode347_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 347)
      (fun v ↦ evenKernel.profStage1 v 347) 347 evNode347 = true := by
  decide +kernel

/-- The packed values at the node `348`. -/
def evNode348 : ℕ := precomputed% 2280 0x482caa9693316561
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 348)
    (fun v ↦ evenKernel.profStage1 v 348) 348)

/-- At `β = 348π/3612`, the stored values `evNode348` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode348_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 348)
      (fun v ↦ evenKernel.profStage1 v 348) 348 evNode348 = true := by
  decide +kernel

/-- The packed values at the node `349`. -/
def evNode349 : ℕ := precomputed% 2280 0x0064b7fa5b91013a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 349)
    (fun v ↦ evenKernel.profStage1 v 349) 349)

/-- At `β = 349π/3612`, the stored values `evNode349` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode349_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 349)
      (fun v ↦ evenKernel.profStage1 v 349) 349 evNode349 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
