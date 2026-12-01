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
# The even residual pairings at the nodes 375 to 399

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

/-- The packed values at the node `375`. -/
def evNode375 : ℕ := precomputed% 2280 0x8ab3eed8698c3bb8
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 375)
    (fun v ↦ evenKernel.profStage1 v 375) 375)

/-- At `β = 375π/3612`, the stored values `evNode375` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode375_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 375)
      (fun v ↦ evenKernel.profStage1 v 375) 375 evNode375 = true := by
  decide +kernel

/-- The packed values at the node `376`. -/
def evNode376 : ℕ := precomputed% 2280 0xd7ba7deb8d288297
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 376)
    (fun v ↦ evenKernel.profStage1 v 376) 376)

/-- At `β = 376π/3612`, the stored values `evNode376` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode376_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 376)
      (fun v ↦ evenKernel.profStage1 v 376) 376 evNode376 = true := by
  decide +kernel

/-- The packed values at the node `377`. -/
def evNode377 : ℕ := precomputed% 2280 0x96b890f90c7e41a6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 377)
    (fun v ↦ evenKernel.profStage1 v 377) 377)

/-- At `β = 377π/3612`, the stored values `evNode377` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode377_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 377)
      (fun v ↦ evenKernel.profStage1 v 377) 377 evNode377 = true := by
  decide +kernel

/-- The packed values at the node `378`. -/
def evNode378 : ℕ := precomputed% 2280 0x67de9e0a1be89d5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 378)
    (fun v ↦ evenKernel.profStage1 v 378) 378)

/-- At `β = 378π/3612`, the stored values `evNode378` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode378_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 378)
      (fun v ↦ evenKernel.profStage1 v 378) 378 evNode378 = true := by
  decide +kernel

/-- The packed values at the node `379`. -/
def evNode379 : ℕ := precomputed% 2280 0xba5fabd595fc6429
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 379)
    (fun v ↦ evenKernel.profStage1 v 379) 379)

/-- At `β = 379π/3612`, the stored values `evNode379` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode379_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 379)
      (fun v ↦ evenKernel.profStage1 v 379) 379 evNode379 = true := by
  decide +kernel

/-- The packed values at the node `380`. -/
def evNode380 : ℕ := precomputed% 2280 0x58d4ee5e85175694
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 380)
    (fun v ↦ evenKernel.profStage1 v 380) 380)

/-- At `β = 380π/3612`, the stored values `evNode380` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode380_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 380)
      (fun v ↦ evenKernel.profStage1 v 380) 380 evNode380 = true := by
  decide +kernel

/-- The packed values at the node `381`. -/
def evNode381 : ℕ := precomputed% 2280 0x20885fda75fde1f2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 381)
    (fun v ↦ evenKernel.profStage1 v 381) 381)

/-- At `β = 381π/3612`, the stored values `evNode381` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode381_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 381)
      (fun v ↦ evenKernel.profStage1 v 381) 381 evNode381 = true := by
  decide +kernel

/-- The packed values at the node `382`. -/
def evNode382 : ℕ := precomputed% 2280 0xa7f43fd3c14b0d58
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 382)
    (fun v ↦ evenKernel.profStage1 v 382) 382)

/-- At `β = 382π/3612`, the stored values `evNode382` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode382_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 382)
      (fun v ↦ evenKernel.profStage1 v 382) 382 evNode382 = true := by
  decide +kernel

/-- The packed values at the node `383`. -/
def evNode383 : ℕ := precomputed% 2280 0x51f6f1646d0a0c66
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 383)
    (fun v ↦ evenKernel.profStage1 v 383) 383)

/-- At `β = 383π/3612`, the stored values `evNode383` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode383_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 383)
      (fun v ↦ evenKernel.profStage1 v 383) 383 evNode383 = true := by
  decide +kernel

/-- The packed values at the node `384`. -/
def evNode384 : ℕ := precomputed% 2280 0x42975c03b0c5bc2b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 384)
    (fun v ↦ evenKernel.profStage1 v 384) 384)

/-- At `β = 384π/3612`, the stored values `evNode384` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode384_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 384)
      (fun v ↦ evenKernel.profStage1 v 384) 384 evNode384 = true := by
  decide +kernel

/-- The packed values at the node `385`. -/
def evNode385 : ℕ := precomputed% 2280 0x7269d3535f89eb41
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 385)
    (fun v ↦ evenKernel.profStage1 v 385) 385)

/-- At `β = 385π/3612`, the stored values `evNode385` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode385_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 385)
      (fun v ↦ evenKernel.profStage1 v 385) 385 evNode385 = true := by
  decide +kernel

/-- The packed values at the node `386`. -/
def evNode386 : ℕ := precomputed% 2280 0xca4d69f24acc5d21
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 386)
    (fun v ↦ evenKernel.profStage1 v 386) 386)

/-- At `β = 386π/3612`, the stored values `evNode386` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode386_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 386)
      (fun v ↦ evenKernel.profStage1 v 386) 386 evNode386 = true := by
  decide +kernel

/-- The packed values at the node `387`. -/
def evNode387 : ℕ := precomputed% 2280 0x77c9fae2d414a030
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 387)
    (fun v ↦ evenKernel.profStage1 v 387) 387)

/-- At `β = 387π/3612`, the stored values `evNode387` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode387_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 387)
      (fun v ↦ evenKernel.profStage1 v 387) 387 evNode387 = true := by
  decide +kernel

/-- The packed values at the node `388`. -/
def evNode388 : ℕ := precomputed% 2280 0x45554332d055b289
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 388)
    (fun v ↦ evenKernel.profStage1 v 388) 388)

/-- At `β = 388π/3612`, the stored values `evNode388` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode388_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 388)
      (fun v ↦ evenKernel.profStage1 v 388) 388 evNode388 = true := by
  decide +kernel

/-- The packed values at the node `389`. -/
def evNode389 : ℕ := precomputed% 2280 0xbf1227a5eff2a6a4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 389)
    (fun v ↦ evenKernel.profStage1 v 389) 389)

/-- At `β = 389π/3612`, the stored values `evNode389` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode389_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 389)
      (fun v ↦ evenKernel.profStage1 v 389) 389 evNode389 = true := by
  decide +kernel

/-- The packed values at the node `390`. -/
def evNode390 : ℕ := precomputed% 2280 0x08a388998d115d60
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 390)
    (fun v ↦ evenKernel.profStage1 v 390) 390)

/-- At `β = 390π/3612`, the stored values `evNode390` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode390_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 390)
      (fun v ↦ evenKernel.profStage1 v 390) 390 evNode390 = true := by
  decide +kernel

/-- The packed values at the node `391`. -/
def evNode391 : ℕ := precomputed% 2280 0x8cc743a1d62fd804
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 391)
    (fun v ↦ evenKernel.profStage1 v 391) 391)

/-- At `β = 391π/3612`, the stored values `evNode391` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode391_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 391)
      (fun v ↦ evenKernel.profStage1 v 391) 391 evNode391 = true := by
  decide +kernel

/-- The packed values at the node `392`. -/
def evNode392 : ℕ := precomputed% 2280 0x3145e6acf604792c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 392)
    (fun v ↦ evenKernel.profStage1 v 392) 392)

/-- At `β = 392π/3612`, the stored values `evNode392` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode392_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 392)
      (fun v ↦ evenKernel.profStage1 v 392) 392 evNode392 = true := by
  decide +kernel

/-- The packed values at the node `393`. -/
def evNode393 : ℕ := precomputed% 2280 0x92df76cc3299ae61
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 393)
    (fun v ↦ evenKernel.profStage1 v 393) 393)

/-- At `β = 393π/3612`, the stored values `evNode393` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode393_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 393)
      (fun v ↦ evenKernel.profStage1 v 393) 393 evNode393 = true := by
  decide +kernel

/-- The packed values at the node `394`. -/
def evNode394 : ℕ := precomputed% 2280 0xbf24c996c96d5010
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 394)
    (fun v ↦ evenKernel.profStage1 v 394) 394)

/-- At `β = 394π/3612`, the stored values `evNode394` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode394_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 394)
      (fun v ↦ evenKernel.profStage1 v 394) 394 evNode394 = true := by
  decide +kernel

/-- The packed values at the node `395`. -/
def evNode395 : ℕ := precomputed% 2280 0x0c96b3ab3d90d0e4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 395)
    (fun v ↦ evenKernel.profStage1 v 395) 395)

/-- At `β = 395π/3612`, the stored values `evNode395` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode395_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 395)
      (fun v ↦ evenKernel.profStage1 v 395) 395 evNode395 = true := by
  decide +kernel

/-- The packed values at the node `396`. -/
def evNode396 : ℕ := precomputed% 2280 0x412132217f0cad6e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 396)
    (fun v ↦ evenKernel.profStage1 v 396) 396)

/-- At `β = 396π/3612`, the stored values `evNode396` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode396_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 396)
      (fun v ↦ evenKernel.profStage1 v 396) 396 evNode396 = true := by
  decide +kernel

/-- The packed values at the node `397`. -/
def evNode397 : ℕ := precomputed% 2280 0xa9a477372a339b49
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 397)
    (fun v ↦ evenKernel.profStage1 v 397) 397)

/-- At `β = 397π/3612`, the stored values `evNode397` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode397_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 397)
      (fun v ↦ evenKernel.profStage1 v 397) 397 evNode397 = true := by
  decide +kernel

/-- The packed values at the node `398`. -/
def evNode398 : ℕ := precomputed% 2280 0x97efe11c36fb84c2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 398)
    (fun v ↦ evenKernel.profStage1 v 398) 398)

/-- At `β = 398π/3612`, the stored values `evNode398` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode398_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 398)
      (fun v ↦ evenKernel.profStage1 v 398) 398 evNode398 = true := by
  decide +kernel

/-- The packed values at the node `399`. -/
def evNode399 : ℕ := precomputed% 2280 0xe0038bd2294775de
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 399)
    (fun v ↦ evenKernel.profStage1 v 399) 399)

/-- At `β = 399π/3612`, the stored values `evNode399` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode399_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 399)
      (fun v ↦ evenKernel.profStage1 v 399) 399 evNode399 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
