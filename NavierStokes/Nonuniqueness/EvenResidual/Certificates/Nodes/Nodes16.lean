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
# The even residual pairings at the nodes 400 to 424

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

/-- The packed values at the node `400`. -/
def evNode400 : ℕ := precomputed% 2280 0x41951a354ae84949
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 400)
    (fun v ↦ evenKernel.profStage1 v 400) 400)

/-- At `β = 400π/3612`, the stored values `evNode400` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode400_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 400)
      (fun v ↦ evenKernel.profStage1 v 400) 400 evNode400 = true := by
  decide +kernel

/-- The packed values at the node `401`. -/
def evNode401 : ℕ := precomputed% 2280 0xff33d0c3a811ac93
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 401)
    (fun v ↦ evenKernel.profStage1 v 401) 401)

/-- At `β = 401π/3612`, the stored values `evNode401` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode401_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 401)
      (fun v ↦ evenKernel.profStage1 v 401) 401 evNode401 = true := by
  decide +kernel

/-- The packed values at the node `402`. -/
def evNode402 : ℕ := precomputed% 2280 0xf010cca8b4fb7101
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 402)
    (fun v ↦ evenKernel.profStage1 v 402) 402)

/-- At `β = 402π/3612`, the stored values `evNode402` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode402_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 402)
      (fun v ↦ evenKernel.profStage1 v 402) 402 evNode402 = true := by
  decide +kernel

/-- The packed values at the node `403`. -/
def evNode403 : ℕ := precomputed% 2280 0xce3a45d721e8df30
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 403)
    (fun v ↦ evenKernel.profStage1 v 403) 403)

/-- At `β = 403π/3612`, the stored values `evNode403` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode403_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 403)
      (fun v ↦ evenKernel.profStage1 v 403) 403 evNode403 = true := by
  decide +kernel

/-- The packed values at the node `404`. -/
def evNode404 : ℕ := precomputed% 2280 0xb21fe925d6a9711d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 404)
    (fun v ↦ evenKernel.profStage1 v 404) 404)

/-- At `β = 404π/3612`, the stored values `evNode404` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode404_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 404)
      (fun v ↦ evenKernel.profStage1 v 404) 404 evNode404 = true := by
  decide +kernel

/-- The packed values at the node `405`. -/
def evNode405 : ℕ := precomputed% 2280 0x1fd8db8ba88e297a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 405)
    (fun v ↦ evenKernel.profStage1 v 405) 405)

/-- At `β = 405π/3612`, the stored values `evNode405` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode405_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 405)
      (fun v ↦ evenKernel.profStage1 v 405) 405 evNode405 = true := by
  decide +kernel

/-- The packed values at the node `406`. -/
def evNode406 : ℕ := precomputed% 2280 0x706e96bf5b74f2ae
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 406)
    (fun v ↦ evenKernel.profStage1 v 406) 406)

/-- At `β = 406π/3612`, the stored values `evNode406` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode406_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 406)
      (fun v ↦ evenKernel.profStage1 v 406) 406 evNode406 = true := by
  decide +kernel

/-- The packed values at the node `407`. -/
def evNode407 : ℕ := precomputed% 2280 0xb38c04052b29c4a3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 407)
    (fun v ↦ evenKernel.profStage1 v 407) 407)

/-- At `β = 407π/3612`, the stored values `evNode407` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode407_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 407)
      (fun v ↦ evenKernel.profStage1 v 407) 407 evNode407 = true := by
  decide +kernel

/-- The packed values at the node `408`. -/
def evNode408 : ℕ := precomputed% 2280 0x08b603f3569b879c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 408)
    (fun v ↦ evenKernel.profStage1 v 408) 408)

/-- At `β = 408π/3612`, the stored values `evNode408` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode408_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 408)
      (fun v ↦ evenKernel.profStage1 v 408) 408 evNode408 = true := by
  decide +kernel

/-- The packed values at the node `409`. -/
def evNode409 : ℕ := precomputed% 2280 0x4aea344122dafedd
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 409)
    (fun v ↦ evenKernel.profStage1 v 409) 409)

/-- At `β = 409π/3612`, the stored values `evNode409` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode409_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 409)
      (fun v ↦ evenKernel.profStage1 v 409) 409 evNode409 = true := by
  decide +kernel

/-- The packed values at the node `410`. -/
def evNode410 : ℕ := precomputed% 2280 0xda0e2c700e5bcd59
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 410)
    (fun v ↦ evenKernel.profStage1 v 410) 410)

/-- At `β = 410π/3612`, the stored values `evNode410` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode410_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 410)
      (fun v ↦ evenKernel.profStage1 v 410) 410 evNode410 = true := by
  decide +kernel

/-- The packed values at the node `411`. -/
def evNode411 : ℕ := precomputed% 2280 0xa73d03746ff94ce2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 411)
    (fun v ↦ evenKernel.profStage1 v 411) 411)

/-- At `β = 411π/3612`, the stored values `evNode411` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode411_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 411)
      (fun v ↦ evenKernel.profStage1 v 411) 411 evNode411 = true := by
  decide +kernel

/-- The packed values at the node `412`. -/
def evNode412 : ℕ := precomputed% 2280 0xa551378b4ef59cf0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 412)
    (fun v ↦ evenKernel.profStage1 v 412) 412)

/-- At `β = 412π/3612`, the stored values `evNode412` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode412_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 412)
      (fun v ↦ evenKernel.profStage1 v 412) 412 evNode412 = true := by
  decide +kernel

/-- The packed values at the node `413`. -/
def evNode413 : ℕ := precomputed% 2280 0xff3c9a0800741b12
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 413)
    (fun v ↦ evenKernel.profStage1 v 413) 413)

/-- At `β = 413π/3612`, the stored values `evNode413` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode413_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 413)
      (fun v ↦ evenKernel.profStage1 v 413) 413 evNode413 = true := by
  decide +kernel

/-- The packed values at the node `414`. -/
def evNode414 : ℕ := precomputed% 2280 0x8da4ebd9339a3109
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 414)
    (fun v ↦ evenKernel.profStage1 v 414) 414)

/-- At `β = 414π/3612`, the stored values `evNode414` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode414_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 414)
      (fun v ↦ evenKernel.profStage1 v 414) 414 evNode414 = true := by
  decide +kernel

/-- The packed values at the node `415`. -/
def evNode415 : ℕ := precomputed% 2280 0xee628ce5e079a332
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 415)
    (fun v ↦ evenKernel.profStage1 v 415) 415)

/-- At `β = 415π/3612`, the stored values `evNode415` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode415_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 415)
      (fun v ↦ evenKernel.profStage1 v 415) 415 evNode415 = true := by
  decide +kernel

/-- The packed values at the node `416`. -/
def evNode416 : ℕ := precomputed% 2280 0xbebf06d9c52b0655
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 416)
    (fun v ↦ evenKernel.profStage1 v 416) 416)

/-- At `β = 416π/3612`, the stored values `evNode416` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode416_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 416)
      (fun v ↦ evenKernel.profStage1 v 416) 416 evNode416 = true := by
  decide +kernel

/-- The packed values at the node `417`. -/
def evNode417 : ℕ := precomputed% 2280 0x51df0bf9295425ba
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 417)
    (fun v ↦ evenKernel.profStage1 v 417) 417)

/-- At `β = 417π/3612`, the stored values `evNode417` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode417_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 417)
      (fun v ↦ evenKernel.profStage1 v 417) 417 evNode417 = true := by
  decide +kernel

/-- The packed values at the node `418`. -/
def evNode418 : ℕ := precomputed% 2280 0x9b08bb30c0d3f271
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 418)
    (fun v ↦ evenKernel.profStage1 v 418) 418)

/-- At `β = 418π/3612`, the stored values `evNode418` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode418_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 418)
      (fun v ↦ evenKernel.profStage1 v 418) 418 evNode418 = true := by
  decide +kernel

/-- The packed values at the node `419`. -/
def evNode419 : ℕ := precomputed% 2280 0xb0c4cb0c11104642
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 419)
    (fun v ↦ evenKernel.profStage1 v 419) 419)

/-- At `β = 419π/3612`, the stored values `evNode419` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode419_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 419)
      (fun v ↦ evenKernel.profStage1 v 419) 419 evNode419 = true := by
  decide +kernel

/-- The packed values at the node `420`. -/
def evNode420 : ℕ := precomputed% 2280 0x2a583270f34be8e5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 420)
    (fun v ↦ evenKernel.profStage1 v 420) 420)

/-- At `β = 420π/3612`, the stored values `evNode420` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode420_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 420)
      (fun v ↦ evenKernel.profStage1 v 420) 420 evNode420 = true := by
  decide +kernel

/-- The packed values at the node `421`. -/
def evNode421 : ℕ := precomputed% 2280 0x3ce6d308363dc355
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 421)
    (fun v ↦ evenKernel.profStage1 v 421) 421)

/-- At `β = 421π/3612`, the stored values `evNode421` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode421_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 421)
      (fun v ↦ evenKernel.profStage1 v 421) 421 evNode421 = true := by
  decide +kernel

/-- The packed values at the node `422`. -/
def evNode422 : ℕ := precomputed% 2280 0xfb6f8eb2cc18e4fa
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 422)
    (fun v ↦ evenKernel.profStage1 v 422) 422)

/-- At `β = 422π/3612`, the stored values `evNode422` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode422_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 422)
      (fun v ↦ evenKernel.profStage1 v 422) 422 evNode422 = true := by
  decide +kernel

/-- The packed values at the node `423`. -/
def evNode423 : ℕ := precomputed% 2280 0x15117b16692b2ac3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 423)
    (fun v ↦ evenKernel.profStage1 v 423) 423)

/-- At `β = 423π/3612`, the stored values `evNode423` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode423_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 423)
      (fun v ↦ evenKernel.profStage1 v 423) 423 evNode423 = true := by
  decide +kernel

/-- The packed values at the node `424`. -/
def evNode424 : ℕ := precomputed% 2280 0x7751fd4f7300da50
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 424)
    (fun v ↦ evenKernel.profStage1 v 424) 424)

/-- At `β = 424π/3612`, the stored values `evNode424` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode424_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 424)
      (fun v ↦ evenKernel.profStage1 v 424) 424 evNode424 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
