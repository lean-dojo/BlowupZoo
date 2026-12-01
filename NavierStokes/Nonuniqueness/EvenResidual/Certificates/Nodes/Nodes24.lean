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
# The even residual pairings at the nodes 600 to 624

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

/-- The packed values at the node `600`. -/
def evNode600 : ℕ := precomputed% 2280 0xd1d0670af7a32a8e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 600)
    (fun v ↦ evenKernel.profStage1 v 600) 600)

/-- At `β = 600π/3612`, the stored values `evNode600` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode600_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 600)
      (fun v ↦ evenKernel.profStage1 v 600) 600 evNode600 = true := by
  decide +kernel

/-- The packed values at the node `601`. -/
def evNode601 : ℕ := precomputed% 2280 0xe92e3760690acf3b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 601)
    (fun v ↦ evenKernel.profStage1 v 601) 601)

/-- At `β = 601π/3612`, the stored values `evNode601` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode601_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 601)
      (fun v ↦ evenKernel.profStage1 v 601) 601 evNode601 = true := by
  decide +kernel

/-- The packed values at the node `602`. -/
def evNode602 : ℕ := precomputed% 2280 0x5d2006e8b2f861ad
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 602)
    (fun v ↦ evenKernel.profStage1 v 602) 602)

/-- At `β = 602π/3612`, the stored values `evNode602` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode602_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 602)
      (fun v ↦ evenKernel.profStage1 v 602) 602 evNode602 = true := by
  decide +kernel

/-- The packed values at the node `603`. -/
def evNode603 : ℕ := precomputed% 2280 0xbe8a095f0ec57fd7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 603)
    (fun v ↦ evenKernel.profStage1 v 603) 603)

/-- At `β = 603π/3612`, the stored values `evNode603` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode603_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 603)
      (fun v ↦ evenKernel.profStage1 v 603) 603 evNode603 = true := by
  decide +kernel

/-- The packed values at the node `604`. -/
def evNode604 : ℕ := precomputed% 2280 0x2a7893ac0bbf0b1f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 604)
    (fun v ↦ evenKernel.profStage1 v 604) 604)

/-- At `β = 604π/3612`, the stored values `evNode604` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode604_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 604)
      (fun v ↦ evenKernel.profStage1 v 604) 604 evNode604 = true := by
  decide +kernel

/-- The packed values at the node `605`. -/
def evNode605 : ℕ := precomputed% 2280 0x7b37216836cedf4f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 605)
    (fun v ↦ evenKernel.profStage1 v 605) 605)

/-- At `β = 605π/3612`, the stored values `evNode605` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode605_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 605)
      (fun v ↦ evenKernel.profStage1 v 605) 605 evNode605 = true := by
  decide +kernel

/-- The packed values at the node `606`. -/
def evNode606 : ℕ := precomputed% 2280 0x91ecb10c80896730
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 606)
    (fun v ↦ evenKernel.profStage1 v 606) 606)

/-- At `β = 606π/3612`, the stored values `evNode606` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode606_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 606)
      (fun v ↦ evenKernel.profStage1 v 606) 606 evNode606 = true := by
  decide +kernel

/-- The packed values at the node `607`. -/
def evNode607 : ℕ := precomputed% 2280 0xb2db9e8284254ac9
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 607)
    (fun v ↦ evenKernel.profStage1 v 607) 607)

/-- At `β = 607π/3612`, the stored values `evNode607` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode607_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 607)
      (fun v ↦ evenKernel.profStage1 v 607) 607 evNode607 = true := by
  decide +kernel

/-- The packed values at the node `608`. -/
def evNode608 : ℕ := precomputed% 2280 0x3ab6ed49b331070b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 608)
    (fun v ↦ evenKernel.profStage1 v 608) 608)

/-- At `β = 608π/3612`, the stored values `evNode608` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode608_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 608)
      (fun v ↦ evenKernel.profStage1 v 608) 608 evNode608 = true := by
  decide +kernel

/-- The packed values at the node `609`. -/
def evNode609 : ℕ := precomputed% 2280 0x5b149e11e1d3ee24
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 609)
    (fun v ↦ evenKernel.profStage1 v 609) 609)

/-- At `β = 609π/3612`, the stored values `evNode609` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode609_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 609)
      (fun v ↦ evenKernel.profStage1 v 609) 609 evNode609 = true := by
  decide +kernel

/-- The packed values at the node `610`. -/
def evNode610 : ℕ := precomputed% 2280 0x3643173299cee912
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 610)
    (fun v ↦ evenKernel.profStage1 v 610) 610)

/-- At `β = 610π/3612`, the stored values `evNode610` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode610_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 610)
      (fun v ↦ evenKernel.profStage1 v 610) 610 evNode610 = true := by
  decide +kernel

/-- The packed values at the node `611`. -/
def evNode611 : ℕ := precomputed% 2280 0x7f5b30935543cae6
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 611)
    (fun v ↦ evenKernel.profStage1 v 611) 611)

/-- At `β = 611π/3612`, the stored values `evNode611` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode611_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 611)
      (fun v ↦ evenKernel.profStage1 v 611) 611 evNode611 = true := by
  decide +kernel

/-- The packed values at the node `612`. -/
def evNode612 : ℕ := precomputed% 2280 0x01011b6ed33d94a0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 612)
    (fun v ↦ evenKernel.profStage1 v 612) 612)

/-- At `β = 612π/3612`, the stored values `evNode612` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode612_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 612)
      (fun v ↦ evenKernel.profStage1 v 612) 612 evNode612 = true := by
  decide +kernel

/-- The packed values at the node `613`. -/
def evNode613 : ℕ := precomputed% 2280 0x93c0c959c403f70c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 613)
    (fun v ↦ evenKernel.profStage1 v 613) 613)

/-- At `β = 613π/3612`, the stored values `evNode613` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode613_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 613)
      (fun v ↦ evenKernel.profStage1 v 613) 613 evNode613 = true := by
  decide +kernel

/-- The packed values at the node `614`. -/
def evNode614 : ℕ := precomputed% 2280 0x964bee3ff64f295b
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 614)
    (fun v ↦ evenKernel.profStage1 v 614) 614)

/-- At `β = 614π/3612`, the stored values `evNode614` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode614_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 614)
      (fun v ↦ evenKernel.profStage1 v 614) 614 evNode614 = true := by
  decide +kernel

/-- The packed values at the node `615`. -/
def evNode615 : ℕ := precomputed% 2280 0x879298cbc2d97f26
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 615)
    (fun v ↦ evenKernel.profStage1 v 615) 615)

/-- At `β = 615π/3612`, the stored values `evNode615` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode615_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 615)
      (fun v ↦ evenKernel.profStage1 v 615) 615 evNode615 = true := by
  decide +kernel

/-- The packed values at the node `616`. -/
def evNode616 : ℕ := precomputed% 2280 0x2e7fa6b73c73c4a4
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 616)
    (fun v ↦ evenKernel.profStage1 v 616) 616)

/-- At `β = 616π/3612`, the stored values `evNode616` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode616_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 616)
      (fun v ↦ evenKernel.profStage1 v 616) 616 evNode616 = true := by
  decide +kernel

/-- The packed values at the node `617`. -/
def evNode617 : ℕ := precomputed% 2280 0x47b9b2a52de85460
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 617)
    (fun v ↦ evenKernel.profStage1 v 617) 617)

/-- At `β = 617π/3612`, the stored values `evNode617` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode617_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 617)
      (fun v ↦ evenKernel.profStage1 v 617) 617 evNode617 = true := by
  decide +kernel

/-- The packed values at the node `618`. -/
def evNode618 : ℕ := precomputed% 2280 0xd2f4f7769333ea09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 618)
    (fun v ↦ evenKernel.profStage1 v 618) 618)

/-- At `β = 618π/3612`, the stored values `evNode618` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode618_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 618)
      (fun v ↦ evenKernel.profStage1 v 618) 618 evNode618 = true := by
  decide +kernel

/-- The packed values at the node `619`. -/
def evNode619 : ℕ := precomputed% 2280 0x229bd04e961bc0ac
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 619)
    (fun v ↦ evenKernel.profStage1 v 619) 619)

/-- At `β = 619π/3612`, the stored values `evNode619` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode619_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 619)
      (fun v ↦ evenKernel.profStage1 v 619) 619 evNode619 = true := by
  decide +kernel

/-- The packed values at the node `620`. -/
def evNode620 : ℕ := precomputed% 2280 0x49429252ca2b08fc
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 620)
    (fun v ↦ evenKernel.profStage1 v 620) 620)

/-- At `β = 620π/3612`, the stored values `evNode620` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode620_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 620)
      (fun v ↦ evenKernel.profStage1 v 620) 620 evNode620 = true := by
  decide +kernel

/-- The packed values at the node `621`. -/
def evNode621 : ℕ := precomputed% 2280 0x61b5230289e01b7e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 621)
    (fun v ↦ evenKernel.profStage1 v 621) 621)

/-- At `β = 621π/3612`, the stored values `evNode621` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode621_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 621)
      (fun v ↦ evenKernel.profStage1 v 621) 621 evNode621 = true := by
  decide +kernel

/-- The packed values at the node `622`. -/
def evNode622 : ℕ := precomputed% 2280 0x4e01378bcc09943f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 622)
    (fun v ↦ evenKernel.profStage1 v 622) 622)

/-- At `β = 622π/3612`, the stored values `evNode622` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode622_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 622)
      (fun v ↦ evenKernel.profStage1 v 622) 622 evNode622 = true := by
  decide +kernel

/-- The packed values at the node `623`. -/
def evNode623 : ℕ := precomputed% 2280 0x3c9a6a35f1b95a6e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 623)
    (fun v ↦ evenKernel.profStage1 v 623) 623)

/-- At `β = 623π/3612`, the stored values `evNode623` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode623_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 623)
      (fun v ↦ evenKernel.profStage1 v 623) 623 evNode623 = true := by
  decide +kernel

/-- The packed values at the node `624`. -/
def evNode624 : ℕ := precomputed% 2280 0x2341f9ab1f6ce320
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 624)
    (fun v ↦ evenKernel.profStage1 v 624) 624)

/-- At `β = 624π/3612`, the stored values `evNode624` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode624_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 624)
      (fun v ↦ evenKernel.profStage1 v 624) 624 evNode624 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
