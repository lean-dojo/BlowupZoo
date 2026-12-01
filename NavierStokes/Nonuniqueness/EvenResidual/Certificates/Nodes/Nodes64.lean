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
# The even residual pairings at the nodes 1600 to 1624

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

/-- The packed values at the node `1600`. -/
def evNode1600 : ℕ := precomputed% 2280 0x53c5b0ba7ee9ae6e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1600)
    (fun v ↦ evenKernel.profStage1 v 1600) 1600)

/-- At `β = 1600π/3612`, the stored values `evNode1600` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1600_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1600)
      (fun v ↦ evenKernel.profStage1 v 1600) 1600 evNode1600 = true := by
  decide +kernel

/-- The packed values at the node `1601`. -/
def evNode1601 : ℕ := precomputed% 2280 0x26279f10a7a924bf
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1601)
    (fun v ↦ evenKernel.profStage1 v 1601) 1601)

/-- At `β = 1601π/3612`, the stored values `evNode1601` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1601_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1601)
      (fun v ↦ evenKernel.profStage1 v 1601) 1601 evNode1601 = true := by
  decide +kernel

/-- The packed values at the node `1602`. -/
def evNode1602 : ℕ := precomputed% 2280 0x9b6bfdff0934e4f5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1602)
    (fun v ↦ evenKernel.profStage1 v 1602) 1602)

/-- At `β = 1602π/3612`, the stored values `evNode1602` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1602_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1602)
      (fun v ↦ evenKernel.profStage1 v 1602) 1602 evNode1602 = true := by
  decide +kernel

/-- The packed values at the node `1603`. -/
def evNode1603 : ℕ := precomputed% 2280 0xd63e972622ec1dc0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1603)
    (fun v ↦ evenKernel.profStage1 v 1603) 1603)

/-- At `β = 1603π/3612`, the stored values `evNode1603` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1603_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1603)
      (fun v ↦ evenKernel.profStage1 v 1603) 1603 evNode1603 = true := by
  decide +kernel

/-- The packed values at the node `1604`. -/
def evNode1604 : ℕ := precomputed% 2280 0x08a03dba5c5d619d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1604)
    (fun v ↦ evenKernel.profStage1 v 1604) 1604)

/-- At `β = 1604π/3612`, the stored values `evNode1604` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1604_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1604)
      (fun v ↦ evenKernel.profStage1 v 1604) 1604 evNode1604 = true := by
  decide +kernel

/-- The packed values at the node `1605`. -/
def evNode1605 : ℕ := precomputed% 2280 0xbc7e4987686b2c77
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1605)
    (fun v ↦ evenKernel.profStage1 v 1605) 1605)

/-- At `β = 1605π/3612`, the stored values `evNode1605` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1605_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1605)
      (fun v ↦ evenKernel.profStage1 v 1605) 1605 evNode1605 = true := by
  decide +kernel

/-- The packed values at the node `1606`. -/
def evNode1606 : ℕ := precomputed% 2280 0x854168bf40a4950e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1606)
    (fun v ↦ evenKernel.profStage1 v 1606) 1606)

/-- At `β = 1606π/3612`, the stored values `evNode1606` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1606_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1606)
      (fun v ↦ evenKernel.profStage1 v 1606) 1606 evNode1606 = true := by
  decide +kernel

/-- The packed values at the node `1607`. -/
def evNode1607 : ℕ := precomputed% 2280 0x3d610357f69e7288
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1607)
    (fun v ↦ evenKernel.profStage1 v 1607) 1607)

/-- At `β = 1607π/3612`, the stored values `evNode1607` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1607_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1607)
      (fun v ↦ evenKernel.profStage1 v 1607) 1607 evNode1607 = true := by
  decide +kernel

/-- The packed values at the node `1608`. -/
def evNode1608 : ℕ := precomputed% 2280 0x135048c6084f663f
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1608)
    (fun v ↦ evenKernel.profStage1 v 1608) 1608)

/-- At `β = 1608π/3612`, the stored values `evNode1608` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1608_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1608)
      (fun v ↦ evenKernel.profStage1 v 1608) 1608 evNode1608 = true := by
  decide +kernel

/-- The packed values at the node `1609`. -/
def evNode1609 : ℕ := precomputed% 2280 0x364ebea2ac2da8ab
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1609)
    (fun v ↦ evenKernel.profStage1 v 1609) 1609)

/-- At `β = 1609π/3612`, the stored values `evNode1609` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1609_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1609)
      (fun v ↦ evenKernel.profStage1 v 1609) 1609 evNode1609 = true := by
  decide +kernel

/-- The packed values at the node `1610`. -/
def evNode1610 : ℕ := precomputed% 2280 0xe01d4dd9c44fb34c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1610)
    (fun v ↦ evenKernel.profStage1 v 1610) 1610)

/-- At `β = 1610π/3612`, the stored values `evNode1610` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1610_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1610)
      (fun v ↦ evenKernel.profStage1 v 1610) 1610 evNode1610 = true := by
  decide +kernel

/-- The packed values at the node `1611`. -/
def evNode1611 : ℕ := precomputed% 2280 0x085471f97bf7514c
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1611)
    (fun v ↦ evenKernel.profStage1 v 1611) 1611)

/-- At `β = 1611π/3612`, the stored values `evNode1611` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1611_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1611)
      (fun v ↦ evenKernel.profStage1 v 1611) 1611 evNode1611 = true := by
  decide +kernel

/-- The packed values at the node `1612`. -/
def evNode1612 : ℕ := precomputed% 2280 0x8d0ba04b3ce2a6e7
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1612)
    (fun v ↦ evenKernel.profStage1 v 1612) 1612)

/-- At `β = 1612π/3612`, the stored values `evNode1612` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1612_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1612)
      (fun v ↦ evenKernel.profStage1 v 1612) 1612 evNode1612 = true := by
  decide +kernel

/-- The packed values at the node `1613`. -/
def evNode1613 : ℕ := precomputed% 2280 0xe20a8276ee56b822
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1613)
    (fun v ↦ evenKernel.profStage1 v 1613) 1613)

/-- At `β = 1613π/3612`, the stored values `evNode1613` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1613_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1613)
      (fun v ↦ evenKernel.profStage1 v 1613) 1613 evNode1613 = true := by
  decide +kernel

/-- The packed values at the node `1614`. -/
def evNode1614 : ℕ := precomputed% 2280 0x6a9f0d2013cfa882
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1614)
    (fun v ↦ evenKernel.profStage1 v 1614) 1614)

/-- At `β = 1614π/3612`, the stored values `evNode1614` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1614_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1614)
      (fun v ↦ evenKernel.profStage1 v 1614) 1614 evNode1614 = true := by
  decide +kernel

/-- The packed values at the node `1615`. -/
def evNode1615 : ℕ := precomputed% 2280 0x86018dc425e5cf14
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1615)
    (fun v ↦ evenKernel.profStage1 v 1615) 1615)

/-- At `β = 1615π/3612`, the stored values `evNode1615` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1615_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1615)
      (fun v ↦ evenKernel.profStage1 v 1615) 1615 evNode1615 = true := by
  decide +kernel

/-- The packed values at the node `1616`. -/
def evNode1616 : ℕ := precomputed% 2280 0xe0b8320edc11a2eb
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1616)
    (fun v ↦ evenKernel.profStage1 v 1616) 1616)

/-- At `β = 1616π/3612`, the stored values `evNode1616` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1616_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1616)
      (fun v ↦ evenKernel.profStage1 v 1616) 1616 evNode1616 = true := by
  decide +kernel

/-- The packed values at the node `1617`. -/
def evNode1617 : ℕ := precomputed% 2280 0x9af77c8d44af3df0
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1617)
    (fun v ↦ evenKernel.profStage1 v 1617) 1617)

/-- At `β = 1617π/3612`, the stored values `evNode1617` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1617_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1617)
      (fun v ↦ evenKernel.profStage1 v 1617) 1617 evNode1617 = true := by
  decide +kernel

/-- The packed values at the node `1618`. -/
def evNode1618 : ℕ := precomputed% 2280 0xa7bd97bfcb96ce76
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1618)
    (fun v ↦ evenKernel.profStage1 v 1618) 1618)

/-- At `β = 1618π/3612`, the stored values `evNode1618` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1618_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1618)
      (fun v ↦ evenKernel.profStage1 v 1618) 1618 evNode1618 = true := by
  decide +kernel

/-- The packed values at the node `1619`. -/
def evNode1619 : ℕ := precomputed% 2280 0xd353fc79b04a25ce
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1619)
    (fun v ↦ evenKernel.profStage1 v 1619) 1619)

/-- At `β = 1619π/3612`, the stored values `evNode1619` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1619_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1619)
      (fun v ↦ evenKernel.profStage1 v 1619) 1619 evNode1619 = true := by
  decide +kernel

/-- The packed values at the node `1620`. -/
def evNode1620 : ℕ := precomputed% 2280 0xb8918b64b11cc4c5
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1620)
    (fun v ↦ evenKernel.profStage1 v 1620) 1620)

/-- At `β = 1620π/3612`, the stored values `evNode1620` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1620_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1620)
      (fun v ↦ evenKernel.profStage1 v 1620) 1620 evNode1620 = true := by
  decide +kernel

/-- The packed values at the node `1621`. -/
def evNode1621 : ℕ := precomputed% 2280 0x70d899797e64be09
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1621)
    (fun v ↦ evenKernel.profStage1 v 1621) 1621)

/-- At `β = 1621π/3612`, the stored values `evNode1621` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1621_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1621)
      (fun v ↦ evenKernel.profStage1 v 1621) 1621 evNode1621 = true := by
  decide +kernel

/-- The packed values at the node `1622`. -/
def evNode1622 : ℕ := precomputed% 2280 0x862165d4e0baf40a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1622)
    (fun v ↦ evenKernel.profStage1 v 1622) 1622)

/-- At `β = 1622π/3612`, the stored values `evNode1622` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1622_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1622)
      (fun v ↦ evenKernel.profStage1 v 1622) 1622 evNode1622 = true := by
  decide +kernel

/-- The packed values at the node `1623`. -/
def evNode1623 : ℕ := precomputed% 2280 0xca8854dd8c20eae3
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1623)
    (fun v ↦ evenKernel.profStage1 v 1623) 1623)

/-- At `β = 1623π/3612`, the stored values `evNode1623` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1623_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1623)
      (fun v ↦ evenKernel.profStage1 v 1623) 1623 evNode1623 = true := by
  decide +kernel

/-- The packed values at the node `1624`. -/
def evNode1624 : ℕ := precomputed% 2280 0xb2d0d7f1f6783b4a
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1624)
    (fun v ↦ evenKernel.profStage1 v 1624) 1624)

/-- At `β = 1624π/3612`, the stored values `evNode1624` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1624_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1624)
      (fun v ↦ evenKernel.profStage1 v 1624) 1624 evNode1624 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
