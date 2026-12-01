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
# The even residual pairings at the nodes 1800 to 1806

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

/-- The packed values at the node `1800`. -/
def evNode1800 : ℕ := precomputed% 2280 0xc779e0cda6878c64
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1800)
    (fun v ↦ evenKernel.profStage1 v 1800) 1800)

/-- At `β = 1800π/3612`, the stored values `evNode1800` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1800_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1800)
      (fun v ↦ evenKernel.profStage1 v 1800) 1800 evNode1800 = true := by
  decide +kernel

/-- The packed values at the node `1801`. -/
def evNode1801 : ℕ := precomputed% 2280 0xab268e530d6f9227
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1801)
    (fun v ↦ evenKernel.profStage1 v 1801) 1801)

/-- At `β = 1801π/3612`, the stored values `evNode1801` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1801_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1801)
      (fun v ↦ evenKernel.profStage1 v 1801) 1801 evNode1801 = true := by
  decide +kernel

/-- The packed values at the node `1802`. -/
def evNode1802 : ℕ := precomputed% 2280 0xe9c68025525c491e
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1802)
    (fun v ↦ evenKernel.profStage1 v 1802) 1802)

/-- At `β = 1802π/3612`, the stored values `evNode1802` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1802_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1802)
      (fun v ↦ evenKernel.profStage1 v 1802) 1802 evNode1802 = true := by
  decide +kernel

/-- The packed values at the node `1803`. -/
def evNode1803 : ℕ := precomputed% 2280 0x1b22fda824f47d22
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1803)
    (fun v ↦ evenKernel.profStage1 v 1803) 1803)

/-- At `β = 1803π/3612`, the stored values `evNode1803` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1803_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1803)
      (fun v ↦ evenKernel.profStage1 v 1803) 1803 evNode1803 = true := by
  decide +kernel

/-- The packed values at the node `1804`. -/
def evNode1804 : ℕ := precomputed% 2280 0x0863555f0ab4d3a2
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1804)
    (fun v ↦ evenKernel.profStage1 v 1804) 1804)

/-- At `β = 1804π/3612`, the stored values `evNode1804` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1804_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1804)
      (fun v ↦ evenKernel.profStage1 v 1804) 1804 evNode1804 = true := by
  decide +kernel

/-- The packed values at the node `1805`. -/
def evNode1805 : ℕ := precomputed% 2280 0x18582b1ccc03a3ec
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1805)
    (fun v ↦ evenKernel.profStage1 v 1805) 1805)

/-- At `β = 1805π/3612`, the stored values `evNode1805` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1805_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1805)
      (fun v ↦ evenKernel.profStage1 v 1805) 1805 evNode1805 = true := by
  decide +kernel

/-- The packed values at the node `1806`. -/
def evNode1806 : ℕ := precomputed% 2280 0xfbf4a0480d7c7c5d
  nat_literal% (evNodePack evenRows (fun v ↦ evStage1 evenKernel v 1806)
    (fun v ↦ evenKernel.profStage1 v 1806) 1806)

/-- At `β = 1806π/3612`, the stored values `evNode1806` equal the packed even node values; the
coefficient bounds and the profile series and field guards, including the rounded residual rows,
hold. -/
theorem evNode1806_check :
    evNodeCheck evenRows (fun v ↦ evStage1 evenKernel v 1806)
      (fun v ↦ evenKernel.profStage1 v 1806) 1806 evNode1806 = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.EvenResidual
