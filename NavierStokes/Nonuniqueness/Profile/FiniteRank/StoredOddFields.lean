/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Trig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddData0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddData1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddData2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddData3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredOddData4

/-!
# The stored odd finite-rank fields

The `25` odd finite-rank fields `φ_j` of the determinant route are least-squares solutions of the
linearized equation at the frozen candidate, computed by
`Computation/FiniteRank/finite-rank-fields.py` in boundary set four and stored in
`Computation/FiniteRank/Data/Odd` as integer numerators on one dyadic grid per array. The index `j`
follows the odd eigenvalues of the capture problem in decreasing order. `storedOddTables j` are the
packed tables of field `j` and `storedOddField j : OddCoefficients 300 150` is the field of their
values at scale `22`, the scale of the frozen candidate; its polar array is the overwrite of the
radial array, which the files do not store.

Every coefficient is its numerator divided by two to the exponent of its array. Every row passes
the kernel check `storedOddTables_rowBoundCheck`, which bounds the numerators by `2 ^ 38` in the
radial arrays and by `2 ^ 34` in the swirl and pressure arrays. The pressure arrays hold `-π` for
the pressure `π` in the sign of Assumption 1. Importing the tables establishes nothing about the
equation; certificates check the residuals.

Boundary set four has the parity of a smooth field at the origin in every radial family, which
the residuals need to be square integrable there. The grids are chosen so that
the rounding keeps the crude `δ` within a tenth of its budget: on the stored fields, in float64, the
crude bounds of the determinant route are `δ ≤ 5.5e-4` against `1/100` and `t_G ≤ 1069.5` against
`1200`, with `det (1 + Λ) ≈ -5.46e5`. The files take 12.95 MB for 25 × 3 arrays of `300 × 150`
numerators. `Computation/FiniteRank/field-data-modules.py --check` recomputes the digests and
numerator bounds of `Data/provenance.json` and checks that these data modules are the ones it
writes.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The packed tables of the stored odd fields. -/
def storedOddTables : Fin 25 → StoredTables 40 300 150 :=
  ![storedOddTables00, storedOddTables01, storedOddTables02, storedOddTables03, storedOddTables04,
    storedOddTables05, storedOddTables06, storedOddTables07, storedOddTables08, storedOddTables09,
    storedOddTables10, storedOddTables11, storedOddTables12, storedOddTables13, storedOddTables14,
    storedOddTables15, storedOddTables16, storedOddTables17, storedOddTables18, storedOddTables19,
    storedOddTables20, storedOddTables21, storedOddTables22, storedOddTables23, storedOddTables24]

/-- Every row of the stored odd fields passes the numerator bound check. -/
theorem storedOddTables_rowBoundCheck (j : Fin 25) (m : Fin 300) :
    (storedOddTables j).rowBoundCheck 39 35 35 m = true := by
  fin_cases j
  exacts [storedOddTables00_rowBoundCheck m, storedOddTables01_rowBoundCheck m,
    storedOddTables02_rowBoundCheck m, storedOddTables03_rowBoundCheck m,
    storedOddTables04_rowBoundCheck m, storedOddTables05_rowBoundCheck m,
    storedOddTables06_rowBoundCheck m, storedOddTables07_rowBoundCheck m,
    storedOddTables08_rowBoundCheck m, storedOddTables09_rowBoundCheck m,
    storedOddTables10_rowBoundCheck m, storedOddTables11_rowBoundCheck m,
    storedOddTables12_rowBoundCheck m, storedOddTables13_rowBoundCheck m,
    storedOddTables14_rowBoundCheck m, storedOddTables15_rowBoundCheck m,
    storedOddTables16_rowBoundCheck m, storedOddTables17_rowBoundCheck m,
    storedOddTables18_rowBoundCheck m, storedOddTables19_rowBoundCheck m,
    storedOddTables20_rowBoundCheck m, storedOddTables21_rowBoundCheck m,
    storedOddTables22_rowBoundCheck m, storedOddTables23_rowBoundCheck m,
    storedOddTables24_rowBoundCheck m]

/-- The stored odd field `j`, in boundary set four at scale `22`. -/
def storedOddField (j : Fin 25) : OddCoefficients 300 150 :=
  OddCoefficients.ofRational 22 (storedOddTables j).radialValue (storedOddTables j).swirlValue
    (storedOddTables j).pressureValue

/-- The stored odd fields have scale `22`. -/
theorem storedOddField_scale (j : Fin 25) : (storedOddField j).scale = 22 := by
  simp [storedOddField, OddCoefficients.ofRational]

end NavierStokes.Nonuniqueness.FiniteRank
