/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.RationalArrays
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredEvenData0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredEvenData1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredEvenData2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredEvenData3

/-!
# The stored even finite-rank fields

The `19` even finite-rank fields `φ_j` of the profile correction are least-squares solutions of the
linearized equation at the frozen candidate, computed by
`Computation/FiniteRank/finite-rank-fields.py` in boundary set three and stored in
`Computation/FiniteRank/Data/Even` as integer numerators on one dyadic grid per array. The index `j`
follows the even eigenvalues of the capture problem in decreasing order. `storedEvenTables j` are
the packed tables of field `j` and `storedEvenField j : DecayingCoefficients 300 150` is the field
of their values at scale `22`, the scale of the frozen candidate; its stored polar array is the
overwrite of the radial array, which the files do not store.

Every coefficient is its numerator divided by two to the exponent of its array
(`storedEvenField_radial`, `storedEvenField_swirl`, `storedEvenField_pressure`), and the kernel
bounds the numerators by `2 ^ 30` in the radial arrays and by `2 ^ 28` in the swirl and pressure
arrays. The pressure arrays hold `-π` for the pressure `π` in the sign of Assumption 1. Importing
the tables establishes nothing about the equation; certificates check the residuals.

The fields are solved around the frozen candidate for the right-hand sides `-√(4π) Q ψ̄_j` of the
eigenpairs used here; the solver of `Computation/Spectral` reproduces the published fields
`phi_even/` to 0.26 to 1.45 percent in `L²`. The grids are chosen so that the rounding keeps `K₇`,
the certified quantity it moves, within a tenth of its frozen budget: on the stored fields, in
float64, `K₇ = 2.79e-4` against `1/250`, while `A`, `I`, `G^U`, `G^U_∞` and `G^U_∇` sit at 95
percent of their targets in `Frozen`. `Computation/FiniteRank/field-data-modules.py --check`
recomputes the digests and numerator bounds of `Data/provenance.json` and checks that these data
modules are the ones it writes.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The packed tables of the stored even fields. -/
def storedEvenTables : Fin 19 → StoredTables 32 300 150 :=
  ![storedEvenTables00, storedEvenTables01, storedEvenTables02, storedEvenTables03,
    storedEvenTables04, storedEvenTables05, storedEvenTables06, storedEvenTables07,
    storedEvenTables08, storedEvenTables09, storedEvenTables10, storedEvenTables11,
    storedEvenTables12, storedEvenTables13, storedEvenTables14, storedEvenTables15,
    storedEvenTables16, storedEvenTables17, storedEvenTables18]

/-- Every row of the stored even fields passes the numerator bound check. -/
theorem storedEvenTables_rowBoundCheck (j : Fin 19) (m : Fin 300) :
    (storedEvenTables j).rowBoundCheck 31 29 29 m = true := by
  fin_cases j
  exacts [storedEvenTables00_rowBoundCheck m, storedEvenTables01_rowBoundCheck m,
    storedEvenTables02_rowBoundCheck m, storedEvenTables03_rowBoundCheck m,
    storedEvenTables04_rowBoundCheck m, storedEvenTables05_rowBoundCheck m,
    storedEvenTables06_rowBoundCheck m, storedEvenTables07_rowBoundCheck m,
    storedEvenTables08_rowBoundCheck m, storedEvenTables09_rowBoundCheck m,
    storedEvenTables10_rowBoundCheck m, storedEvenTables11_rowBoundCheck m,
    storedEvenTables12_rowBoundCheck m, storedEvenTables13_rowBoundCheck m,
    storedEvenTables14_rowBoundCheck m, storedEvenTables15_rowBoundCheck m,
    storedEvenTables16_rowBoundCheck m, storedEvenTables17_rowBoundCheck m,
    storedEvenTables18_rowBoundCheck m]

/-- The radial numerators of the stored even fields are at most `2 ^ 30` in absolute value. -/
theorem natAbs_storedEvenRadialNumerator_le (j : Fin 19) (m : Fin 300)
    (l : Fin 150) :
    ((storedEvenTables j).radialNumerator m l).natAbs ≤ 2 ^ 30 := by
  rw [← slotBias_succ 30]
  exact StoredTables.natAbs_radialNumerator_le (by norm_num) (storedEvenTables_rowBoundCheck j m) l

/-- The swirl numerators of the stored even fields are at most `2 ^ 28` in absolute value. -/
theorem natAbs_storedEvenSwirlNumerator_le (j : Fin 19) (m : Fin 300)
    (l : Fin 150) :
    ((storedEvenTables j).swirlNumerator m l).natAbs ≤ 2 ^ 28 := by
  rw [← slotBias_succ 28]
  exact StoredTables.natAbs_swirlNumerator_le (by norm_num) (storedEvenTables_rowBoundCheck j m) l

/-- The pressure numerators of the stored even fields are at most `2 ^ 28` in absolute value. -/
theorem natAbs_storedEvenPressureNumerator_le (j : Fin 19) (m : Fin 300)
    (l : Fin 150) :
    ((storedEvenTables j).pressureNumerator m l).natAbs ≤ 2 ^ 28 := by
  rw [← slotBias_succ 28]
  exact StoredTables.natAbs_pressureNumerator_le (by norm_num)
    (storedEvenTables_rowBoundCheck j m) l

/-- The stored even field `j`, in boundary set three at scale `22`. -/
def storedEvenField (j : Fin 19) : DecayingCoefficients 300 150 :=
  DecayingCoefficients.ofRational 22 (storedEvenTables j).radialValue
    (storedEvenTables j).swirlValue
    (storedEvenTables j).pressureValue

/-- The stored even fields have scale `22`. -/
theorem storedEvenField_scale (j : Fin 19) : (storedEvenField j).scale = 22 := by
  simp [storedEvenField, DecayingCoefficients.ofRational]

/-- The stored even fields have positive scale. -/
theorem storedEvenField_scale_pos (j : Fin 19) : 0 < (storedEvenField j).scale := by
  rw [storedEvenField_scale]
  norm_num

/-- Every radial coefficient of a stored even field is its numerator on the grid of its array. -/
theorem storedEvenField_radial (j : Fin 19) (m : Fin 300) (l : Fin 150) :
    (storedEvenField j).radial m l =
      ((storedEvenTables j).radialNumerator m l : ℝ) /
        2 ^ (storedEvenTables j).radialPrecision := by
  simp only [storedEvenField, DecayingCoefficients.ofRational, StoredTables.radialValue_eq]
  push_cast
  rfl

/-- Every swirl coefficient of a stored even field is its numerator on the grid of its array. -/
theorem storedEvenField_swirl (j : Fin 19) (m : Fin 300) (l : Fin 150) :
    (storedEvenField j).swirl m l =
      ((storedEvenTables j).swirlNumerator m l : ℝ) /
        2 ^ (storedEvenTables j).swirlPrecision := by
  simp only [storedEvenField, DecayingCoefficients.ofRational, StoredTables.swirlValue_eq]
  push_cast
  rfl

/-- Every pressure coefficient of a stored even field is its numerator on the grid of its array. -/
theorem storedEvenField_pressure (j : Fin 19) (m : Fin 300) (l : Fin 150) :
    (storedEvenField j).pressure m l =
      ((storedEvenTables j).pressureNumerator m l : ℝ) /
        2 ^ (storedEvenTables j).pressurePrecision := by
  simp only [storedEvenField, DecayingCoefficients.ofRational, StoredTables.pressureValue_eq]
  push_cast
  rfl

end NavierStokes.Nonuniqueness.FiniteRank
