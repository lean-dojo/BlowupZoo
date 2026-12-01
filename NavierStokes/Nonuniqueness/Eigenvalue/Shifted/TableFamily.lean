/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.Eigenfunctions
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Scaling
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Trig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.StoredTables
public import NavierStokes.Nonuniqueness.Profile.FrozenCandidate

/-!
# Families of stored odd finite-rank fields

The certificates of the determinant route read 25 odd finite-rank fields from packed tables of
integer numerators (`FiniteRank.StoredTables`). A `TableFamily` bundles such tables with the facts
the certificate engines use about them: a kernel-friendly dispatch `tablesN` on natural indices,
the numerator bounds of every row (`2^38` radial, `2^34` swirl and pressure) and the ranges of the
grid exponents. Its fields are the odd coefficient arrays of the tables at scale `22`
(`TableFamily.field`), and its frozen fields are `-(4π)^(-1/2)` times them
(`TableFamily.frozenField`), the normalization of the fields of the determinant route
(`FiniteRank.frozenOddFields`).

The shifted families of the eigenvalue bracket, `Shifted.Lower.family` and
`Shifted.Upper.family`, are instances.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open FiniteRank CAS.Numerics NavierStokes.SpectralProfile

set_option linter.missingDocs true

/-- **A family of 25 stored odd fields** with the facts the certificate engines read about its
tables. -/
structure TableFamily where
  /-- The packed numerator tables of the fields. -/
  tables : Fin 25 → StoredTables 40 300 150
  /-- The tables by a match on natural indices, which the kernel evaluates once per field. -/
  tablesN : ℕ → StoredTables 40 300 150
  /-- The dispatch agrees with the tables below `25`. -/
  tablesN_eq : ∀ {a} (ha : a < 25), tablesN a = tables ⟨a, ha⟩
  /-- Every radial numerator is at most `2^38` and every swirl and pressure numerator at most
  `2^34` in absolute value. -/
  rowBoundCheck : ∀ j m, (tables j).rowBoundCheck 39 35 35 m = true
  /-- The radial grids have exponents in `[34, 37]`. -/
  radialPrecision_mem : ∀ j, 34 ≤ (tables j).radialPrecision ∧ (tables j).radialPrecision ≤ 37
  /-- The swirl grids have exponents in `[32, 37]`. -/
  swirlPrecision_mem : ∀ j, 32 ≤ (tables j).swirlPrecision ∧ (tables j).swirlPrecision ≤ 37
  /-- The pressure grids have exponents in `[28, 37]`. -/
  pressurePrecision_mem :
    ∀ j, 28 ≤ (tables j).pressurePrecision ∧ (tables j).pressurePrecision ≤ 37

namespace TableFamily

variable (D : TableFamily)

/-- The radial and swirl grid exponents are at most `37`, the precision of the kernel data. -/
theorem precision_le (j : Fin 25) :
    (D.tables j).radialPrecision ≤ 37 ∧ (D.tables j).swirlPrecision ≤ 37 :=
  ⟨(D.radialPrecision_mem j).2, (D.swirlPrecision_mem j).2⟩

/-- The radial grid exponents are at least `34` and the swirl ones at least `32`. -/
theorem precision_ge (j : Fin 25) :
    34 ≤ (D.tables j).radialPrecision ∧ 32 ≤ (D.tables j).swirlPrecision :=
  ⟨(D.radialPrecision_mem j).1, (D.swirlPrecision_mem j).1⟩

/-- The radial numerators are at most `2^38` in absolute value. -/
theorem natAbs_radialNumerator_le (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    ((D.tables j).radialNumerator m l).natAbs ≤ 2 ^ 38 := by
  rw [← slotBias_succ 38]
  exact StoredTables.natAbs_radialNumerator_le (by norm_num) (D.rowBoundCheck j m) l

/-- The swirl numerators are at most `2^34` in absolute value. -/
theorem natAbs_swirlNumerator_le (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    ((D.tables j).swirlNumerator m l).natAbs ≤ 2 ^ 34 := by
  rw [← slotBias_succ 34]
  exact StoredTables.natAbs_swirlNumerator_le (by norm_num) (D.rowBoundCheck j m) l

/-- The pressure numerators are at most `2^34` in absolute value. -/
theorem natAbs_pressureNumerator_le (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    ((D.tables j).pressureNumerator m l).natAbs ≤ 2 ^ 34 := by
  rw [← slotBias_succ 34]
  exact StoredTables.natAbs_pressureNumerator_le (by norm_num) (D.rowBoundCheck j m) l

/-- The stored odd field `j` of the family, in boundary set four at scale `22`. -/
def field (j : Fin 25) : OddCoefficients 300 150 :=
  OddCoefficients.ofRational 22 (D.tables j).radialValue (D.tables j).swirlValue
    (D.tables j).pressureValue

/-- The stored field of a natural index, read modulo `25`. -/
def fieldN (a : ℕ) : OddCoefficients 300 150 := D.field ⟨a % 25, Nat.mod_lt _ (by norm_num)⟩

/-- The fields have scale `22`. -/
theorem field_scale (j : Fin 25) : (D.field j).scale = 22 := by
  simp [field, OddCoefficients.ofRational]

/-- Every radial coefficient is its numerator on the grid of its array. -/
theorem field_radial (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    (D.field j).radial m l =
      ((D.tables j).radialNumerator m l : ℝ) / 2 ^ (D.tables j).radialPrecision := by
  simp only [field, OddCoefficients.ofRational, StoredTables.radialValue_eq]
  push_cast
  rfl

/-- Every swirl coefficient is its numerator on the grid of its array. -/
theorem field_swirl (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    (D.field j).swirl m l =
      ((D.tables j).swirlNumerator m l : ℝ) / 2 ^ (D.tables j).swirlPrecision := by
  simp only [field, OddCoefficients.ofRational, StoredTables.swirlValue_eq]
  push_cast
  rfl

/-- Every pressure coefficient is its numerator on the grid of its array. -/
theorem field_pressure (j : Fin 25) (m : Fin 300) (l : Fin 150) :
    (D.field j).pressure m l =
      ((D.tables j).pressureNumerator m l : ℝ) / 2 ^ (D.tables j).pressurePrecision := by
  simp only [field, OddCoefficients.ofRational, StoredTables.pressureValue_eq]
  push_cast
  rfl

/-- The field of a natural index below `25` is the field of that index. -/
theorem fieldN_eq {a : ℕ} (ha : a < 25) : D.fieldN a = D.field ⟨a, ha⟩ := by
  unfold fieldN
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt ha)

/-- The frozen fields `F_j = -(4π)^(-1/2) φ_j` of the family. -/
def frozenField (j : Fin 25) : OddCoefficients 300 150 :=
  (-Ball.eigenvectorNormalization) • D.field j

/-- The frozen fields have scale `22`. -/
theorem frozenField_scale (j : Fin 25) : (D.frozenField j).scale = 22 :=
  D.field_scale j

/-- The frozen fields have the scale of the frozen candidate. -/
theorem frozenField_scale_eq (j : Fin 25) :
    (D.frozenField j).scale = frozenCandidate.scale := by
  rw [frozenField_scale, frozenCandidate_scale]

/-- The velocity of a frozen field is `-(4π)^(-1/2)` times that of the stored field. -/
theorem cartesianVelocity_frozenField (j : Fin 25) :
    (D.frozenField j).cartesianVelocity =
      (-Ball.eigenvectorNormalization) • (D.field j).cartesianVelocity :=
  OddCoefficients.cartesianVelocity_smul _ _

/-- The velocity-pressure residual of a frozen field at any base is `-(4π)^(-1/2)` times that of
the stored field. -/
theorem linearizedPressureResidual_frozenField {N K : ℕ} (A : CandidateCoefficients N K)
    (eigenvalue pressureMultiplier : ℝ) (j : Fin 25) :
    (D.frozenField j).linearizedPressureResidual A eigenvalue pressureMultiplier =
      (-Ball.eigenvectorNormalization) •
        (D.field j).linearizedPressureResidual A eigenvalue pressureMultiplier :=
  OddCoefficients.linearizedPressureResidual_smul _ _ A eigenvalue pressureMultiplier

end TableFamily

end NavierStokes.Nonuniqueness.Shifted
