/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA11
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA12
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA13
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA22
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA23
public import NavierStokes.Nonuniqueness.Profile.Certificates.CompensationGridA33
public import NavierStokes.Nonuniqueness.Profile.PublishedCompensation

/-!
# The compensation coefficients as integer numerators

Each published compensation coefficient is `n / 2 ^ 128` for the integer numerator
`compensationNumerator s m n` of its grid shard (`publishedCompensation_coefficient_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open NavierStokes.SpectralProfile FloatLib.Numerics.Interval

/-- The grid numerator of coefficient `(m, n)` of the stored entry `s`. -/
def compensationNumerator (s : Fin 6) (m : Fin 300) (n : Fin 150) : ℤ :=
  ![publishedCompensationGridNumeratorA11, publishedCompensationGridNumeratorA12,
    publishedCompensationGridNumeratorA13, publishedCompensationGridNumeratorA22,
    publishedCompensationGridNumeratorA23, publishedCompensationGridNumeratorA33] s m n

private theorem coefficient_eq_toRat (s : Fin 6) (m : Fin 300) (n : Fin 150) :
    publishedCompensationCoefficient s m n =
      BinaryGrid.toRat 128 (compensationNumerator s m n) := by
  fin_cases s
  · exact publishedCompensation_grid_coefficient_A11 m n
  · exact publishedCompensation_grid_coefficient_A12 m n
  · exact publishedCompensation_grid_coefficient_A13 m n
  · exact publishedCompensation_grid_coefficient_A22 m n
  · exact publishedCompensation_grid_coefficient_A23 m n
  · exact publishedCompensation_grid_coefficient_A33 m n

/-- Every published coefficient is its numerator over `2 ^ 128`. -/
theorem publishedCompensation_coefficient_eq (s : Fin 6) (m : Fin 300) (n : Fin 150) :
    publishedCompensation.coefficient s m n = (compensationNumerator s m n : ℝ) / 2 ^ 128 := by
  change ((publishedCompensationCoefficient s m n : ℚ) : ℝ) = _
  rw [coefficient_eq_toRat, BinaryGrid.cast_toRat, BinaryGrid.value]
  have h : BinaryGrid.scale 128 = 2 ^ 128 := by decide
  rw [h]
  norm_num


/-! ### Natural-number access to the grid rows -/

open CAS.Numerics

/-- The packed rows of the grid shard of entry `s` holding radial rows `30 b` to `30 b + 29`. -/
def gridLeaf (s : Fin 6) (b : ℕ) : CAS.Numerics.Binary64WordTree 30 :=
  if s = 0 then
    (if b = 0 then gridLeafA11Block0 else if b = 1 then gridLeafA11Block1 else
      if b = 2 then gridLeafA11Block2 else if b = 3 then gridLeafA11Block3 else
      if b = 4 then gridLeafA11Block4 else if b = 5 then gridLeafA11Block5 else
      if b = 6 then gridLeafA11Block6 else if b = 7 then gridLeafA11Block7 else
      if b = 8 then gridLeafA11Block8 else gridLeafA11Block9)
  else
  if s = 1 then
    (if b = 0 then gridLeafA12Block0 else if b = 1 then gridLeafA12Block1 else
      if b = 2 then gridLeafA12Block2 else if b = 3 then gridLeafA12Block3 else
      if b = 4 then gridLeafA12Block4 else if b = 5 then gridLeafA12Block5 else
      if b = 6 then gridLeafA12Block6 else if b = 7 then gridLeafA12Block7 else
      if b = 8 then gridLeafA12Block8 else gridLeafA12Block9)
  else
  if s = 2 then
    (if b = 0 then gridLeafA13Block0 else if b = 1 then gridLeafA13Block1 else
      if b = 2 then gridLeafA13Block2 else if b = 3 then gridLeafA13Block3 else
      if b = 4 then gridLeafA13Block4 else if b = 5 then gridLeafA13Block5 else
      if b = 6 then gridLeafA13Block6 else if b = 7 then gridLeafA13Block7 else
      if b = 8 then gridLeafA13Block8 else gridLeafA13Block9)
  else
  if s = 3 then
    (if b = 0 then gridLeafA22Block0 else if b = 1 then gridLeafA22Block1 else
      if b = 2 then gridLeafA22Block2 else if b = 3 then gridLeafA22Block3 else
      if b = 4 then gridLeafA22Block4 else if b = 5 then gridLeafA22Block5 else
      if b = 6 then gridLeafA22Block6 else if b = 7 then gridLeafA22Block7 else
      if b = 8 then gridLeafA22Block8 else gridLeafA22Block9)
  else
  if s = 4 then
    (if b = 0 then gridLeafA23Block0 else if b = 1 then gridLeafA23Block1 else
      if b = 2 then gridLeafA23Block2 else if b = 3 then gridLeafA23Block3 else
      if b = 4 then gridLeafA23Block4 else if b = 5 then gridLeafA23Block5 else
      if b = 6 then gridLeafA23Block6 else if b = 7 then gridLeafA23Block7 else
      if b = 8 then gridLeafA23Block8 else gridLeafA23Block9)
  else
  (if b = 0 then gridLeafA33Block0 else if b = 1 then gridLeafA33Block1 else
    if b = 2 then gridLeafA33Block2 else if b = 3 then gridLeafA33Block3 else
    if b = 4 then gridLeafA33Block4 else if b = 5 then gridLeafA33Block5 else
    if b = 6 then gridLeafA33Block6 else if b = 7 then gridLeafA33Block7 else
    if b = 8 then gridLeafA33Block8 else gridLeafA33Block9)

/-- The slot width of the grid shard of entry `s` and block `b`. -/
def gridWidth (s : Fin 6) (b : ℕ) : ℕ :=
  (![![129, 120, 116, 114, 113, 112, 111, 110, 109, 107],
    ![129, 119, 114, 112, 111, 110, 109, 108, 107, 105],
    ![125, 118, 116, 114, 112, 111, 110, 108, 107, 106],
    ![129, 119, 116, 114, 112, 111, 110, 109, 108, 106],
    ![125, 119, 116, 114, 112, 111, 110, 109, 108, 106],
    ![124, 116, 113, 112, 110, 109, 108, 107, 106, 104]] : Fin 6 → Fin 10 → ℕ) s
    ⟨b % 10, Nat.mod_lt _ (by norm_num)⟩

/-- Radial row `m` of entry `s`: the `150` numerators as biased slots of the shard width. -/
def gridRowNat (s : Fin 6) (m : ℕ) : ℕ := (gridLeaf s (m / 30)).getNat (m % 30)

/-- A compensation coefficient numerator is the signed slot of its radial row, using the width
assigned to its 30-row block. -/
theorem compensationNumerator_eq_signedSlot (s : Fin 6) (m : Fin 300) (n : Fin 150) :
    compensationNumerator s m n =
      signedSlot (gridWidth s (m / 30)) n (gridRowNat s m) := by
  have hb : m.val / 30 < 10 := by omega
  have hr : m.val % 30 < 30 := Nat.mod_lt _ (by norm_num)
  unfold gridRowNat
  rw [Binary64WordTree.getNat_eq_get (i := ⟨m.val % 30, hr⟩)]
  obtain ⟨mv, hm⟩ := m
  simp only at hb hr ⊢
  generalize hbv : mv / 30 = b at hb
  have hmv : mv = 30 * b + mv % 30 := by omega
  fin_cases s <;> interval_cases b <;>
    simp only [compensationNumerator, gridLeaf, gridWidth, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ↓reduceIte, Nat.reduceEqDiff,
      Fin.reduceFinMk, Fin.reduceEq, publishedCompensationGridNumeratorA11,
      publishedCompensationGridNumeratorA12, publishedCompensationGridNumeratorA13,
      publishedCompensationGridNumeratorA22, publishedCompensationGridNumeratorA23,
      publishedCompensationGridNumeratorA33, hbv] <;>
    rfl

end NavierStokes.Nonuniqueness.Ball
