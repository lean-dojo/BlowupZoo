/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafValues

/-!
# The values of the field-only rows, of the mass rows and of the pressure rows

## Motivation

The leaves `0, 1, 2` of the row expressions of the residual of a stored odd field of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) hold the drift and the Laplacians of the
field (`fieldOnlyRow`), and the leaves `24, 25, 26` the eigenvalue term and the pressure
gradient (`massRow`, `pressureGradientRow`). The leaf has the angular Laplacian in diagonal
form, `μ_l = (2l+1)(2l+2)` times the angular function. The residual table has it through
quotients by `sin θ`. Are the two the same function of `θ`, at every `β`?

## The idea

Column `0` has one angular mode. Its angular Laplacian is `-4 (q_f + q_g) cos θ` and
`-2 (q_f + q_g) sin θ`, with the origin quotients `q_f`, `q_g` of the radial and of the polar
array, and the leaf has exactly these two numbers in column `0`, because `μ_0 = 2`.

For the columns `l ≥ 1` the tables divided by `sin β` are sums over the columns of the column
sums with the quotient modes `sin ((2m+2)β) / sin β`, times the angular functions. The three
combinations of quotient tables in the angular Laplacian are then diagonal in `l` by the
spherical equation (`Determinant.radialNumerator_eq_sum_of_columns` and its two companions),
and these diagonal sums are the later columns of the leaf.

The drift and the radial Laplacian are combinations of the table and of its first two
derivatives in `β`, which `LeafValues.lean` has. The eigenvalue term is `sin β` times the
quotient by `cos β`. The stored pressure is `∑ P_l(β) cos ((2l+1)θ)` with column sums `P_l` in
`sin ((2m+2)β)`, and its gradient is read off this sum.

## Main results

All for every stored odd field `B`, every `β` and every `θ`; no condition on `sin β`, `cos β`
or `sin θ` (scope: all).

* `Eigenpair.angularEigenvalue_of_val_eq_zero`: `μ_0 = 2`.
* `eval_divSinβ_laterVelocityTrig_zero_eq_sum`, `_one_eq_sum`, `_two_eq_sum`: the tables of the
  later columns divided by `sin β` as sums of column sums.
* `sum_stageValue_radialNumerator`, `sum_stageValue_polarNumerator`,
  `sum_stageValue_swirlNumerator`: the diagonal form of the angular Laplacian in the leaves is
  the angular Laplacian of the tables, column `0` in closed form plus the brackets of
  `CompactifiedTrig.eval_angularLaplacian_zero`, `_one`, `_two` for the later columns.
* `laurentCos_fieldOnlyRow_zero`, `laurentSin_fieldOnlyRow_one`, `laurentSin_fieldOnlyRow_two`:
  the series of the field-only rows.
* `laurentCos_massRow_zero`, `laurentSin_massRow_one`, `laurentSin_massRow_two`: the series of
  the rows of the weighted velocity.
* `eval_pressureTrig_eq_sum`, `eval_dβ_pressureTrig_eq_sum`, `eval_dθ_pressureTrig_eq_sum`,
  `laurentSin_pressureDerivLaurent`, `laurentCos_pressureGradientRow_zero`,
  `laurentSin_pressureGradientRow_one`, `laurentSin_pressureGradientRow_two`: the stored
  pressure and the series of the rows of its gradient.

## Relations

The right sides are written in the node variables of `EigenResidual.eigenExactVars`
(`ExactCert/EigenResidual/ExactVars.lean`): the numbers `40` to `49` of column `0`, the tables
`14` to `39` of the later columns, the pressure `50` to `52`. So they are the terms of
`EigenResidual.firstFormula0`, `laterFormula0`, `pressureFormula0` and their companions
(`ExactCert/EigenResidual/NodeFormula.lean`), which `ExactValues.lean` adds up. The general
statements about the angular Laplacian are in `AngularColumns.lean`; the split of a sum of
stage values by column and the quotient tables are in `LeafValues.lean`. The quotient
identities are `CompactifiedTrig.Supported.eval_radialDθDivSinβθ_mul_sin` and its companions
(`Profile/CompactifiedTrig.lean`), for `laterVelocityTrig_supported`. The pressure table and
its `β` derivative are level 8's `Determinant.eval_pressureTrig_eq`, `eval_dβ_pressureTrig`
(`Determinant/ResidualPressure.lean`) at `B.firstColumn`. Level 8 has the field-only rows of
its own odd layout where `sin β ≠ 0` (`Determinant.laurentCos_fieldF_zero`) and of the even
layout at every `β` (`EvenResidual.laurentCos_evFieldF_zero`).

## What stays open

Nothing about these leaves. The value of the whole expression is in `ExactValues.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

/-- The spherical eigenvalue of the first column is `2`: `μ_l = (2l+1)(2l+2)` at `l = 0`. -/
theorem angularEigenvalue_of_val_eq_zero {L : ℕ} {l : Fin L} (hl : l.val = 0) :
    angularEigenvalue l = 2 := by
  rw [angularEigenvalue, hl]
  norm_num

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile.Eigenpair (scalarAngularBasis polarAngularBasis
  angularEigenvalue angularEigenvalue_of_val_eq_zero firstScalarAngularBasis
  firstPolarAngularBasis)
open NavierStokes.SpectralProfile.CompactifiedTrig (radialDθDivSinβθ polarDivSinβθ
  swirlDivSinβθ)
open NavierStokes.Nonuniqueness.FiniteRank (rowCombination laurentCos_rowCombination
  laurentSin_rowCombination cosMode cosModeDeriv scalarLaurent polarLaurent swirlLaurent
  pressureLaurent laurentCos_scalarLaurent laurentSin_polarLaurent laurentSin_swirlLaurent
  laurentCos_pressureLaurent)
open NavierStokes.Nonuniqueness.Determinant (cosModeDeriv2 coefU coefD1 coefD2 swirlLapLaurent
  pressModeQuot pressureDerivLaurent)
open NavierStokes.Nonuniqueness.EvenResidual (evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot coefNq)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (firstColumnSum originQuotientMode)
open CAS.Analysis (oddCosineQuotient)

variable {M L : ℕ} (B : SpectralProfile.Eigenpair.CandidateCoefficients M L)

/-! ### The tables of the later columns divided by `sin β` -/

/-- The radial table of the later columns divided by `sin β` is
`∑_l columnSum laterRadial evenModeQuot l β · S_l(θ)`, at every point, also where
`sin β = 0`: the quotient modes are `sin ((2m+2)β) / sin β = 2 ∑_{i ≤ m} cos ((2i+1)β)`. -/
theorem eval_divSinβ_laterVelocityTrig_zero_eq_sum (β θ : ℝ) :
    (divSinβ (B.laterVelocityTrig 0)).eval β θ =
      ∑ l, columnSum B.laterRadial evenModeQuot l β * scalarAngularBasis L l θ :=
  eval_eq_sum_columnSum_of_mul dense_sin_ne_zero
    (B.laterVelocityTrig_supported.eval_divSinβ_mul_sin 0)
    (eval_laterVelocityTrig_zero_eq_sum B) (κq := evenModeQuot)
    (fun m b ↦ EvenResidual.sin_mul_evenModeQuot m b) EvenResidual.continuous_evenModeQuot β θ

/-- The polar table of the later columns divided by `sin β` is
`∑_l columnSum laterPolar evenModeQuot l β · Π_l(θ)`, at every point. -/
theorem eval_divSinβ_laterVelocityTrig_one_eq_sum (β θ : ℝ) :
    (divSinβ (B.laterVelocityTrig 1)).eval β θ =
      ∑ l, columnSum B.laterPolar evenModeQuot l β * polarAngularBasis L l θ :=
  eval_eq_sum_columnSum_of_mul dense_sin_ne_zero
    (B.laterVelocityTrig_supported.eval_divSinβ_mul_sin 1)
    (eval_laterVelocityTrig_one_eq_sum B) (κq := evenModeQuot)
    (fun m b ↦ EvenResidual.sin_mul_evenModeQuot m b) EvenResidual.continuous_evenModeQuot β θ

/-- The swirl table divided by `sin β` is
`∑_l columnSum swirl evenModeQuot l β · sin ((2l+2)θ)`, at every point. -/
theorem eval_divSinβ_laterVelocityTrig_two_eq_sum (β θ : ℝ) :
    (divSinβ (B.laterVelocityTrig 2)).eval β θ =
      ∑ l : Fin L, columnSum B.swirl evenModeQuot l β * Real.sin ((2 * (l : ℝ) + 2) * θ) :=
  eval_eq_sum_columnSum_of_mul dense_sin_ne_zero
    (B.laterVelocityTrig_supported.eval_divSinβ_mul_sin 2)
    (eval_laterVelocityTrig_two_eq_sum B) (κq := evenModeQuot)
    (fun m b ↦ EvenResidual.sin_mul_evenModeQuot m b) EvenResidual.continuous_evenModeQuot β θ

/-! ### The angular Laplacian: the diagonal form of the leaves and the tables -/

/-- A sum of negated combinations of two families, regrouped by family. -/
private theorem sum_neg_add_mul (F G u v w : Fin L → ℝ) :
    ∑ l, -(u l * F l + v l * G l) * w l =
      -(∑ l, F l * (u l * w l)) - ∑ l, G l * (v l * w l) := by
  rw [← sum_neg_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by ring

/-- **The radial angular Laplacian in the columns is that of the tables.** The diagonal sum
`-∑_l ((μ_l + 2) F_l/S + 2 μ_l G_l/S) S_l(θ)` of the leaf `0`, with the stage values of the
quotients by `sin β`, is `-4 (q_f + q_g) cos θ` of column `0` plus the bracket of
`CompactifiedTrig.eval_angularLaplacian_zero` for the tables of the later columns. Column `0`
has `μ_0 = 2` and the angular function `cos θ`; the later columns are
`Determinant.radialNumerator_eq_sum_of_columns`. -/
theorem sum_stageValue_radialNumerator (β θ : ℝ) :
    ∑ l, -((angularEigenvalue l + 2) * stageValue B 0 .divSin l β +
        2 * angularEigenvalue l * stageValue B 1 .divSin l β) * scalarAngularBasis L l θ =
      -4 * (firstColumnSum B.radial (originQuotientMode M) β +
          firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos θ +
        (2 * Real.cos θ * (radialDθDivSinβθ B.laterVelocityTrig).eval β θ +
          Real.sin θ * (radialDθDivSinβθ B.laterVelocityTrig).dθ.eval β θ -
          2 * (divSinβ (B.laterVelocityTrig 0)).eval β θ -
          4 * Real.cos θ * (polarDivSinβθ B.laterVelocityTrig).eval β θ -
          2 * Real.sin θ * (polarDivSinβθ B.laterVelocityTrig).dθ.eval β θ) := by
  have hU := B.laterVelocityTrig_supported
  have a : ∑ l, stageValue B 0 .divSin l β *
        ((angularEigenvalue l + 2) * scalarAngularBasis L l θ) =
      firstColumnSum B.radial (originQuotientMode M) β * ((2 + 2) * Real.cos θ) +
        ∑ l, columnSum B.laterRadial evenModeQuot l β *
          ((angularEigenvalue l + 2) * scalarAngularBasis L l θ) :=
    sum_stageValue_zero_mul B .divSin β
      (G := fun l ↦ (angularEigenvalue l + 2) * scalarAngularBasis L l θ) fun l hl ↦ by
        simp only [angularEigenvalue_of_val_eq_zero hl, firstScalarAngularBasis l hl]
  have b : ∑ l, stageValue B 1 .divSin l β *
        (2 * angularEigenvalue l * scalarAngularBasis L l θ) =
      firstColumnSum B.overwrittenPolar (originQuotientMode M) β * (2 * 2 * Real.cos θ) +
        ∑ l, columnSum B.laterPolar evenModeQuot l β *
          (2 * angularEigenvalue l * scalarAngularBasis L l θ) :=
    sum_stageValue_one_mul B .divSin β
      (G := fun l ↦ 2 * angularEigenvalue l * scalarAngularBasis L l θ) fun l hl ↦ by
        simp only [angularEigenvalue_of_val_eq_zero hl, firstScalarAngularBasis l hl]
  have e₁ : ∑ l, -((angularEigenvalue l + 2) * stageValue B 0 .divSin l β +
        2 * angularEigenvalue l * stageValue B 1 .divSin l β) * scalarAngularBasis L l θ =
      -(∑ l, stageValue B 0 .divSin l β *
          ((angularEigenvalue l + 2) * scalarAngularBasis L l θ)) -
        ∑ l, stageValue B 1 .divSin l β *
          (2 * angularEigenvalue l * scalarAngularBasis L l θ) :=
    sum_neg_add_mul (fun l ↦ stageValue B 0 .divSin l β) (fun l ↦ stageValue B 1 .divSin l β)
      (fun l ↦ angularEigenvalue l + 2) (fun l ↦ 2 * angularEigenvalue l)
      (fun l ↦ scalarAngularBasis L l θ)
  have e₂ : ∑ l, -((angularEigenvalue l + 2) * columnSum B.laterRadial evenModeQuot l β +
        2 * angularEigenvalue l * columnSum B.laterPolar evenModeQuot l β) *
          scalarAngularBasis L l θ =
      -(∑ l, columnSum B.laterRadial evenModeQuot l β *
          ((angularEigenvalue l + 2) * scalarAngularBasis L l θ)) -
        ∑ l, columnSum B.laterPolar evenModeQuot l β *
          (2 * angularEigenvalue l * scalarAngularBasis L l θ) :=
    sum_neg_add_mul (fun l ↦ columnSum B.laterRadial evenModeQuot l β)
      (fun l ↦ columnSum B.laterPolar evenModeQuot l β) (fun l ↦ angularEigenvalue l + 2)
      (fun l ↦ 2 * angularEigenvalue l) (fun l ↦ scalarAngularBasis L l θ)
  rw [Determinant.radialNumerator_eq_sum_of_columns hU.eval_radialDθDivSinβθ_mul_sin
    hU.eval_polarDivSinβθ_mul_sin (eval_divSinβ_laterVelocityTrig_zero_eq_sum B β)
    (eval_divSinβ_laterVelocityTrig_one_eq_sum B β) θ, e₁, e₂]
  linear_combination -a - b

/-- **The polar angular Laplacian in the columns is that of the tables.** The diagonal sum
`-∑_l (μ_l G_l/S + 2 F_l/S) Π_l(θ)` of the leaf `1` is `-2 (q_f + q_g) sin θ` of column `0`
plus the bracket of `CompactifiedTrig.eval_angularLaplacian_one` for the tables of the later
columns (`Determinant.polarNumerator_eq_sum_of_columns`). -/
theorem sum_stageValue_polarNumerator (β θ : ℝ) :
    ∑ l, -(angularEigenvalue l * stageValue B 1 .divSin l β +
        2 * stageValue B 0 .divSin l β) * polarAngularBasis L l θ =
      -2 * (firstColumnSum B.radial (originQuotientMode M) β +
          firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.sin θ +
        (-2 * Real.sin θ * (polarDivSinβθ B.laterVelocityTrig).eval β θ +
          3 * Real.cos θ * (polarDivSinβθ B.laterVelocityTrig).dθ.eval β θ +
          Real.sin θ * (polarDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ +
          2 * (divSinβ (B.laterVelocityTrig 0)).dθ.eval β θ) := by
  have hU := B.laterVelocityTrig_supported
  have a : ∑ l, stageValue B 1 .divSin l β *
        (angularEigenvalue l * polarAngularBasis L l θ) =
      firstColumnSum B.overwrittenPolar (originQuotientMode M) β * (2 * Real.sin θ) +
        ∑ l, columnSum B.laterPolar evenModeQuot l β *
          (angularEigenvalue l * polarAngularBasis L l θ) :=
    sum_stageValue_one_mul B .divSin β
      (G := fun l ↦ angularEigenvalue l * polarAngularBasis L l θ) fun l hl ↦ by
        simp only [angularEigenvalue_of_val_eq_zero hl, firstPolarAngularBasis l hl]
  have b : ∑ l, stageValue B 0 .divSin l β * (2 * polarAngularBasis L l θ) =
      firstColumnSum B.radial (originQuotientMode M) β * (2 * Real.sin θ) +
        ∑ l, columnSum B.laterRadial evenModeQuot l β * (2 * polarAngularBasis L l θ) :=
    sum_stageValue_zero_mul B .divSin β (G := fun l ↦ 2 * polarAngularBasis L l θ)
      fun l hl ↦ by simp only [firstPolarAngularBasis l hl]
  have e₁ : ∑ l, -(angularEigenvalue l * stageValue B 1 .divSin l β +
        2 * stageValue B 0 .divSin l β) * polarAngularBasis L l θ =
      -(∑ l, stageValue B 1 .divSin l β * (angularEigenvalue l * polarAngularBasis L l θ)) -
        ∑ l, stageValue B 0 .divSin l β * (2 * polarAngularBasis L l θ) :=
    sum_neg_add_mul (fun l ↦ stageValue B 1 .divSin l β) (fun l ↦ stageValue B 0 .divSin l β)
      (fun l ↦ angularEigenvalue l) (fun _ ↦ 2) (fun l ↦ polarAngularBasis L l θ)
  have e₂ : ∑ l, -(angularEigenvalue l * columnSum B.laterPolar evenModeQuot l β +
        2 * columnSum B.laterRadial evenModeQuot l β) * polarAngularBasis L l θ =
      -(∑ l, columnSum B.laterPolar evenModeQuot l β *
          (angularEigenvalue l * polarAngularBasis L l θ)) -
        ∑ l, columnSum B.laterRadial evenModeQuot l β * (2 * polarAngularBasis L l θ) :=
    sum_neg_add_mul (fun l ↦ columnSum B.laterPolar evenModeQuot l β)
      (fun l ↦ columnSum B.laterRadial evenModeQuot l β) (fun l ↦ angularEigenvalue l)
      (fun _ ↦ 2) (fun l ↦ polarAngularBasis L l θ)
  rw [Determinant.polarNumerator_eq_sum_of_columns hU.eval_polarDivSinβθ_mul_sin
    (eval_divSinβ_laterVelocityTrig_zero_eq_sum B β)
    (eval_divSinβ_laterVelocityTrig_one_eq_sum B β) θ, e₁, e₂]
  linear_combination -a - b

/-- **The azimuthal angular Laplacian in the columns is that of the tables.** The sum
`∑_l H_l/S · η_l(θ)` of the leaf `2`, with level 8's sine series `η_l` (`swirlLapLaurent`), is
the bracket of `CompactifiedTrig.eval_angularLaplacian_two` for the swirl table
(`Determinant.swirlNumerator_eq_sum_of_columns`). Column `0` has no swirl. -/
theorem sum_stageValue_swirlNumerator (β θ : ℝ) :
    ∑ l : Fin L, stageValue B 2 .divSin l β * laurentSin (2 * L) (swirlLapLaurent L l) θ =
      -2 * Real.sin θ * (swirlDivSinβθ B.laterVelocityTrig).eval β θ +
        3 * Real.cos θ * (swirlDivSinβθ B.laterVelocityTrig).dθ.eval β θ +
        Real.sin θ * (swirlDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ :=
  (Determinant.swirlNumerator_eq_sum_of_columns
    B.laterVelocityTrig_supported.eval_swirlDivSinβθ_mul_sin
    (eval_divSinβ_laterVelocityTrig_two_eq_sum B β) θ).symm

/-! ### The series of the field-only rows -/

/-- **The radial field-only row** (the leaf `0` without its factor `s²`): its cosine series is
the drift and the radial Laplacian of the radial table `U_0` of the field, with the node
constants `coefU`, `coefD1`, `coefD2`, plus `coefNq = -cos β / s²` times the angular Laplacian:
`-4 (q_f + q_g) cos θ` of column `0` plus the bracket of the later columns. -/
theorem laurentCos_fieldOnlyRow_zero (β θ : ℝ) :
    laurentCos (2 * L) (fieldOnlyRow B 0 β) θ =
      coefU B.scale β * (firstColumnSum B.radial cosMode β * Real.cos θ +
          (B.laterVelocityTrig 0).eval β θ) +
        coefD1 B.scale β * (firstColumnSum B.radial cosModeDeriv β * Real.cos θ +
          (B.laterVelocityTrig 0).dβ.eval β θ) +
        coefD2 B.scale β * (firstColumnSum B.radial cosModeDeriv2 β * Real.cos θ +
          (B.laterVelocityTrig 0).dβ.dβ.eval β θ) +
        coefNq B.scale β *
          (-4 * (firstColumnSum B.radial (originQuotientMode M) β +
              firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.cos θ +
            (2 * Real.cos θ * (radialDθDivSinβθ B.laterVelocityTrig).eval β θ +
              Real.sin θ * (radialDθDivSinβθ B.laterVelocityTrig).dθ.eval β θ -
              2 * (divSinβ (B.laterVelocityTrig 0)).eval β θ -
              4 * Real.cos θ * (polarDivSinβθ B.laterVelocityTrig).eval β θ -
              2 * Real.sin θ * (polarDivSinβθ B.laterVelocityTrig).dθ.eval β θ)) := by
  change laurentCos (2 * L) (rowCombination (fun l ↦
    coefU B.scale β * stageValue B 0 .value l β +
      coefD1 B.scale β * stageValue B 0 .deriv l β +
      coefD2 B.scale β * stageValue B 0 .deriv2 l β +
      coefNq B.scale β * -((angularEigenvalue l + 2) * stageValue B 0 .divSin l β +
        2 * angularEigenvalue l * stageValue B 1 .divSin l β)) (scalarLaurent L)) θ = _
  rw [← sum_stageValue_zero_value, ← sum_stageValue_zero_deriv, ← sum_stageValue_zero_deriv2,
    ← sum_stageValue_radialNumerator, laurentCos_rowCombination]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]; ring

/-- **The polar field-only row** (the leaf `1` without its factor `s²`): its sine series is
the drift and the radial Laplacian of the polar table `U_1` of the field plus `coefNq` times
the angular Laplacian: `-2 (q_f + q_g) sin θ` of column `0` plus the bracket of the later
columns. -/
theorem laurentSin_fieldOnlyRow_one (β θ : ℝ) :
    laurentSin (2 * L) (fieldOnlyRow B 1 β) θ =
      coefU B.scale β * (firstColumnSum B.overwrittenPolar cosMode β * Real.sin θ +
          (B.laterVelocityTrig 1).eval β θ) +
        coefD1 B.scale β * (firstColumnSum B.overwrittenPolar cosModeDeriv β * Real.sin θ +
          (B.laterVelocityTrig 1).dβ.eval β θ) +
        coefD2 B.scale β * (firstColumnSum B.overwrittenPolar cosModeDeriv2 β * Real.sin θ +
          (B.laterVelocityTrig 1).dβ.dβ.eval β θ) +
        coefNq B.scale β *
          (-2 * (firstColumnSum B.radial (originQuotientMode M) β +
              firstColumnSum B.overwrittenPolar (originQuotientMode M) β) * Real.sin θ +
            (-2 * Real.sin θ * (polarDivSinβθ B.laterVelocityTrig).eval β θ +
              3 * Real.cos θ * (polarDivSinβθ B.laterVelocityTrig).dθ.eval β θ +
              Real.sin θ * (polarDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ +
              2 * (divSinβ (B.laterVelocityTrig 0)).dθ.eval β θ)) := by
  change laurentSin (2 * L) (rowCombination (fun l ↦
    coefU B.scale β * stageValue B 1 .value l β +
      coefD1 B.scale β * stageValue B 1 .deriv l β +
      coefD2 B.scale β * stageValue B 1 .deriv2 l β +
      coefNq B.scale β * -(angularEigenvalue l * stageValue B 1 .divSin l β +
        2 * stageValue B 0 .divSin l β)) (polarLaurent L)) θ = _
  rw [← sum_stageValue_one_value, ← sum_stageValue_one_deriv, ← sum_stageValue_one_deriv2,
    ← sum_stageValue_polarNumerator, laurentSin_rowCombination]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- **The azimuthal field-only row** (the leaf `2` without its factor `s²`): its sine series
is the drift and the radial Laplacian of the swirl table `U_2` plus `coefNq` times the bracket
of the angular Laplacian of the swirl. -/
theorem laurentSin_fieldOnlyRow_two (β θ : ℝ) :
    laurentSin (2 * L) (fieldOnlyRow B 2 β) θ =
      coefU B.scale β * (B.laterVelocityTrig 2).eval β θ +
        coefD1 B.scale β * (B.laterVelocityTrig 2).dβ.eval β θ +
        coefD2 B.scale β * (B.laterVelocityTrig 2).dβ.dβ.eval β θ +
        coefNq B.scale β *
          (-2 * Real.sin θ * (swirlDivSinβθ B.laterVelocityTrig).eval β θ +
            3 * Real.cos θ * (swirlDivSinβθ B.laterVelocityTrig).dθ.eval β θ +
            Real.sin θ * (swirlDivSinβθ B.laterVelocityTrig).dθ.dθ.eval β θ) := by
  change laurentSin (2 * L) (rowCombination (fun l ↦
    coefU B.scale β * stageValue B 2 .value l β +
      coefD1 B.scale β * stageValue B 2 .deriv l β +
      coefD2 B.scale β * stageValue B 2 .deriv2 l β) (swirlLaurent L) +
    coefNq B.scale β •
      rowCombination (fun l ↦ stageValue B 2 .divSin l β) (swirlLapLaurent L)) θ = _
  rw [← sum_stageValue_two_value, ← sum_stageValue_two_deriv, ← sum_stageValue_two_deriv2,
    ← sum_stageValue_swirlNumerator, laurentSin_add, Determinant.laurentSin_smul',
    laurentSin_rowCombination, laurentSin_rowCombination]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]; ring

/-! ### The series of the rows of the weighted velocity -/

/-- **The radial mass row**: its cosine series is `sin β · U_0 / cos β`, with
`(f / cos β)(β) cos θ` of column `0` and the quotient table of the later columns. -/
theorem laurentCos_massRow_zero (β θ : ℝ) :
    laurentCos (2 * L) (massRow B 0 β) θ =
      Real.sin β * (firstColumnSum B.radial oddCosineQuotient β * Real.cos θ +
        (divCosβ (B.laterVelocityTrig 0)).eval β θ) := by
  change laurentCos (2 * L) (rowCombination
    (fun l ↦ Real.sin β * stageValue B 0 .divCos l β) (scalarLaurent L)) θ = _
  rw [← sum_stageValue_zero_divCos, laurentCos_rowCombination, mul_sum]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_scalarLaurent]; ring

/-- **The polar mass row**: its sine series is `sin β · U_1 / cos β`, with
`(g / cos β)(β) sin θ` of column `0` and the quotient table of the later columns. -/
theorem laurentSin_massRow_one (β θ : ℝ) :
    laurentSin (2 * L) (massRow B 1 β) θ =
      Real.sin β * (firstColumnSum B.overwrittenPolar oddCosineQuotient β * Real.sin θ +
        (divCosβ (B.laterVelocityTrig 1)).eval β θ) := by
  change laurentSin (2 * L) (rowCombination
    (fun l ↦ Real.sin β * stageValue B 1 .divCos l β) (polarLaurent L)) θ = _
  rw [← sum_stageValue_one_divCos, laurentSin_rowCombination, mul_sum]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_polarLaurent]; ring

/-- **The azimuthal mass row**: its sine series is `sin β · U_2 / cos β` for the swirl
table. -/
theorem laurentSin_massRow_two (β θ : ℝ) :
    laurentSin (2 * L) (massRow B 2 β) θ =
      Real.sin β * (divCosβ (B.laterVelocityTrig 2)).eval β θ := by
  change laurentSin (2 * L) (rowCombination
    (fun l ↦ Real.sin β * stageValue B 2 .divCos l β) (swirlLaurent L)) θ = _
  rw [← sum_stageValue_two_divCos, laurentSin_rowCombination, mul_sum]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_swirlLaurent]; ring

/-! ### The stored pressure and the rows of its gradient -/

/-- The stored pressure table is `∑_l columnSum pressure evenMode l β · cos ((2l+1)θ)`, at
every point. This is level 8's `Determinant.eval_pressureTrig_eq` for the first column, which
carries the stored pressure array, with the column sums named. -/
theorem eval_pressureTrig_eq_sum (β θ : ℝ) :
    B.firstColumn.pressureTrig.eval β θ =
      ∑ l : Fin L, columnSum B.pressure evenMode l β * Real.cos ((2 * (l : ℝ) + 1) * θ) :=
  Determinant.eval_pressureTrig_eq B.firstColumn β θ

/-- The `β` derivative of the stored pressure table is
`∑_l columnSum pressure evenModeDeriv l β · cos ((2l+1)θ)`, at every point
(`Determinant.eval_dβ_pressureTrig`). -/
theorem eval_dβ_pressureTrig_eq_sum (β θ : ℝ) :
    B.firstColumn.pressureTrig.dβ.eval β θ =
      ∑ l : Fin L, columnSum B.pressure evenModeDeriv l β *
        Real.cos ((2 * (l : ℝ) + 1) * θ) :=
  Determinant.eval_dβ_pressureTrig B.firstColumn β θ

/-- The `θ` derivative of the stored pressure table is
`∑_l columnSum pressure evenMode l β · (-(2l+1) sin ((2l+1)θ))`, at every point. -/
theorem eval_dθ_pressureTrig_eq_sum (β θ : ℝ) :
    B.firstColumn.pressureTrig.dθ.eval β θ =
      ∑ l : Fin L, columnSum B.pressure evenMode l β *
        (-(2 * (l : ℝ) + 1) * Real.sin ((2 * (l : ℝ) + 1) * θ)) :=
  FiniteRank.OddCoefficients.eval_dθ_of_eq_sum _ _ _ _ _ (eval_pressureTrig_eq_sum B)
    (fun (l : Fin L) t ↦ FiniteRank.hasDerivAt_cosMode l t) β θ

/-- The Laurent row of `-(2l+1) sin ((2l+1)θ)` has this series, at every `θ`. -/
theorem laurentSin_pressureDerivLaurent (l : Fin L) (θ : ℝ) :
    laurentSin (2 * L) (pressureDerivLaurent L l) θ =
      -(2 * (l : ℝ) + 1) * Real.sin ((2 * (l : ℝ) + 1) * θ) := by
  have hl := l.isLt
  rw [pressureDerivLaurent, laurentSin_sinLaurent (by omega)]
  push_cast
  ring_nf

/-- **The radial pressure row**: its cosine series is the radial component
`(sin β cos β ∂_β P - sin² β P) / s` of the weighted gradient of the stored pressure. -/
theorem laurentCos_pressureGradientRow_zero (β θ : ℝ) :
    laurentCos (2 * L) (pressureGradientRow B 0 β) θ =
      1 / B.scale * (Real.sin β * Real.cos β * B.firstColumn.pressureTrig.dβ.eval β θ -
        Real.sin β ^ 2 * B.firstColumn.pressureTrig.eval β θ) := by
  change laurentCos (2 * L) ((1 / B.scale) • rowCombination (fun l ↦
    Real.sin β * Real.cos β * columnSum B.pressure evenModeDeriv l β -
      Real.sin β ^ 2 * columnSum B.pressure evenMode l β) (pressureLaurent L)) θ = _
  rw [Determinant.laurentCos_smul', laurentCos_rowCombination, eval_pressureTrig_eq_sum,
    eval_dβ_pressureTrig_eq_sum]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun l _ ↦ by rw [laurentCos_pressureLaurent]; ring

/-- **The polar pressure row**: its sine series is the polar component `∂_θ P / s` of the
weighted gradient of the stored pressure. -/
theorem laurentSin_pressureGradientRow_one (β θ : ℝ) :
    laurentSin (2 * L) (pressureGradientRow B 1 β) θ =
      1 / B.scale * B.firstColumn.pressureTrig.dθ.eval β θ := by
  change laurentSin (2 * L) ((1 / B.scale) • rowCombination
    (fun l ↦ columnSum B.pressure evenMode l β) (pressureDerivLaurent L)) θ = _
  rw [Determinant.laurentSin_smul', laurentSin_rowCombination, eval_dθ_pressureTrig_eq_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun l _ ↦ by rw [laurentSin_pressureDerivLaurent]

/-- **The azimuthal pressure row** is the zero row: its sine series is zero. -/
theorem laurentSin_pressureGradientRow_two (β θ : ℝ) :
    laurentSin (2 * L) (pressureGradientRow B 2 β) θ = 0 := by
  change laurentSin (2 * L) (0 : ℕ → ℝ) θ = 0
  simp [laurentSin]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
