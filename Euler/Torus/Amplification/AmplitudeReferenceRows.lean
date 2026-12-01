/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplitudeReferenceRows.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.MovingAmplitudeCoefficients

/-!
# The amplitude matrix as a polynomial in scaled inputs, and its reference value

After two entries of each gradient are multiplied by the shear ratio `S` and one is divided by it,
the coefficient matrix of the amplitude equations is a polynomial in the scaled entries, the wave
coordinates `X, Q, Z` and `1/S`, `1/Z`, `1/(X² + Q²/S² + Z²)`.
`TorusEuler.MovingAmplitude.scaledMatrix_eq` is this identity between `scaledMatrix` and
`rawMatrix`, for `S, Z ≠ 0`. `TorusEuler.MovingAmplitude.scaledMatrix_reference` evaluates the
polynomial at the reference point as `referenceMatrix ε τ`, and
`Euler.Torus.Amplification.AmplitudePolynomialBounds` uses both to write the error matrix as a
difference of two values of one polynomial.

## Motivation

The proof of Lemma 2.3 of the paper (Section 2.2) evaluates the coefficient matrix `N` of the
amplitude equations of a new wave at the reference values of the wave vector and of the gradient,
and finds the matrix of the reference system (2.6). Which entries of the gradient must be scaled
by the shear ratio `S` so that `N` becomes a polynomial in bounded quantities, and what is its
value at the reference point? This module answers both. The reference system is the model whose
growing solution gives the gain of every later wave in the proof of Theorem 1.1.

## The idea

In the frame `(E₁, E₂, E₃)` of the preceding wave and in normalized time, the gradient seen by
the new wave is the older gradient `B` plus a shear of size about `S` in the entry `(2, 1)`, plus
errors. The entries are of very different sizes. The two couplings `B₁₂` and `B₃₂` are of order
`1/S`, and they enter `N` through the products `S B₁₂` and `S B₃₂`. The shear entry is of order
`S`, and it enters through its quotient by `S`. After this scaling all entries are bounded, and
each entry of `N` is a polynomial in them, in the coordinates `X, Q, Z` of the wave vector, and in
the three reciprocals `1/S`, `1/Z` and `1/m`, where `m = X² + Q²/S² + Z²`.

The reference point is the limit of an infinitely strong shear with constant couplings:
`S B₁₂ = 1/2`, `S B₃₂ = ε/2`, scaled shear entry `1`, all other entries zero, wave vector
`(X, Q, Z) = (x, -ετ, 1)` with `x = ετ²/2`, `1/S = 0`, `1/Z = 1` and `1/m = s² = 1/(1 + x²)`.
There the two pressure polynomials are `F_U = ετ` and `F_V = (x + ε)/2`, and the matrix has the
rows `(-2ετxs², s²(1 - εx))` and `(1, 0)`. The second entry of the first row is
`1 - x(x + ε)s²`, which equals `s²(1 - εx)` because `s²(1 + x²) = 1`. This is the coefficient
matrix of (2.6).

Lean numbers the vectors of the frame from zero, so the entry `B₁₂` of the paper is `A 0 1`, the
entry `B₃₂` is `A 2 1` and the shear entry `(2, 1)` is `A 1 0`.

## Main results

* **definition** `TorusEuler.MovingAmplitude.scaledEntries`: the entries of a gradient with
  `A 0 1` and `A 2 1` multiplied by `S` and `A 1 0` divided by `S`.
* **definition** `TorusEuler.MovingAmplitude.scaledMatrix`: the four entries of the amplitude
  matrix as polynomials, over any commutative ring, in the scaled entries of the older gradient
  and of the full gradient, in `X, Q, Z`, and in three inputs that stand for `1/S`, `1/Z`, `1/m`.
* **lemma** `TorusEuler.MovingAmplitude.scaledMatrix_eq`: for all real entries and all real
  `X, Q, Z, S` with `S ≠ 0` and `Z ≠ 0`, the polynomial at the scaled entries and at `1/S`, `1/Z`,
  `1/m` is the coefficient matrix `rawMatrix` of the amplitude equations.
* **definition** `TorusEuler.MovingAmplitude.referenceScaledOlderEntries` and
  `TorusEuler.MovingAmplitude.referenceScaledStrainEntries`: the reference values of the scaled
  entries of the older gradient and of the full gradient.
* **lemma** `TorusEuler.MovingAmplitude.scaledPressure_reference`: for all real `ε` and `τ`, at
  the reference point `F_U = ετ`, `F_V = (x + ε)/2` and `m = 1 + x²`.
* **lemma** `TorusEuler.MovingAmplitude.scaledMatrix_reference`: for all real `ε` and `τ`, the
  polynomial at the reference point is `referenceMatrix ε τ`, the matrix of (2.6).

## Relations

The matrix `TorusEuler.MovingAmplitude.rawMatrix`, the pressure coefficients
`TorusEuler.MovingAmplitude.pressureU` and `TorusEuler.MovingAmplitude.pressureV`, the number
`TorusEuler.MovingAmplitude.normFactor` and `TorusEuler.MovingAmplitude.referenceMatrix` are
defined in `Euler.Torus.Amplification.MovingAmplitudeCoefficients`, where the amplitude equations
are derived. The reference quantities `x`, `s` and the two coefficients of (2.6) are
`TorusEuler.ReferenceRiccati.x`, `TorusEuler.ReferenceRiccati.s`,
`TorusEuler.ReferenceRiccati.damping` and `TorusEuler.ReferenceRiccati.driving`.

`Euler.Torus.Amplification.AmplitudeScaledStrainBounds` bounds the scaled entries and their
distance from the reference entries. `Euler.Torus.Amplification.AmplitudePolynomialBounds` uses
`scaledMatrix_eq` and `scaledMatrix_reference` to write the error matrix of Lemma 2.3 as a
difference of two values of one polynomial
(`TorusEuler.MovingAmplitude.errorOperator_le_of_scaled_input_bounds`).
`Euler.Torus.Amplification.GrowingCouplingComparison` uses the scaled entries for the couplings
of the new frame.

## What stays open

The module contains identities only. That the inputs of a wave are bounded and close to the
reference point is proved in `Euler.Torus.Amplification.AmplitudeScaledStrainBounds` and
`Euler.Torus.Amplification.AmplitudeDenominatorBounds`, from the bounds on the gradient and on the
wave vector. The reference point is a limit: `1/S = 0` is not the value of any wave.
-/

@[expose] public section

namespace TorusEuler.MovingAmplitude

noncomputable section

/-- Put the three rescaled strain entries in their original matrix positions.

The result has the entries of `A`, with `A 0 1` and `A 2 1` multiplied by `S` and `A 1 0` divided
by `S`. In the numbering of the paper these are the two couplings `B₁₂` and `B₃₂`, which are of
order `1/S`, and the shear entry `(2, 1)`, which is of order `S`. After the scaling all entries of
the gradient are bounded on the window of Lemma 2.3, and the amplitude matrix is a polynomial in
them (`scaledMatrix_eq`). -/
def scaledEntries (A : Entries) (S : ℝ) : Entries :=
  !![A 0 0, S * A 0 1, A 0 2;
     A 1 0 / S, A 1 1, A 1 2;
     A 2 0, S * A 2 1, A 2 2]

/-- The number `m = X² + Q²/S² + Z²` of (2.3) as a polynomial in `X`, `Q`, `Z` and `invS`, which
stands for `1/S`. The squared length of the wave vector is `λ² m`. -/
def scaledNormFactor (X Q Z invS : ℝ) : ℝ :=
  X ^ 2 + Q ^ 2 * invS ^ 2 + Z ^ 2

/-- The pressure coefficient of `U` in the proof of Lemma 2.3 (written `F` with the index `U`
there) as a polynomial, over any commutative ring, in the scaled entries `A` of the gradient, the
coordinates `X, Q, Z` of the wave vector and the inputs `invS`, `invZ` that stand for `1/S` and
`1/Z`. The pressure term of the amplitude equations is a multiple of `F_U U + F_V V`. -/
def scaledPressureU {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) (X Q Z invS invZ : R) : R :=
  X * (-A 0 0 + A 0 2 * X * invZ) +
    Q * (-A 1 0 + A 1 2 * invS * X * invZ) +
    Z * (-A 2 0 + A 2 2 * X * invZ)

/-- The pressure coefficient of `V` in the proof of Lemma 2.3 (written `F` with the index `V`
there) as a polynomial in the same inputs as `scaledPressureU`. -/
def scaledPressureV {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) (X Q Z invS invZ : R) : R :=
  X * (A 0 1 - A 0 2 * Q * invZ) +
    Q * (A 1 1 - A 1 2 * invS * Q * invZ) +
    Z * (A 2 1 - A 2 2 * Q * invZ)

/-- At the scaled entries of a gradient and at `1/S`, `1/Z`, the polynomial `scaledPressureU` is
the pressure coefficient `pressureU` of the amplitude equations. -/
theorem scaledPressureU_eq (A : Entries) (X Q Z S : ℝ) :
    scaledPressureU (scaledEntries A S) X Q Z S⁻¹ Z⁻¹ = pressureU A X Q Z S := by
  simp only [scaledPressureU, pressureU, scaledEntries, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
  ring

/-- At the scaled entries of a gradient and at `1/S`, `1/Z`, the polynomial `scaledPressureV` is
the pressure coefficient `pressureV` of the amplitude equations. -/
theorem scaledPressureV_eq (A : Entries) (X Q Z S : ℝ) :
    scaledPressureV (scaledEntries A S) X Q Z S⁻¹ Z⁻¹ = pressureV A X Q Z S := by
  simp only [scaledPressureV, pressureV, scaledEntries, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]

/-- The amplitude rows are polynomials in the scaled entries, wave coordinates
and reciprocals. At a physical state, the final three inputs are (S^{-1}),
(Z^{-1}) and (m^{-1}).

The inputs are the scaled entries `b` of the older gradient, the scaled entries `A` of the full
gradient, the coordinates `X, Q, Z` and three inputs `invS`, `invZ`, `invM`. The definition is
over any commutative ring, so that the four entries can also be read as polynomials in formal
variables; `polynomial_eval_bound` is applied to them in this form. `scaledMatrix_eq` identifies
the value at a state of the wave with the coefficient matrix of the amplitude equations, and
`scaledMatrix_reference` computes the value at the reference point. -/
def scaledMatrix {R : Type*} [CommRing R] (b A : Fin 3 → Fin 3 → R)
    (X Q Z invS invZ invM : R) : Matrix (Fin 2) (Fin 2) R :=
  let fu := scaledPressureU A X Q Z invS invZ
  let fv := scaledPressureV A X Q Z invS invZ
  !![-A 0 0 + (A 0 2 + b 0 2) * X * invZ - 2 * X * fu * invM,
     A 0 1 + b 0 1 - (A 0 2 + b 0 2) * Q * invZ - 2 * X * fv * invM;
     A 1 0 - b 0 1 * invS ^ 2 - (A 1 2 + b 2 1 * invS) * invS * X * invZ +
       2 * Q * fu * invS ^ 2 * invM,
     -A 1 1 + (A 1 2 + b 2 1 * invS) * invS * Q * invZ + 2 * Q * fv * invS ^ 2 * invM]

/-- For all real entries `b`, `A` and all real `X, Q, Z, S` with `S ≠ 0` and `Z ≠ 0`, the
polynomial `scaledMatrix` at the scaled entries of `b` and `A` and at `1/S`, `1/Z`, `1/m` is the
coefficient matrix `rawMatrix b A X Q Z S` of the amplitude equations, where
`m = X² + Q²/S² + Z²`. So this matrix is a polynomial in quantities that are bounded on the window
of Lemma 2.3, which is what `errorOperator_le_of_scaled_input_bounds` uses. The proof clears the
denominators in each of the four entries. -/
theorem scaledMatrix_eq (b A : Entries) (X Q Z S : ℝ) (hS : S ≠ 0) (hZ : Z ≠ 0) :
    scaledMatrix (scaledEntries b S) (scaledEntries A S) X Q Z S⁻¹ Z⁻¹
      (normFactor X Q Z S)⁻¹ = rawMatrix b A X Q Z S := by
  have hM : normFactor X Q Z S ≠ 0 := by
    unfold normFactor
    have := sq_pos_of_ne_zero hZ
    positivity
  unfold scaledMatrix rawMatrix
  simp only [scaledPressureU_eq, scaledPressureV_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [scaledEntries, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp

/-- The reference values of the scaled entries of the older gradient: `1/2` for `S B₁₂`, `ε/2`
for `S B₃₂`, and zero for the other seven entries. These are the values for constant couplings
`B₁₂ = ν` and `B₃₂ = η = ε ν` in normalized time, since `S ν / r = 1/2` for the rate
`r = √(2 σ ν)` and the shear ratio `S = σ / r`. -/
def referenceScaledOlderEntries (ε : ℝ) : Entries :=
  !![0, 1 / 2, 0; 0, 0, 0; 0, ε / 2, 0]

/-- The reference values of the scaled entries of the full gradient: those of the older gradient
(`referenceScaledOlderEntries`) and the value `1` for the shear entry, the entry `(2, 1)` of the
paper divided by `S`. -/
def referenceScaledStrainEntries (ε : ℝ) : Entries :=
  !![0, 1 / 2, 0; 1, 0, 0; 0, ε / 2, 0]

open ReferenceRiccati (x s s_sq_mul damping driving)

/-- The three reference values in the pressure part of Lemma 2.3.

For all real `ε` and `τ`, at the reference entries, at the wave vector `(x, -ε τ, 1)` with
`x = ε τ²/2`, and with `0` and `1` in the places of `1/S` and `1/Z`: the pressure polynomials
are `F_U = ε τ` and `F_V = (x + ε)/2`, and the norm factor is `m = 1 + x²`. These values are
substituted into the amplitude matrix in `scaledMatrix_reference`. -/
theorem scaledPressure_reference (ε τ : ℝ) :
    scaledPressureU (referenceScaledStrainEntries ε) (x ε τ) (-ε * τ) 1 0 1 = ε * τ ∧
    scaledPressureV (referenceScaledStrainEntries ε) (x ε τ) (-ε * τ) 1 0 1 = (x ε τ + ε) / 2 ∧
    scaledNormFactor (x ε τ) (-ε * τ) 1 0 = 1 + x ε τ ^ 2 := by
  constructor
  · norm_num [scaledPressureU, referenceScaledStrainEntries, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  constructor
  · norm_num [scaledPressureV, referenceScaledStrainEntries, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · simp [scaledNormFactor, add_comm]

/-- The limiting values of the scaled inputs give the matrix of (2.6).

For all real `ε` and `τ`, the polynomial `scaledMatrix` at the reference entries, at the wave
vector `(x, -ε τ, 1)` and with `0`, `1`, `s²` in the places of `1/S`, `1/Z`, `1/m` is
`referenceMatrix ε τ`, the matrix with the rows `(-2 ε τ x s², s² (1 - ε x))` and `(1, 0)`. So
the reference value of the coefficient matrix of the amplitude equations is the coefficient
matrix of the reference system, and the error matrix of Lemma 2.3 is a difference of two values of
one polynomial. The proof substitutes the values of `scaledPressure_reference` and uses
`s² (1 + x²) = 1` for the second entry of the first row. -/
theorem scaledMatrix_reference (ε τ : ℝ) :
    scaledMatrix (referenceScaledOlderEntries ε) (referenceScaledStrainEntries ε)
      (x ε τ) (-ε * τ) 1 0 1 (s ε τ ^ 2) = referenceMatrix ε τ := by
  obtain ⟨hU, hV, _⟩ := scaledPressure_reference ε τ
  unfold scaledMatrix referenceMatrix
  simp only [hU, hV]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [referenceScaledOlderEntries, referenceScaledStrainEntries, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, damping, driving] <;>
    ring_nf
  linear_combination -(s_sq_mul ε τ)

end

end TorusEuler.MovingAmplitude
