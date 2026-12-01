/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplitudePolynomialBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.AmplitudeDenominatorBounds
public import Euler.Torus.Amplification.AmplitudeScaledStrainBounds
public import Euler.Torus.Amplification.AmplitudeStrainError
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The error matrix of the amplitude equations is at most `C T^C δ` (Lemma 2.3)

Up to an error operator, the amplitude equations of a new wave agree with a reference system.
`TorusEuler.MovingAmplitude.errorOperator_le_on_normalized_window` gives `C` and `n`, the same for
every wave, such that its norm is at most `C Tⁿ δ` for normalized times `0 ≤ τ ≤ T`, under
hypotheses in terms of `δ` on the gradient, two couplings, the strength ratio and the wave vector.
The proof applies `TorusEuler.MovingAmplitude.polynomial_eval_bound`, a lemma on polynomials in a
box, to the 24 inputs of the coefficient matrix. `Euler.Torus.Amplification.Assembly` uses the
bound.

## Motivation

Lemma 2.3 of the paper (Section 2.2) says that the scaled amplitudes `(U, V)` of a new wave solve
the reference system (2.6) up to a matrix `𝓔(τ)` with `sup |𝓔| ≤ C T^C δ`, where `δ` is the error
(2.4) and `T` is the length of the window in normalized time. Why is this bound polynomial in `T`,
with constants that depend on nothing? This module proves the bound at one time, from bounds on
the gradient and on the wave vector. Lemma 2.5 uses it to compare a later wave with the reference
solution, and that comparison gives the gain of every later wave in the proof of Theorem 1.1.

## The idea

The coefficient matrix `N` of the amplitude equations is one fixed polynomial in finitely many
quantities: the entries, in the frame of the preceding wave and scaled by the shear ratio `S`, of
the older gradient and of the full gradient; the coordinates `X, Q, Z` of the wave vector; and
the reciprocals `1/S`, `1/Z`, `1/m`. The matrix of the reference system is the same polynomial at
the reference values of these quantities. A polynomial changes by at most `C Mⁿ d` between two
points of a box of radius `M ≥ 1` whose coordinates differ by at most `d`, and `C`, `n` depend
only on the polynomial. On the window every quantity is at most `4T²`, and every quantity is
within a multiple of `T⁸ δ` of its reference value. This proves the bound for a gradient without
the error term `E`. The term `E` changes the matrix by at most `6 S ‖E‖ ≤ 6δ`, by a separate
estimate. This is the argument of the proof of Lemma 2.3 in the paper, with the statement about
polynomials written out as a lemma.

## Main results

* **lemma** `TorusEuler.MovingAmplitude.polynomial_eval_bound`: for every polynomial `p` with real
  coefficients, in any set of variables, there are `C ≥ 0` and `n` such that for all `M ≥ 1`,
  `d ≥ 0` and all points `x`, `y` with `|x i| ≤ M`, `|y i| ≤ M` and `|x i - y i| ≤ d` for every
  variable `i`: `|p(x)| ≤ C Mⁿ` and `|p(x) - p(y)| ≤ C Mⁿ d`.
* **definition** `TorusEuler.MovingAmplitude.scaledAmplitudeInputs`: the 24 inputs of the amplitude
  matrix as one family of real numbers: nine scaled entries of the older gradient, nine of the
  full gradient, and the six scalars `X, Q, Z, 1/S, 1/Z, 1/m`.
* **lemma** `TorusEuler.MovingAmplitude.errorOperator_le_of_scaled_input_bounds`: there are `C ≥ 0`
  and `n` such that, for all real inputs with `S ≠ 0`, `Z ≠ 0`, `M ≥ 1` and `d ≥ 0`: if the 24
  actual inputs and the 24 reference inputs are at most `M` in absolute value and differ by at
  most `d`, then the error operator `𝓔` (`errorOperator`) has norm at most `C Mⁿ d`.
* **family** `TorusEuler.MovingAmplitude.errorOperator_le_on_normalized_window`: there are `C ≥ 0`
  and `n` such that, for every orthonormal frame, all operators `B` and `E` and all numbers with
  `T ≥ 2`, `0 ≤ τ ≤ T`, `0 ≤ ε ≤ 1`, `S ≥ 1`, `1/S ≤ 2δ`, `δ ≥ 0`, `120 δ T⁶ ≤ 1/2`,
  `|X - x| + |Q + ετ| + |Z - 1| ≤ 120 δ T⁶`, `‖B‖ ≤ δ`, `‖E‖ ≤ δ/S`, `|2S B₁₂ - 1| ≤ δ`,
  `|2S B₃₂ - ε| ≤ δ` and `|σratio - 1| ≤ 2Tδ`: the error operator of the gradient
  `B + S σratio E₂ ⊗ E₁ + E` at the coordinates `(X, Q, Z)` has norm at most `C Tⁿ δ`.

## Relations

The window theorem puts together the other modules of Lemma 2.3. The six scalars are bounded by
`TorusEuler.MovingAmplitude.amplitude_wave_scalar_box`
(`Euler.Torus.Amplification.AmplitudeDenominatorBounds`). The scaled entries are bounded by
`TorusEuler.MovingAmplitude.scaledEntries_abs_le_two`,
`TorusEuler.MovingAmplitude.referenceScaledEntries_abs_le_one`,
`TorusEuler.MovingAmplitude.scaledOlderStrainEntries_sub_ref_le` and
`TorusEuler.MovingAmplitude.scaledStrainEntries_sub_ref_le`
(`Euler.Torus.Amplification.AmplitudeScaledStrainBounds`). The matrix is a polynomial with the
right reference value by `TorusEuler.MovingAmplitude.scaledMatrix_eq` and
`TorusEuler.MovingAmplitude.scaledMatrix_reference`
(`Euler.Torus.Amplification.AmplitudeReferenceRows`). The term `E` is treated by
`TorusEuler.MovingAmplitude.norm_errorOperator_sub_strain_le`
(`Euler.Torus.Amplification.AmplitudeStrainError`). The operator `errorOperator` and the bound
`TorusEuler.MovingAmplitude.norm_pairOperator_le` are from
`Euler.Torus.Amplification.MovingAmplitudeCoefficients`.

`TorusEuler.MovingWaveVector.AmplificationWindow.matrixError_polynomial_bound`
(`Euler.Torus.Amplification.Assembly`) applies the window theorem along a wave and is the bound
of Lemma 2.3 that the later modules and `TorusEuler.PaperAffine.additiveComparison` use.

## What stays open

The constant `C` and the exponent `n` are produced by induction on the polynomial and are not
computed. The bounds on `B`, on `E`, on the two couplings and on the strength ratio are
hypotheses here: they are fields of `TorusEuler.MovingWaveVector.AmplificationWindow` and the
conclusion of `TorusEuler.MovingWaveVector.strengthRatio_bound`. The bound on the wave vector is
`TorusEuler.MovingWaveVector.moving_waveVector_polynomial_error`. The statements are pointwise in
time; no differential equation enters this module.
-/

@[expose] public section

namespace TorusEuler.MovingAmplitude

open MvPolynomial

/-- A fixed polynomial has polynomially bounded size and sensitivity on boxes
of radius at least one. The coefficient and exponent depend only on the
polynomial. In the amplitude rows, reciprocal quantities such as the
reciprocal wave-vector norm are treated as coordinates with separate bounds.

Precisely: for every polynomial `p` with real coefficients in variables indexed by `ι` there are
`C ≥ 0` and `n` such that, for all `M ≥ 1`, `d ≥ 0` and all points `x`, `y` whose coordinates are
at most `M` in absolute value and differ by at most `d`, `|p(x)| ≤ C Mⁿ` and
`|p(x) - p(y)| ≤ C Mⁿ d`. `errorOperator_le_of_scaled_input_bounds` applies it to the four
entries of the amplitude matrix. The proof is by induction on the polynomial: constants, sums,
and products with one variable. -/
theorem polynomial_eval_bound {ι : Type*} (p : MvPolynomial ι ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
      ∀ {M d : ℝ}, 1 ≤ M → 0 ≤ d → ∀ {x y : ι → ℝ},
        (∀ i, |x i| ≤ M) → (∀ i, |y i| ≤ M) → (∀ i, |x i - y i| ≤ d) →
        |eval x p| ≤ C * M ^ n ∧ |eval x p - eval y p| ≤ C * M ^ n * d := by
  induction p using MvPolynomial.induction_on with
  -- a constant: the size is `|a|` and the difference is zero
  | C a =>
    refine ⟨|a|, abs_nonneg _, 0, ?_⟩
    intro M d hM hd x y hx hy hxy
    constructor
    · simp
    · simpa using mul_nonneg (abs_nonneg a) hd
  -- a sum: add the two constants and the two exponents
  | add p q hp hq =>
    obtain ⟨C₁, hC₁, n₁, hp⟩ := hp
    obtain ⟨C₂, hC₂, n₂, hq⟩ := hq
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, n₁ + n₂, ?_⟩
    intro M d hM hd x y hx hy hxy
    obtain ⟨hpx, hpδ⟩ := hp hM hd hx hy hxy
    obtain ⟨hqx, hqδ⟩ := hq hM hd hx hy hxy
    have hpM := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (Nat.le_add_right n₁ n₂)) hC₁
    have hqM := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (Nat.le_add_left n₂ n₁)) hC₂
    simp only [map_add]
    constructor
    · calc
        |eval x p + eval x q| ≤ |eval x p| + |eval x q| := abs_add_le _ _
        _ ≤ C₁ * M ^ n₁ + C₂ * M ^ n₂ := add_le_add hpx hqx
        _ ≤ C₁ * M ^ (n₁ + n₂) + C₂ * M ^ (n₁ + n₂) := add_le_add hpM hqM
        _ = _ := by ring
    · rw [show eval x p + eval x q - (eval y p + eval y q) =
          (eval x p - eval y p) + (eval x q - eval y q) by ring]
      calc
        |(eval x p - eval y p) + (eval x q - eval y q)| ≤
            |eval x p - eval y p| + |eval x q - eval y q| := abs_add_le _ _
        _ ≤ C₁ * M ^ n₁ * d + C₂ * M ^ n₂ * d := add_le_add hpδ hqδ
        _ ≤ (C₁ * M ^ (n₁ + n₂)) * d + (C₂ * M ^ (n₁ + n₂)) * d :=
          add_le_add (mul_le_mul_of_nonneg_right hpM hd) (mul_le_mul_of_nonneg_right hqM hd)
        _ = _ := by ring
  -- a product with a variable: one more power of `M`, by the product rule for differences
  | mul_X p i hp =>
    obtain ⟨C, hC, n, hp⟩ := hp
    refine ⟨2 * C, by positivity, n + 1, ?_⟩
    intro M d hM hd x y hx hy hxy
    obtain ⟨hpx, hpδ⟩ := hp hM hd hx hy hxy
    have hpy := (hp hM hd hy hx (fun j => by rw [abs_sub_comm]; exact hxy j)).1
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    have hCM : 0 ≤ C * M ^ n := by positivity
    simp only [map_mul, eval_X]
    constructor
    · rw [abs_mul, pow_succ]
      calc
        |eval x p| * |x i| ≤ C * M ^ n * M :=
          mul_le_mul hpx (hx i) (abs_nonneg _) hCM
        _ ≤ (2 * C) * (M ^ n * M) := by nlinarith [mul_nonneg hCM hM₀]
    · rw [show eval x p * x i - eval y p * y i =
          (eval x p - eval y p) * x i + eval y p * (x i - y i) by ring]
      calc
        |(eval x p - eval y p) * x i + eval y p * (x i - y i)| ≤
            |eval x p - eval y p| * |x i| + |eval y p| * |x i - y i| := by
          simpa only [abs_mul] using abs_add_le ((eval x p - eval y p) * x i)
            (eval y p * (x i - y i))
        _ ≤ C * M ^ n * d * M + C * M ^ n * d :=
          add_le_add
            (mul_le_mul hpδ (hx i) (abs_nonneg _) (mul_nonneg hCM hd))
            (mul_le_mul hpy (hxy i) (abs_nonneg _) hCM)
        _ ≤ (2 * C) * M ^ (n + 1) * d := by
          rw [pow_succ]
          nlinarith [mul_nonneg (mul_nonneg hCM hd) (sub_nonneg.mpr hM)]

/-- The entries of the two scaled strains and the six scalar inputs to the
amplitude matrix. The scalar entries are $X,Q,Z,1/S,1/Z,1/m$ in that order. -/
abbrev ScaledAmplitudeIndex := (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ Fin 6)

/-- The inputs of the amplitude matrix as one family of real numbers indexed by
`ScaledAmplitudeIndex`: the entries `b` of the scaled older gradient, the entries `A` of the
scaled full gradient, and the six scalars `X, Q, Z, invS, invZ, invM`. At a state of the wave the
last three are `1/S`, `1/Z` and `1/m`. The amplitude matrix `scaledMatrix` is a polynomial in
these 24 numbers. -/
def scaledAmplitudeInputs (b A : Entries) (X Q Z invS invZ invM : ℝ) :
    ScaledAmplitudeIndex → ℝ :=
  Sum.elim (fun p => b p.1 p.2) (Sum.elim (fun p => A p.1 p.2) ![X, Q, Z, invS, invZ, invM])

private def matrixFromCoordinates {R : Type*} [CommRing R]
    (χ : ScaledAmplitudeIndex → R) : Matrix (Fin 2) (Fin 2) R :=
  scaledMatrix
    (fun i j => χ (.inl (i, j))) (fun i j => χ (.inr (.inl (i, j))))
    (χ (.inr (.inr 0))) (χ (.inr (.inr 1))) (χ (.inr (.inr 2)))
    (χ (.inr (.inr 3))) (χ (.inr (.inr 4))) (χ (.inr (.inr 5)))

private theorem matrixFromCoordinates_eq (b A : Entries) (X Q Z invS invZ invM : ℝ) :
    matrixFromCoordinates (scaledAmplitudeInputs b A X Q Z invS invZ invM) =
      scaledMatrix b A X Q Z invS invZ invM := rfl

private theorem eval_matrixFromCoordinates (χ : ScaledAmplitudeIndex → ℝ) (i j : Fin 2) :
    eval χ (matrixFromCoordinates X i j) = matrixFromCoordinates χ i j := by
  fin_cases i <;> fin_cases j <;>
    simp [matrixFromCoordinates, scaledMatrix, scaledPressureU, scaledPressureV, Fin.zero_eta,
      Fin.mk_one]

private theorem matrixFromCoordinates_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
      ∀ {M d : ℝ}, 1 ≤ M → 0 ≤ d → ∀ {x y : ScaledAmplitudeIndex → ℝ},
        (∀ k, |x k| ≤ M) → (∀ k, |y k| ≤ M) → (∀ k, |x k - y k| ≤ d) →
        ∀ i j, |matrixFromCoordinates x i j - matrixFromCoordinates y i j| ≤ C * M ^ n * d := by
  classical
  choose C hC n hbound using fun p : Fin 2 × Fin 2 =>
    polynomial_eval_bound (matrixFromCoordinates X p.1 p.2)
  let C₀ : ℝ := ∑ p, C p
  let n₀ : ℕ := Finset.univ.sup n
  refine ⟨C₀, Finset.sum_nonneg (fun p _ => hC p), n₀, ?_⟩
  intro M d hM hd x y hx hy hxy i j
  have h := (hbound (i, j) hM hd hx hy hxy).2
  simp only [eval_matrixFromCoordinates] at h
  have hC' : C (i, j) ≤ C₀ :=
    Finset.single_le_sum (f := C) (fun p _ => hC p) (Finset.mem_univ (i, j))
  have hn : n (i, j) ≤ n₀ := Finset.le_sup (f := n) (Finset.mem_univ (i, j))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hd)
  exact mul_le_mul hC' (pow_le_pow_right₀ hM hn) (by positivity) (by
    exact Finset.sum_nonneg (fun p _ => hC p))

/-- The raw error in Lemma 2.3 has polynomial sensitivity to changes in the
scaled inputs. To obtain the manuscript's bound, supply the uniform size and
comparison bounds for the wave coordinates, reciprocals and scaled entries.

There are `C ≥ 0` and `n` such that, for all real numbers and entries with `S ≠ 0`, `Z ≠ 0`,
`M ≥ 1` and `d ≥ 0`: if the 24 scaled inputs of the wave (`x` in the statement) and the 24
reference inputs (`y`: the reference entries and the scalars `ε τ²/2`, `-ε τ`, `1`, `0`, `1`,
`s²`) are at most `M` in absolute value and differ by at most `d`, then
`‖errorOperator ε τ b A X Q Z S‖` is at most `C Mⁿ d`. Here `errorOperator` is the difference
between the coefficient matrix of the amplitude equations and the matrix of the reference system
(2.6). `errorOperator_le_on_normalized_window` supplies the box and the distance. The proof applies
`polynomial_eval_bound` to the four entries of `scaledMatrix`, which equals the coefficient matrix
at the inputs of the wave (`scaledMatrix_eq`) and the reference matrix at the reference inputs
(`scaledMatrix_reference`). -/
theorem errorOperator_le_of_scaled_input_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
      ∀ {ε τ X Q Z S M d : ℝ} {b A : Entries}, S ≠ 0 → Z ≠ 0 → 1 ≤ M → 0 ≤ d →
        let x := scaledAmplitudeInputs (scaledEntries b S) (scaledEntries A S)
          X Q Z S⁻¹ Z⁻¹ (normFactor X Q Z S)⁻¹
        let y := scaledAmplitudeInputs (referenceScaledOlderEntries ε) (referenceScaledStrainEntries ε)
          (ReferenceRiccati.x ε τ) (-ε * τ) 1 0 1 (ReferenceRiccati.s ε τ ^ 2)
        (∀ k, |x k| ≤ M) → (∀ k, |y k| ≤ M) → (∀ k, |x k - y k| ≤ d) →
        ‖errorOperator ε τ b A X Q Z S‖ ≤ C * M ^ n * d := by
  obtain ⟨C, hC, n, hbound⟩ := matrixFromCoordinates_sub_le
  refine ⟨2 * C, by positivity, n, ?_⟩
  intro ε τ X Q Z S M d b A hS hZ hM hd x y hx hy hxy
  have herr := norm_pairOperator_le (N := rawMatrix b A X Q Z S - referenceMatrix ε τ)
    (d := C * M ^ n * d) (by positivity) (fun i j => by
      have h := hbound hM hd hx hy hxy i j
      simpa only [x, y, matrixFromCoordinates_eq, scaledMatrix_eq _ _ _ _ _ _ hS hZ,
        scaledMatrix_reference, Matrix.sub_apply] using h)
  unfold errorOperator
  convert herr using 1
  ring

open MovingWaveVector

/-- On the normalized time window of Lemma 2.3, the wave-coordinate bounds
and the small strain and relative coupling errors imply a polynomial bound
on the full amplitude error, with constants uniform in all wave data.

There are `C ≥ 0` and `n` such that the following holds for every orthonormal frame `e`, all
operators `B` (the older gradient) and `E` (the error), and all numbers. Let `T ≥ 2`,
`0 ≤ τ ≤ T`, `0 ≤ ε ≤ 1`, `S ≥ 1`, `1/S ≤ 2 δ`, `δ ≥ 0` and `120 δ T⁶ ≤ 1/2`. Let the coordinates
of the wave vector satisfy `|X - x| + |Q + ε τ| + |Z - 1| ≤ 120 δ T⁶`, and let `‖B‖ ≤ δ`,
`‖E‖ ≤ δ/S`, `|2 S B₁₂ - 1| ≤ δ`, `|2 S B₃₂ - ε| ≤ δ` and `|σratio - 1| ≤ 2 T δ`, where `B₁₂` and
`B₃₂` are `entry e B 0 1` and `entry e B 2 1`. Then the error operator of the gradient
`strain e B E S σratio`, which is `B + S σratio E₂ ⊗ E₁ + E`, has norm at most `C Tⁿ δ`. All
rates are in normalized time. This is the pointwise form of the bound `sup |𝓔| ≤ C T^C δ` of
Lemma 2.3; `AmplificationWindow.matrixError_polynomial_bound` applies it along a wave. The proof
bounds the operator with `E = 0` by `errorOperator_le_of_scaled_input_bounds` in the box of
radius `4 T²` with distance `1448 T⁸ δ`, and adds the contribution `6 S ‖E‖ ≤ 6 δ` of `E`
(`norm_errorOperator_sub_strain_le`). -/
theorem errorOperator_le_on_normalized_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ,
      ∀ {e : Fin 3 → Space}, Orthonormal ℝ e → ∀ (B E : Space →L[ℝ] Space)
        {ε τ X Q Z S T δ σratio : ℝ},
        2 ≤ T → 0 ≤ τ → τ ≤ T → 0 ≤ ε → ε ≤ 1 →
        1 ≤ S → S⁻¹ ≤ 2 * δ → 0 ≤ δ → 120 * δ * T ^ 6 ≤ 1 / 2 →
        |X - ReferenceRiccati.x ε τ| + |Q + ε * τ| + |Z - 1| ≤ 120 * δ * T ^ 6 →
        ‖B‖ ≤ δ → ‖E‖ ≤ δ / S →
        |2 * S * entry e B 0 1 - 1| ≤ δ → |2 * S * entry e B 2 1 - ε| ≤ δ →
        |σratio - 1| ≤ 2 * T * δ →
        ‖errorOperator ε τ (entry e B) (entry e (strain e B E S σratio)) X Q Z S‖ ≤
          C * T ^ n * δ := by
  obtain ⟨C, hC, n, hbound⟩ := errorOperator_le_of_scaled_input_bounds
  refine ⟨C * 4 ^ n * 1448 + 6, by positivity, 2 * n + 8, ?_⟩
  intro e he B E ε τ X Q Z S T δ σratio hT hτ₀ hτT hε₀ hε₁ hS hSinv hδ hsmall
    hclose hB hE h12 h32 hσ
  let b := entry e B
  let A := entry e (strain e B 0 S σratio)
  let M := 4 * T ^ 2
  let d := 1448 * T ^ 8 * δ
  -- `R` is the error operator of the full gradient, `R₀` the one of the gradient without `E`
  let R := errorOperator ε τ b (entry e (strain e B E S σratio)) X Q Z S
  let R₀ := errorOperator ε τ b A X Q Z S
  have hT₁ : 1 ≤ T := by linarith
  have hS₀ : 0 < S := by linarith
  have hT6 : T ≤ T ^ 6 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT₁ (show 1 ≤ (6 : ℕ) by decide)
  have hT8 : T ≤ T ^ 8 := by
    simpa only [pow_one] using pow_le_pow_right₀ hT₁ (show 1 ≤ (8 : ℕ) by decide)
  have hTδ : δ ≤ T * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT₁ hδ
  have hsmall' : 3 * T * δ ≤ 1 := by
    nlinarith only [hsmall, mul_le_mul_of_nonneg_right hT6 hδ]
  have hdiff : 3 * T * δ ≤ d := by
    dsimp only [d]
    nlinarith only [mul_le_mul_of_nonneg_right hT8 hδ, show 0 ≤ T ^ 8 * δ by positivity]
  have hM : 2 ≤ M := by dsimp only [M]; nlinarith [sq_nonneg (T - 1)]
  have hMS : M ≤ S := by
    have h := mul_le_mul_of_nonneg_left hSinv (show 0 ≤ M by positivity)
    have hT26 : T ^ 2 ≤ T ^ 6 := pow_le_pow_right₀ hT₁ (by decide)
    have h' : M * S⁻¹ ≤ 1 := h.trans (by
      dsimp only [M]
      nlinarith only [hsmall, mul_le_mul_of_nonneg_right hT26 hδ])
    simpa only [← div_eq_mul_inv, div_le_iff₀ hS₀, one_mul] using h'
  -- the six scalars and the scaled entries: sizes and distances from the reference values
  obtain ⟨hZ, hw, hwref, hwdiff⟩ :=
    amplitude_wave_scalar_box hT hτ₀ hτT hε₀ hε₁ hS hSinv hδ hsmall hclose
  have hstrainBox := scaledEntries_abs_le_two he B hε₀ hε₁ hδ hT₁ hS hB h12 h32 hσ hsmall'
  have hrefBox := referenceScaledEntries_abs_le_one hε₀ hε₁
  have hbold := scaledOlderStrainEntries_sub_ref_le he B hδ hS hB h12 h32
  have hA := scaledStrainEntries_sub_ref_le he B hδ hT₁ hS hB h12 h32 hσ
  -- without `E`: the polynomial bound in the box of radius `M` with distance `d`
  have hbare : ‖R₀‖ ≤ C * M ^ n * d := by
    apply hbound hS₀.ne' (by linarith) (by linarith) (by positivity)
    · rintro (⟨i, j⟩ | (⟨i, j⟩ | k))
      · exact (hstrainBox i j).1.trans hM
      · exact (hstrainBox i j).2.trans hM
      · exact hw k
    · rintro (⟨i, j⟩ | (⟨i, j⟩ | k))
      · exact (hrefBox i j).1.trans (by linarith)
      · exact (hrefBox i j).2.trans (by linarith)
      · exact hwref k
    · rintro (⟨i, j⟩ | (⟨i, j⟩ | k))
      · exact (hbold i j).trans ((show δ ≤ 3 * T * δ by linarith).trans hdiff)
      · exact (hA i j).trans hdiff
      · exact hwdiff k
  -- the term `E` changes the operator by at most `6 S ‖E‖ ≤ 6 δ`
  have hEpart : ‖R - R₀‖ ≤ 6 * δ := by
    calc
      _ ≤ 6 * S * ‖E‖ := norm_errorOperator_sub_strain_le he B E hS
        ((hw 0).trans hMS) ((hw 1).trans hMS) hZ
      _ ≤ 6 * S * (δ / S) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = 6 * δ := by field_simp
  -- add the two parts and write the result as a constant times a power of `T` times `δ`
  calc
    ‖R‖ = ‖(R - R₀) + R₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖R - R₀‖ + ‖R₀‖ := norm_add_le _ _
    _ ≤ 6 * δ + C * M ^ n * d := add_le_add hEpart hbare
    _ = 6 * δ + (C * 4 ^ n * 1448) * T ^ (2 * n + 8) * δ := by
      dsimp only [M, d]
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ (C * 4 ^ n * 1448 + 6) * T ^ (2 * n + 8) * δ := by
      nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ hT₁ (n := 2 * n + 8)) hδ]

end TorusEuler.MovingAmplitude
