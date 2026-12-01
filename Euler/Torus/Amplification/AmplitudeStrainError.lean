/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplitudeStrainError.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.MovingAmplitudeCoefficients
import Core.Geometry.LineReflection

/-!
# The error term of the gradient changes the amplitude matrix by at most `6 S ‖E‖`

A new wave sees the gradient `B + S σratio E₂ ⊗ E₁ + E`: the older gradient, the shear of the
preceding wave and an error `E`. `TorusEuler.MovingAmplitude.norm_errorOperator_sub_strain_le` shows
that `E` changes the error operator of the amplitude equations by at most `6 S ‖E‖` in norm, for an
orthonormal frame, `S ≥ 1` and wave vector coordinates with `|x| ≤ S`, `|q| ≤ S`, `z ≥ 1/2`.
`Euler.Torus.Amplification.AmplitudePolynomialBounds` adds this to its bound for the gradient
without `E`.

## Motivation

The gradient seen by a new wave is `B + 𝐚ₚ ⊗ kₚ + E`: the older gradient, the gradient of the
preceding wave at the origin, and a matrix of errors `E` of which only the size is known. By how
much does `E` change the coefficient matrix of the amplitude equations in the scaled coordinates
(2.3)? This module carries the last paragraph of the proof of Lemma 2.3 of the paper
(Section 2.2). In the induction for Theorem 1.1 the matrix `E` holds the corrections and the
truncation error of the preceding step, so this estimate is what lets a later wave grow over an
approximate parent.

## The idea

In the amplitude equation the term `E` adds `-(Id - 2 k̂ ⊗ k̂) E 𝐚`, where `k̂ = k/|k|`. The
operator `Id - 2 k̂ ⊗ k̂` is a reflection, so this vector has the length of `E 𝐚`, which is at most
`‖E‖ |𝐚|`. The amplitude with coordinates `(U, V)` is
`𝐚 = -(U/S) E₁ + V E₂ + ((XU - QV)/(SZ)) E₃`. If `|X| ≤ S`, `|Q| ≤ S` and `Z ≥ 1/2`, its length
is at most `6 max(|U|, |V|)`. Reading the coordinates of a vector, `U = -S 𝐚·E₁` and `V = 𝐚·E₂`,
costs a factor `S ≥ 1`. So the coefficient matrix changes by an operator of norm at most
`6 S ‖E‖` on the pairs `(U, V)`. In normalized time the error (2.4) gives `‖E‖ ≤ δ/S`, and the
change is at most `6δ`.

## Main results

* **family** `TorusEuler.MovingAmplitude.norm_errorOperator_sub_strain_le`: for every orthonormal
  frame, all operators `B` and `E`, every `σratio` and all real `x, q, z, S` with `S ≥ 1`,
  `|x| ≤ S`, `|q| ≤ S` and `z ≥ 1/2`: the error operators of the gradients
  `B + S σratio E₂ ⊗ E₁ + E` and `B + S σratio E₂ ⊗ E₁`, at the wave vector coordinates
  `(x, q, z)`, differ by at most `6 S ‖E‖` in operator norm.

## Relations

The error operator `TorusEuler.MovingAmplitude.errorOperator`, the coefficient matrix
`TorusEuler.MovingAmplitude.rawMatrix` and the map `TorusEuler.MovingAmplitude.pairOperator` from
matrices to operators on pairs are defined in
`Euler.Torus.Amplification.MovingAmplitudeCoefficients`; the gradient is
`TorusEuler.MovingWaveVector.strain`. That the reflection keeps the norm is
`Core.norm_lineReflection`, which the proof on `ℝ³` and the first wave of this proof also use.
`TorusEuler.MovingAmplitude.errorOperator_le_on_normalized_window`
(`Euler.Torus.Amplification.AmplitudePolynomialBounds`) adds this estimate to the polynomial bound
for the gradient without `E`.

## What stays open

The operators are in normalized time: `E` is the error matrix divided by the growth rate `r`.
The bounds `|x| ≤ S`, `|q| ≤ S` and `z ≥ 1/2` on the wave vector are hypotheses. On a window of
length `T` the coordinates are at most `4T²`, and `4T² ≤ S` follows from `1/S ≤ 2δ` and the
smallness of `δ`; `errorOperator_le_on_normalized_window` checks this. The effect of `E` on the
wave vector is treated in
`Euler.Torus.Amplification.MovingCoordinateWaveVector`, and its effect on the couplings of the
new frame by `TorusEuler.GrowingCoupling.normalized_couplings_strain_error`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler.MovingAmplitude

open MovingWaveVector

noncomputable section

private def coordinateWave (e : Fin 3 → Space) (x q z S : ℝ) : Space :=
  x • e 0 + (q / S) • e 1 + z • e 2

private def coordinateAmplitude (e : Fin 3 → Space) (x q z S u v : ℝ) : Space :=
  (-u / S) • e 0 + v • e 1 + ((x * u - q * v) / (S * z)) • e 2

private def amplitudeProjection (e : Fin 3 → Space) (S : ℝ) (w : Space) : ℝ × ℝ :=
  (-S * ⟪e 0, w⟫_ℝ, ⟪e 1, w⟫_ℝ)

private theorem coordinateWave_inner {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (x q z S : ℝ) :
    ⟪e 0, coordinateWave e x q z S⟫_ℝ = x ∧
    ⟪e 1, coordinateWave e x q z S⟫_ℝ = q / S ∧
    ⟪e 2, coordinateWave e x q z S⟫_ℝ = z := by
  have h := orthonormal_iff_ite.mp he
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coordinateWave, inner_add_right, real_inner_smul_right, h, he.norm_eq_one]

private theorem norm_coordinateWave_sq {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (x q z S : ℝ) : ‖coordinateWave e x q z S‖ ^ 2 = normFactor x q z S := by
  obtain ⟨h₀, h₁, h₂⟩ := coordinateWave_inner he x q z S
  calc
    ‖coordinateWave e x q z S‖ ^ 2 =
      ⟪x • e 0 + (q / S) • e 1 + z • e 2, coordinateWave e x q z S⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      simp only [inner_add_left, real_inner_smul_left, h₀, h₁, h₂, normFactor]
      ring

private theorem coordinateAmplitude_strain_inner {e : Fin 3 → Space} (E : Space →L[ℝ] Space)
    (x q z S u v : ℝ) (i : Fin 3) :
    ⟪e i, E (coordinateAmplitude e x q z S u v)⟫_ℝ =
      (-u / S) * entry e E i 0 + v * entry e E i 1 +
        ((x * u - q * v) / (S * z)) * entry e E i 2 := by
  simp only [coordinateAmplitude, map_smul, map_add, inner_add_right,
    real_inner_smul_right, entry]

private theorem coordinatePressure {e : Fin 3 → Space} (E : Space →L[ℝ] Space)
    {x q z S u v : ℝ} (hS : S ≠ 0) (hz : z ≠ 0) :
    ⟪coordinateWave e x q z S, E (coordinateAmplitude e x q z S u v)⟫_ℝ =
      (pressureU (entry e E) x q z S * u + pressureV (entry e E) x q z S * v) / S := by
  simp only [coordinateWave, inner_add_left, real_inner_smul_left,
    coordinateAmplitude_strain_inner, pressureU, pressureV]
  field_simp
  ring

private theorem rawMatrix_zero_apply {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (E : Space →L[ℝ] Space) {x q z S u v : ℝ} (hS : S ≠ 0) (hz : z ≠ 0) :
    let k := coordinateWave e x q z S
    let w := E (coordinateAmplitude e x q z S u v)
    pairOperator (rawMatrix 0 (entry e E) x q z S) (u, v) =
      amplitudeProjection e S (-w + (2 * ⟪k, w⟫_ℝ / ‖k‖ ^ 2) • k) := by
  obtain ⟨h₀, h₁, _⟩ := coordinateWave_inner he x q z S
  have hm : normFactor x q z S ≠ 0 := by
    unfold normFactor
    have := sq_pos_of_ne_zero hz
    positivity
  dsimp only
  simp only [pairOperator_apply, amplitudeProjection, rawMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero, sub_zero,
    inner_add_right, inner_neg_right, real_inner_smul_right, h₀, h₁,
    coordinateAmplitude_strain_inner, coordinatePressure E hS hz, norm_coordinateWave_sq he]
  congr 1 <;> field_simp [hm] <;> ring

private theorem norm_coordinateAmplitude_le {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    {x q z S u v : ℝ} (hS : 1 ≤ S) (hx : |x| ≤ S) (hq : |q| ≤ S) (hz : 1 / 2 ≤ z) :
    ‖coordinateAmplitude e x q z S u v‖ ≤ 6 * ‖(u, v)‖ := by
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hz₀ : 0 < z := by linarith
  have hu : |u| ≤ ‖(u, v)‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (u, v)
  have hv : |v| ≤ ‖(u, v)‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le (u, v)
  have hfirst : |-u / S| ≤ ‖(u, v)‖ := by
    rw [abs_div, abs_neg, abs_of_pos hS₀]
    exact (div_le_iff₀ hS₀).mpr (hu.trans (le_mul_of_one_le_right (norm_nonneg _) hS))
  have hthird : |(x * u - q * v) / (S * z)| ≤ 4 * ‖(u, v)‖ := by
    rw [abs_div, abs_of_pos (mul_pos hS₀ hz₀)]
    apply (div_le_iff₀ (mul_pos hS₀ hz₀)).mpr
    calc
      |x * u - q * v| ≤ |x * u| + |q * v| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (x * u) (q * v)
      _ ≤ S * ‖(u, v)‖ + S * ‖(u, v)‖ := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hx hu (abs_nonneg _) hS₀.le)
          (mul_le_mul hq hv (abs_nonneg _) hS₀.le)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hz (mul_nonneg hS₀.le (norm_nonneg (u, v)))
        nlinarith
  calc
    ‖coordinateAmplitude e x q z S u v‖ ≤
        ‖(-u / S) • e 0‖ + ‖v • e 1‖ + ‖((x * u - q * v) / (S * z)) • e 2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = |-u / S| + |v| + |(x * u - q * v) / (S * z)| := by
      simp only [norm_smul, he.norm_eq_one, Real.norm_eq_abs, mul_one]
    _ ≤ 6 * ‖(u, v)‖ := by linarith

private theorem norm_amplitudeProjection_le {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    {S : ℝ} (hS : 1 ≤ S) (w : Space) : ‖amplitudeProjection e S w‖ ≤ S * ‖w‖ := by
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  have hi (i : Fin 3) : |⟪e i, w⟫_ℝ| ≤ ‖w‖ := by
    simpa only [he.norm_eq_one i, one_mul] using abs_real_inner_le_norm (e i) w
  simp only [amplitudeProjection, Prod.norm_def, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg hS₀, max_le_iff]
  exact ⟨mul_le_mul_of_nonneg_left (hi 0) hS₀,
    (hi 1).trans (le_mul_of_one_le_left (norm_nonneg _) hS)⟩

private theorem errorOperator_sub_strain (e : Fin 3 → Space) (B E : Space →L[ℝ] Space)
    (ε τ x q z S σratio : ℝ) :
    errorOperator ε τ (entry e B) (entry e (strain e B E S σratio)) x q z S -
      errorOperator ε τ (entry e B) (entry e (strain e B 0 S σratio)) x q z S =
      pairOperator (rawMatrix 0 (entry e E) x q z S) := by
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [sub_apply, errorOperator, pairOperator_apply, Prod.mk_sub_mk, Matrix.sub_apply,
    rawMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, pressureU, pressureV,
    Pi.zero_apply, entry, strain, add_apply, add_zero, inner_add_right, sub_zero,
    div_eq_mul_inv]
  congr 1 <;> ring

/-- The strain perturbation contributes at most `6 * S * ‖E‖` to the error
operator of Lemma 2.3. Here `E` is already divided by the time scale `r`.

Let `e` be an orthonormal frame, `B` and `E` operators, and let `S ≥ 1`, `|x| ≤ S`, `|q| ≤ S` and
`z ≥ 1/2`. Then the error operator of the gradient `strain e B E S σratio` and the error operator
of `strain e B 0 S σratio`, both at the wave vector coordinates `(x, q, z)`, differ by at most
`6 S ‖E‖` in the operator norm on pairs `(U, V)` with the maximum norm.
`errorOperator_le_on_normalized_window` uses this with `‖E‖ ≤ δ/S`, so that `E` costs `6 δ`. The
proof: the difference of the two operators sends `(U, V)` to the coordinates of the reflection
`-(Id - 2 k̂ ⊗ k̂) E 𝐚` of `E 𝐚`, where `𝐚` is the amplitude with coordinates `(U, V)`. The
reflection preserves the norm, `|𝐚| ≤ 6 |(U, V)|`, and reading the coordinates costs the factor
`S`. -/
theorem norm_errorOperator_sub_strain_le {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (B E : Space →L[ℝ] Space) {ε τ x q z S σratio : ℝ}
    (hS : 1 ≤ S) (hx : |x| ≤ S) (hq : |q| ≤ S) (hz : 1 / 2 ≤ z) :
    ‖errorOperator ε τ (entry e B) (entry e (strain e B E S σratio)) x q z S -
      errorOperator ε τ (entry e B) (entry e (strain e B 0 S σratio)) x q z S‖ ≤ 6 * S * ‖E‖ := by
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hz₀ : 0 < z := by linarith
  rw [errorOperator_sub_strain]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  rintro ⟨u, v⟩
  rw [rawMatrix_zero_apply he E hS₀.ne' hz₀.ne']
  exact (norm_amplitudeProjection_le he hS _).trans (by
    rw [Core.norm_lineReflection]
    calc
      _ ≤ S * (‖E‖ * ‖coordinateAmplitude e x q z S u v‖) :=
        mul_le_mul_of_nonneg_left (E.le_opNorm _) hS₀.le
      _ ≤ S * (‖E‖ * (6 * ‖(u, v)‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_coordinateAmplitude_le he hS hx hq hz)
            (norm_nonneg _)) hS₀.le
      _ = _ := by ring)

end

end TorusEuler.MovingAmplitude
