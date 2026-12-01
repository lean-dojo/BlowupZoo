/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TorusLerayModes.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TorusFourier

/-!
# The Leray projection and the inverse Laplacian on Fourier modes

On the mode `e^{2πi k·x}` the derivative `∂ᵢ` is multiplication by `2πi kᵢ`, so the Leray projection
and the pressure solve `Δ⁻¹ div` act mode by mode through symbols, which we define here.
`TorusEuler.lerayMode_eq_sub_gradient`: for every `k ∈ ℤ³`, the Leray symbol `a - (k·a/|k|²) k` is
`a` minus the gradient symbol of `pressureCorrectionMode k a`, the symbol of `Δ⁻¹ div`. On
trigonometric polynomials `TorusEuler.complexLaplacian_lift_pressureCorrectionMode` gives
`Δq = div v` for the pressure correction `q` of `v`, which
`Euler.Torus.Fourier.TruncatedParentPoissonPressure` uses, and
`Euler.Torus.Endpoint.PeriodicLerayReal` uses the symbol identity.

## Motivation

What do the Leray projection `ℙ` and the pressure solve `Δ⁻¹ div` do to a single Fourier mode of the
unit torus? Proposition 5.11 of the paper chooses the pressure of the truncated velocity as the
function of mean zero with `Δp = -tr((∇u)²)` and writes its residual with `ℙ` in equation (5.58),
and Appendix A uses the symbol of `ℙ`. This module gives the symbols in the conventions of the paper
for the unit torus and checks them on trigonometric polynomials, so that the later modules can build
these operators mode by mode.

## The idea

On the mode `e^{2πi k·x}` the derivative `∂ᵢ` is multiplication by `2πi kᵢ`. So the divergence of a
vector mode with coefficient `a` has coefficient `2πi k·a`, the gradient of a scalar mode with
coefficient `b` has coefficient `2πi k b`, and the Laplacian multiplies by `-(2π)²|k|²`. For `k ≠ 0`
the Laplacian is inverted by division. At `k = 0` the inverse is set to zero, which normalizes the
pressure to mean zero. The Leray projection removes from `a` its component along `k`, giving
`a - (k·a/|k|²) k`, and it is the identity at `k = 0`. This is `a` minus the gradient of the
pressure `Δ⁻¹ div a`. Division by zero is zero in Lean, so the formulas hold at the zero frequency
without a separate case. On a finite sum of modes the identities hold term by term, and the integral
over the cell picks out the zero mode.

## Main results

* **definition** `TorusEuler.lerayMode`: the symbol of the Leray projection on `ℂ³`,
  `a ↦ a - (k·a/|k|²) k`, the identity for `k = 0`.
* **definition** `TorusEuler.inverseLaplacianMode`: the symbol `(-(2π)²|k|²)⁻¹` of the inverse
  Laplacian, zero for `k = 0`.
* **definition** `TorusEuler.pressureCorrectionMode`: the symbol of `Δ⁻¹ div`, the scalar whose
  gradient the Leray projection subtracts.
* **lemma** `TorusEuler.lerayMode_eq_sub_gradient`: for every `k ∈ ℤ³` and every `a ∈ ℂ³`, the Leray
  symbol of `a` is `a` minus the gradient symbol of its pressure correction.
* **lemma** `TorusEuler.complexGradient_lift_finiteFourierSum`: for every scalar trigonometric
  polynomial, the gradient of its lift is the vector trigonometric polynomial with coefficients
  `2πi k a k`.
* **lemma** `TorusEuler.complexLaplacian_lift_inverseLaplacianMode`: for every scalar trigonometric
  polynomial, the Laplacian of its mode-wise inverse Laplacian is the polynomial without its zero
  mode.
* **lemma** `TorusEuler.complexLaplacian_lift_pressureCorrectionMode`: for every vector
  trigonometric polynomial `v`, the pressure correction `q` satisfies `Δq = div v`.
* **lemma** `TorusEuler.integral_lift_pressureCorrectionMode`: that pressure correction has integral
  zero over the centered cell.

## Relations

The module uses `fourierDerivativeSymbol`, `finiteFourierSum`,
`fderiv_lift_finiteFourierSum_single`, `mFourierCoeff_finiteFourierSum` and
`fourierCoeff_eq_centeredCell` of `Euler.Torus.Fourier.TorusFourier`.
`Euler.Torus.Fourier.PeriodicMultiplierBounds` identifies `lerayMode` with the orthogonal projection
onto the vectors perpendicular to `k`. `Euler.Torus.Endpoint.PeriodicLerayReal` uses
`lerayMode_eq_sub_gradient` to show that the part removed by the projection is a pressure gradient,
and `Euler.Torus.Endpoint.PressureRecovery` uses `integral_lift_pressureCorrectionMode` and
`complexGradient_lift_finiteFourierSum` for that pressure. In this folder,
`Euler.Torus.Fourier.PressureHessianMultiplier` uses `laplacianMode`, `inverseLaplacianMode` and
`divergenceMode_gradientMode` for the Hessian of the pressure, and
`Euler.Torus.Fourier.TruncatedParentPoissonPressure` uses
`complexLaplacian_lift_pressureCorrectionMode` for the pressure of the truncated velocity. The
operators `complexDivergence`, `complexGradient` and `complexLaplacian` are used again in
`Euler.Torus.Limit.PeriodicEulerPressurePoisson`.

## What stays open

The identities are for finite sums of modes only. The module proves no bound and says nothing about
the convergence of Fourier series. The projection on `L²` is in
`Euler.Torus.Endpoint.PeriodicLerayL2`, and its bounds in Hölder norms are in the folder `Endpoint`
and in `Euler.Torus.Fourier.PeriodicLerayHolderLift`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus

namespace TorusEuler

noncomputable section

/-- Coefficient vectors of complex vector modes: `ℂ³`, as functions on `Fin 3`. -/
abbrev ComplexVec3 := Fin 3 → ℂ

/-- The integer wave vector as a complex coordinate vector. -/
def complexFrequency (k : Fin 3 → ℤ) : ComplexVec3 := fun i => (k i : ℂ)

/-- Its squared Euclidean length. -/
def frequencyNormSq (k : Fin 3 → ℤ) : ℝ := ∑ i, (k i : ℝ) ^ 2

/-- The contraction with the real wave vector, extended complex-linearly. -/
def frequencyContraction (k : Fin 3 → ℤ) (a : ComplexVec3) : ℂ :=
  ∑ i, complexFrequency k i * a i

/-- The squared length of a nonzero integer frequency is positive. -/
theorem frequencyNormSq_pos {k : Fin 3 → ℤ} (hk : k ≠ 0) : 0 < frequencyNormSq k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hki : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hki⟩

/-- The contraction with the zero frequency vanishes. -/
@[simp] theorem frequencyContraction_zero (a : ComplexVec3) : frequencyContraction 0 a = 0 := by
  simp [frequencyContraction, complexFrequency]

/-- The contraction of a frequency with itself is its squared length. -/
@[simp] theorem frequencyContraction_complexFrequency (k : Fin 3 → ℤ) :
    frequencyContraction k (complexFrequency k) = (frequencyNormSq k : ℂ) := by
  simp [frequencyContraction, complexFrequency, frequencyNormSq, pow_two]

/-- The symbol of the Leray projection at the frequency `k`: `lerayMode k a = a - (k·a/|k|²) k` for
`a ∈ ℂ³`, the part of `a` perpendicular to `k`. Leray's symbol acts as the identity on the zero
frequency: in the formula the length denominator has inverse zero at that frequency.
`Euler.Torus.Fourier.PeriodicMultiplierBounds` identifies it with the orthogonal projection onto the
vectors perpendicular to `k`, and the folder `Endpoint` builds the projection of fields from it. -/
def lerayMode (k : Fin 3 → ℤ) (a : ComplexVec3) : ComplexVec3 :=
  a - (frequencyContraction k a / (frequencyNormSq k : ℂ)) • complexFrequency k

/-- At the zero frequency the Leray symbol is the identity. -/
@[simp] theorem lerayMode_zero (a : ComplexVec3) : lerayMode 0 a = a := by
  simp [lerayMode]

/-- The symbol of the sum of second coordinate derivatives. -/
def laplacianMode (k : Fin 3 → ℤ) : ℂ :=
  -((2 * (Real.pi : ℂ)) ^ 2 * (frequencyNormSq k : ℂ))

/-- The symbol of the inverse Laplacian: `(-(2π)²|k|²)⁻¹` at a nonzero frequency, and zero at the
zero frequency, so that the constant part of the pressure is set to zero.
`Euler.Torus.Fourier.PressureHessianMultiplier` uses it for the Hessian of the pressure. -/
def inverseLaplacianMode (k : Fin 3 → ℤ) : ℂ := (laplacianMode k)⁻¹

/-- The Laplacian symbol vanishes at the zero frequency. -/
@[simp] theorem laplacianMode_zero : laplacianMode 0 = 0 := by
  simp [laplacianMode, frequencyNormSq]

/-- The inverse Laplacian symbol is zero at the zero frequency. -/
@[simp] theorem inverseLaplacianMode_zero : inverseLaplacianMode 0 = 0 := by
  simp [inverseLaplacianMode]

/-- The Laplacian symbol does not vanish at a nonzero frequency. -/
theorem laplacianMode_ne_zero {k : Fin 3 → ℤ} (hk : k ≠ 0) : laplacianMode k ≠ 0 := by
  have hnorm : (frequencyNormSq k : ℂ) ≠ 0 := by
    exact_mod_cast (frequencyNormSq_pos hk).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi)) hnorm)

/-- The product of the Laplacian symbol and the inverse Laplacian symbol is one at a nonzero
frequency and zero at the zero frequency. -/
theorem laplacianMode_mul_inverseLaplacianMode (k : Fin 3 → ℤ) :
    laplacianMode k * inverseLaplacianMode k = if k = 0 then 0 else 1 := by
  classical
  by_cases hk : k = 0
  · simp [hk]
  · simp [inverseLaplacianMode, hk, laplacianMode_ne_zero hk]

/-- The symbol of the complex-linear divergence on a vector mode. -/
def divergenceMode (k : Fin 3 → ℤ) (a : ComplexVec3) : ℂ :=
  ∑ i, fourierDerivativeSymbol k i * a i

/-- The symbol of the gradient applied to a scalar mode. -/
def gradientMode (k : Fin 3 → ℤ) (b : ℂ) : ComplexVec3 :=
  fun i => fourierDerivativeSymbol k i * b

/-- The divergence symbol is `2πi` times the contraction with the frequency: `2πi k·a`. -/
theorem divergenceMode_eq (k : Fin 3 → ℤ) (a : ComplexVec3) :
    divergenceMode k a = (2 * (Real.pi : ℂ) * Complex.I) * frequencyContraction k a := by
  simp only [divergenceMode, frequencyContraction, complexFrequency, fourierDerivativeSymbol,
    Finset.mul_sum, mul_assoc]

/-- The divergence symbol vanishes at the zero frequency. -/
@[simp] theorem divergenceMode_zero (a : ComplexVec3) : divergenceMode 0 a = 0 := by
  rw [divergenceMode_eq, frequencyContraction_zero, mul_zero]

/-- On each mode the divergence of the gradient is the Laplacian: the two symbols multiply to
`-(2π)²|k|²`. -/
theorem divergenceMode_gradientMode (k : Fin 3 → ℤ) (b : ℂ) :
    divergenceMode k (gradientMode k b) = laplacianMode k * b := by
  unfold divergenceMode gradientMode laplacianMode frequencyNormSq
  push_cast
  rw [← neg_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fourierDerivativeSymbol]
  calc
    _ = ((2 * (Real.pi : ℂ)) ^ 2 * Complex.I ^ 2 * (k i : ℂ) ^ 2) * b := by ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- The symbol of `Δ⁻¹ div`: the coefficient of the scalar mode whose gradient is subtracted in the
Leray projection (`lerayMode_eq_sub_gradient`). For a vector coefficient `a` at the frequency `k` it
is `inverseLaplacianMode k * divergenceMode k a`, and it vanishes at `k = 0`. It gives the pressure
of mean zero in `Euler.Torus.Endpoint.PressureRecovery` and in
`Euler.Torus.Fourier.TruncatedParentPoissonPressure`. -/
def pressureCorrectionMode (k : Fin 3 → ℤ) (a : ComplexVec3) : ℂ :=
  inverseLaplacianMode k * divergenceMode k a

/-- The pressure correction vanishes at the zero frequency. -/
@[simp] theorem pressureCorrectionMode_zero (a : ComplexVec3) :
    pressureCorrectionMode 0 a = 0 := by
  simp [pressureCorrectionMode]

/-- The Leray symbol is the identity minus a gradient: for every frequency `k` and every `a ∈ ℂ³`,
`lerayMode k a = a - gradientMode k (pressureCorrectionMode k a)`, where the pressure correction is
the symbol of `Δ⁻¹ div`. This is the form `ℙ = Id - ∇Δ⁻¹ div` of the projection.
`Euler.Torus.Endpoint.PeriodicLerayReal` uses it to show that the part removed by the projection is
the gradient of a pressure of mean zero. The proof is the identity `(2πi)² = -(2π)²`; at `k = 0`
both corrections vanish. -/
theorem lerayMode_eq_sub_gradient (k : Fin 3 → ℤ) (a : ComplexVec3) :
    lerayMode k a = a - gradientMode k (pressureCorrectionMode k a) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let C : ℂ := (2 * (Real.pi : ℂ)) ^ 2
  have hc : c * c = -C := by
    change (2 * (Real.pi : ℂ) * Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) =
      -((2 * (Real.pi : ℂ)) ^ 2)
    rw [← pow_two, mul_pow, Complex.I_sq, mul_neg_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hC : -C ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi))
  funext i
  simp only [lerayMode, gradientMode, pressureCorrectionMode, inverseLaplacianMode,
    divergenceMode_eq, laplacianMode, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    complexFrequency, fourierDerivativeSymbol]
  congr 1
  change frequencyContraction k a / (frequencyNormSq k : ℂ) * (k i : ℂ) =
    c * (k i : ℂ) * ((-(C * (frequencyNormSq k : ℂ)))⁻¹ * (c * frequencyContraction k a))
  rw [← neg_mul, mul_inv_rev, div_eq_mul_inv]
  symm
  calc
    _ = (c * c) * (-C)⁻¹ * (frequencyContraction k a * (frequencyNormSq k : ℂ)⁻¹ *
        (k i : ℂ)) := by ring
    _ = _ := by rw [hc, mul_inv_cancel₀ hC, one_mul]

/-- Divergence on the complexified Euclidean lift in Cartesian coordinates. -/
def complexDivergence (v : Vec3 → ComplexVec3) (x : Vec3) : ℂ :=
  ∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i

/-- Gradient on the complexified Euclidean lift in Cartesian coordinates. -/
def complexGradient (p : Vec3 → ℂ) (x : Vec3) : ComplexVec3 :=
  fun i => fderiv ℝ p x (EuclideanSpace.single i 1)

/-- The sum of the second coordinate derivatives. -/
def complexLaplacian (p : Vec3 → ℂ) : Vec3 → ℂ := complexDivergence (complexGradient p)

/-- The divergence of the lift of a vector trigonometric polynomial is the scalar trigonometric
polynomial whose coefficients are the divergence symbols of the coefficients. -/
theorem complexDivergence_lift_finiteFourierSum
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ComplexVec3) (x : Vec3) :
    complexDivergence (fun y => finiteFourierSum s a (toUnitTorus y)) x =
      finiteFourierSum s (fun k => divergenceMode k (a k)) (toUnitTorus x) := by
  unfold complexDivergence
  simp_rw [fderiv_lift_finiteFourierSum_single]
  unfold finiteFourierSum divergenceMode
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The gradient of the lift of a scalar trigonometric polynomial is the vector trigonometric
polynomial with coefficients `2πi k a k`, for every finite set of frequencies.
`Euler.Torus.Endpoint.PressureRecovery` and `Euler.Torus.Fourier.TruncatedParentPoissonPressure` use
it to differentiate a pressure that is given by its modes. The proof differentiates the finite sum
term by term. -/
theorem complexGradient_lift_finiteFourierSum
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) (x : Vec3) :
    complexGradient (fun y => finiteFourierSum s a (toUnitTorus y)) x =
      finiteFourierSum s (fun k => gradientMode k (a k)) (toUnitTorus x) := by
  funext i
  rw [complexGradient, fderiv_lift_finiteFourierSum_single]
  simp only [finiteFourierSum, gradientMode, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The Laplacian of the lift of a scalar trigonometric polynomial multiplies the coefficient at `k`
by `-(2π)²|k|²`. -/
theorem complexLaplacian_lift_finiteFourierSum
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) (x : Vec3) :
    complexLaplacian (fun y => finiteFourierSum s a (toUnitTorus y)) x =
      finiteFourierSum s (fun k => laplacianMode k * a k) (toUnitTorus x) := by
  unfold complexLaplacian
  have hg : complexGradient (fun y => finiteFourierSum s a (toUnitTorus y)) =
      fun y => finiteFourierSum s (fun k => gradientMode k (a k)) (toUnitTorus y) :=
    funext (complexGradient_lift_finiteFourierSum s a)
  rw [hg, complexDivergence_lift_finiteFourierSum]
  simp_rw [divergenceMode_gradientMode]

/-- The integral over the centered cell of the lift of a trigonometric polynomial is its coefficient
at the zero frequency, and zero when the zero frequency is not among its frequencies. The values are
in a complex Banach space. -/
theorem integral_lift_finiteFourierSum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → E) :
    (∫ x in centeredCell, finiteFourierSum s a (toUnitTorus x)) =
      if 0 ∈ s then a 0 else 0 := by
  classical
  rw [← mFourierCoeff_finiteFourierSum, fourierCoeff_eq_centeredCell]
  simp [fourierMode, mFourier_zero]

/-- The finite-mode pressure inverse recovers the source with its zero frequency removed: for every
finite set of frequencies and scalar coefficients `a`, the Laplacian of the trigonometric polynomial
with coefficients `inverseLaplacianMode k * a k` is the polynomial with coefficients `a k` without
its zero mode. So on trigonometric polynomials of mean zero the mode-wise inverse inverts the
Laplacian. `complexLaplacian_lift_pressureCorrectionMode` is the case of a divergence. The proof
multiplies the two symbols. -/
theorem complexLaplacian_lift_inverseLaplacianMode
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) (x : Vec3) :
    complexLaplacian
      (fun y => finiteFourierSum s (fun k => inverseLaplacianMode k * a k) (toUnitTorus y)) x =
      finiteFourierSum s (fun k => if k = 0 then 0 else a k) (toUnitTorus x) := by
  classical
  rw [complexLaplacian_lift_finiteFourierSum]
  congr with k
  rw [← mul_assoc, laplacianMode_mul_inverseLaplacianMode]
  split_ifs <;> simp

/-- The mode-wise inverse Laplacian of a trigonometric polynomial has integral zero over the
centered cell, because its coefficient at the zero frequency is zero. -/
theorem integral_lift_inverseLaplacianMode
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    (∫ x in centeredCell,
      finiteFourierSum s (fun k => inverseLaplacianMode k * a k) (toUnitTorus x)) = 0 := by
  classical
  rw [integral_lift_finiteFourierSum]
  simp

/-- The pressure correction of a vector trigonometric polynomial has integral zero over the centered
cell, which is the normalization of the pressure in the statement file.
`Euler.Torus.Endpoint.PressureRecovery` uses it for the pressure of the Leray projection. It is
`integral_lift_inverseLaplacianMode` applied to the divergence symbols. -/
theorem integral_lift_pressureCorrectionMode
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ComplexVec3) :
    (∫ x in centeredCell,
      finiteFourierSum s (fun k => pressureCorrectionMode k (a k)) (toUnitTorus x)) = 0 :=
  integral_lift_inverseLaplacianMode _ _

/-- The pressure correction solves the Poisson equation of the Leray projection: for every vector
trigonometric polynomial `v`, the scalar polynomial `q` with coefficients
`pressureCorrectionMode k (a k)` satisfies `Δq = div v` at every point.
`Euler.Torus.Fourier.TruncatedParentPoissonPressure` uses it for the pressure of the truncated
velocity. The proof combines the symbol identities for the Laplacian and the divergence; the zero
mode drops out because the divergence symbol vanishes there. -/
theorem complexLaplacian_lift_pressureCorrectionMode
    (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ComplexVec3) (x : Vec3) :
    complexLaplacian
      (fun y => finiteFourierSum s (fun k => pressureCorrectionMode k (a k)) (toUnitTorus y)) x =
      complexDivergence (fun y => finiteFourierSum s a (toUnitTorus y)) x := by
  unfold pressureCorrectionMode
  rw [complexLaplacian_lift_inverseLaplacianMode, complexDivergence_lift_finiteFourierSum]
  congr with k
  split_ifs with hk
  · simp [hk]
  · rfl

/-- The divergence symbol commutes with multiplication by a real number. -/
theorem divergenceMode_real_smul (k : Fin 3 → ℤ) (c : ℝ) (a : ComplexVec3) :
    divergenceMode k (c • a) = c • divergenceMode k a := by
  simp only [divergenceMode, Pi.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

end TorusEuler
