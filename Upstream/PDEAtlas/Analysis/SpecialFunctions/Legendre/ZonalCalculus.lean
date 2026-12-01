/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Legendre.VectorHarmonics
public import PDE.CoordinateSystems.Spherical.FrameIntegration
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Calculus of the zonal harmonics in the polar angle

## Motivation

The spherical operators act on an expansion in zonal harmonics through the derivatives of
`S_l (θ) = P_l (cos θ)` in `θ`. Which equations do `S_l` and `S_l'` satisfy in `θ`, and are the
`S_l` of different degrees independent on `(0, π)`?

## The idea

`VectorHarmonics` has the Legendre equation in the form `(sin θ S_l')' = -l (l + 1) sin θ S_l`.
The product rule turns it into `sin θ S_l'' + cos θ S_l' = -l (l + 1) sin θ S_l`, which holds at
every angle. Dividing by `sin θ` gives `S_l'' + cot θ S_l' = -l (l + 1) S_l`. Differentiating the
first form once more gives the equation of `S_l'`,
`S_l''' + cot θ S_l'' = (1 / sin² θ - l (l + 1)) S_l'`. This is the equation that the polar and
azimuthal components of a vector Laplacian need. The functions `S_l` are orthogonal for
`sin θ dθ` on `(0, π)`, so a finite sum `∑ᵢ cᵢ S_{d i}` with distinct degrees that vanishes on
`(0, π)` has all coefficients zero.

## Main results

All for every degree `l`.

* `contDiff_zonalHarmonic`, `contDiff_zonalHarmonicDeriv`: `S_l` and `S_l'` are smooth.
* `deriv_zonalHarmonic`: the derivative of `S_l` is `zonalHarmonicDeriv l`, as functions.
* `sin_mul_deriv_zonalHarmonicDeriv_add` (all `θ`), `deriv_zonalHarmonicDeriv_add_cot`
  (`sin θ ≠ 0`): the Legendre equation in `θ`.
* `deriv_deriv_zonalHarmonicDeriv_add_cot` (`sin θ ≠ 0`): the equation of `S_l'`.
* `integral_zonalHarmonic_mul_zonalHarmonic`: `∫₀^π S_l S_m sin θ dθ = 2 δ_{lm} / (2l + 1)`.
* `eq_zero_of_sum_mul_zonalHarmonic_eq_zero` (all finite families of distinct degrees):
  independence on `(0, π)`.
* `vectorHarmonicAt`: the vector harmonics `Y_l`, `X_l`, `Z_l` with the frame at any azimuth, and
  `integral_inner_vectorHarmonicAt_mul_sin`, their orthogonality.

## Relations

Uses `zonalHarmonic`, `zonalHarmonicDeriv`, `hasDerivAt_zonalHarmonic`,
`hasDerivAt_sin_mul_zonalHarmonicDeriv`, `vectorHarmonic` and
`integral_inner_vectorHarmonic_mul_sin` of `VectorHarmonics`,
`integral_legendre_mul_legendre_polarAngleMeasure` of `Completeness` and
`PDE.CoordinateSystems.Spherical.intervalIntegral_congr_Ioo`.
`PDE.CoordinateSystems.Spherical.HarmonicExpansion` uses the equations to compute the gradient,
the divergence and the Laplacians of expansions in harmonics.

## What stays open

The equations are stated with `deriv`. Closed forms of the second and third derivatives of
`S_l` as polynomials in `cos θ` and `sin θ` are not given.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.SpecialFunctions

open CAS.Analysis.SpecialFunctions
open MeasureTheory Polynomial PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace

/-! ### Smoothness and the first derivative -/

/-- The zonal harmonic `S_l (θ) = P_l (cos θ)` is smooth of every order. -/
theorem contDiff_zonalHarmonic (l : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (zonalHarmonic l) := by
  have hP : ContDiff ℝ n (fun t : ℝ ↦ (legendre l).eval t) := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      (legendre l).contDiff_aeval (𝕜 := ℝ) n
  exact hP.comp Real.contDiff_cos

/-- The polar derivative `S_l' (θ) = -sin θ · P_l' (cos θ)` is smooth of every order. -/
theorem contDiff_zonalHarmonicDeriv (l : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (zonalHarmonicDeriv l) := by
  have hP : ContDiff ℝ n (fun t : ℝ ↦ (derivative (legendre l)).eval t) := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      (derivative (legendre l)).contDiff_aeval (𝕜 := ℝ) n
  exact (Real.contDiff_sin.mul (hP.comp Real.contDiff_cos)).neg

/-- The derivative of the zonal harmonic is `zonalHarmonicDeriv`, as an equality of functions. -/
theorem deriv_zonalHarmonic (l : ℕ) : deriv (zonalHarmonic l) = zonalHarmonicDeriv l :=
  funext fun θ ↦ (hasDerivAt_zonalHarmonic l θ).deriv

/-! ### The Legendre equation in the polar angle -/

/-- **The Legendre equation in `θ`, multiplied by `sin θ`.** For every degree `l` and every
angle `θ`, `sin θ S_l'' + cos θ S_l' = -l (l + 1) sin θ S_l`. This is the product rule applied to
`(sin θ S_l')' = -l (l + 1) sin θ S_l` (`hasDerivAt_sin_mul_zonalHarmonicDeriv`). -/
theorem sin_mul_deriv_zonalHarmonicDeriv_add (l : ℕ) (θ : ℝ) :
    Real.sin θ * deriv (zonalHarmonicDeriv l) θ + Real.cos θ * zonalHarmonicDeriv l θ =
      -((l : ℝ) * (l + 1)) * (Real.sin θ * zonalHarmonic l θ) := by
  have hd : DifferentiableAt ℝ (zonalHarmonicDeriv l) θ :=
    (contDiff_zonalHarmonicDeriv l (n := 1)).differentiable (by norm_num) θ
  have h1 : deriv (fun t ↦ Real.sin t * zonalHarmonicDeriv l t) θ =
      Real.cos θ * zonalHarmonicDeriv l θ + Real.sin θ * deriv (zonalHarmonicDeriv l) θ := by
    rw [deriv_fun_mul Real.differentiableAt_sin hd, Real.deriv_sin]
  have h2 := (hasDerivAt_sin_mul_zonalHarmonicDeriv l θ).deriv
  rw [h1] at h2
  linear_combination h2

/-- **The Legendre equation in `θ`.** For every degree `l` and every angle with `sin θ ≠ 0`,
`S_l'' + cot θ S_l' = -l (l + 1) S_l`. This is the equation that Hou, Wang and Yang call "the
eigenvector properties of the spherical harmonics and the Legendre polynomials"
(arXiv:2509.25116v3, p. 54). It is `sin_mul_deriv_zonalHarmonicDeriv_add` divided by `sin θ`. -/
theorem deriv_zonalHarmonicDeriv_add_cot (l : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    deriv (zonalHarmonicDeriv l) θ + Real.cos θ / Real.sin θ * zonalHarmonicDeriv l θ =
      -((l : ℝ) * (l + 1)) * zonalHarmonic l θ := by
  have h := sin_mul_deriv_zonalHarmonicDeriv_add l θ
  have hinv : Real.sin θ * (Real.sin θ)⁻¹ = 1 := mul_inv_cancel₀ hθ
  linear_combination (Real.sin θ)⁻¹ * h -
    (deriv (zonalHarmonicDeriv l) θ + (l : ℝ) * (l + 1) * zonalHarmonic l θ) * hinv

/-- **The equation of `S_l'`.** For every degree `l` and every angle with `sin θ ≠ 0`,
`S_l''' + cot θ S_l'' = (1 / sin² θ - l (l + 1)) S_l'`. The polar and azimuthal components of the
vector Laplacian of `S_l' e_θ` and `S_l' e_φ` contain the left side.

The proof differentiates `sin θ S_l'' + cos θ S_l' = -l (l + 1) sin θ S_l`, which holds at every
angle, and removes `S_l` with the Legendre equation. -/
theorem deriv_deriv_zonalHarmonicDeriv_add_cot (l : ℕ) {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    deriv (deriv (zonalHarmonicDeriv l)) θ +
        Real.cos θ / Real.sin θ * deriv (zonalHarmonicDeriv l) θ =
      ((Real.sin θ ^ 2)⁻¹ - (l : ℝ) * (l + 1)) * zonalHarmonicDeriv l θ := by
  have hD1 : Differentiable ℝ (zonalHarmonicDeriv l) :=
    (contDiff_zonalHarmonicDeriv l (n := 2)).differentiable (by norm_num)
  have hD2 : Differentiable ℝ (deriv (zonalHarmonicDeriv l)) :=
    (contDiff_zonalHarmonicDeriv l (n := 2)).differentiable_deriv_two
  -- the multiplied Legendre equation as an equality of functions
  have hfun : (fun t ↦ Real.sin t * deriv (zonalHarmonicDeriv l) t +
      Real.cos t * zonalHarmonicDeriv l t) =
      fun t ↦ -((l : ℝ) * (l + 1)) * (Real.sin t * zonalHarmonic l t) :=
    funext fun t ↦ sin_mul_deriv_zonalHarmonicDeriv_add l t
  -- the derivative of its left side
  have hL : deriv (fun t ↦ Real.sin t * deriv (zonalHarmonicDeriv l) t +
      Real.cos t * zonalHarmonicDeriv l t) θ =
      Real.cos θ * deriv (zonalHarmonicDeriv l) θ +
        Real.sin θ * deriv (deriv (zonalHarmonicDeriv l)) θ +
        (-Real.sin θ * zonalHarmonicDeriv l θ + Real.cos θ * deriv (zonalHarmonicDeriv l) θ) := by
    rw [deriv_fun_add (Real.differentiableAt_sin.fun_mul (hD2 θ))
        (Real.differentiableAt_cos.fun_mul (hD1 θ)),
      deriv_fun_mul Real.differentiableAt_sin (hD2 θ),
      deriv_fun_mul Real.differentiableAt_cos (hD1 θ), Real.deriv_sin, Real.deriv_cos]
  -- the derivative of its right side
  have hR : deriv (fun t ↦ -((l : ℝ) * (l + 1)) * (Real.sin t * zonalHarmonic l t)) θ =
      -((l : ℝ) * (l + 1)) *
        (Real.cos θ * zonalHarmonic l θ + Real.sin θ * zonalHarmonicDeriv l θ) := by
    rw [deriv_const_mul_field, deriv_fun_mul Real.differentiableAt_sin
      (hasDerivAt_zonalHarmonic l θ).differentiableAt, Real.deriv_sin, deriv_zonalHarmonic]
  have key := hL.symm.trans ((congrArg (fun f : ℝ → ℝ ↦ deriv f θ) hfun).trans hR)
  have hE := deriv_zonalHarmonicDeriv_add_cot l hθ
  have hinv : Real.sin θ * (Real.sin θ)⁻¹ = 1 := mul_inv_cancel₀ hθ
  have htrig := Real.sin_sq_add_cos_sq θ
  linear_combination (Real.sin θ)⁻¹ * key - Real.cos θ * (Real.sin θ)⁻¹ * hE -
    (deriv (deriv (zonalHarmonicDeriv l)) θ + (l : ℝ) * (l + 1) * zonalHarmonicDeriv l θ +
      zonalHarmonicDeriv l θ * Real.sin θ * (Real.sin θ)⁻¹) * hinv +
    zonalHarmonicDeriv l θ * (Real.sin θ)⁻¹ ^ 2 * htrig

/-! ### Orthogonality and independence on `(0, π)` -/

/-- **Orthogonality of the zonal harmonics.** For all degrees `l` and `m`,
`∫₀^π S_l (θ) S_m (θ) sin θ dθ = 2 / (2l + 1)` if `l = m` and `0` otherwise. This is
`integral_legendre_mul_legendre_polarAngleMeasure` as an interval integral. -/
theorem integral_zonalHarmonic_mul_zonalHarmonic (l m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, zonalHarmonic l θ * zonalHarmonic m θ * Real.sin θ =
      if l = m then 2 / (2 * (l : ℝ) + 1) else 0 := by
  rw [← integral_legendre_mul_legendre_polarAngleMeasure l m, integral_polarAngleMeasure_eq]
  rfl

/-- **Independence of the zonal harmonics on `(0, π)`.** Let `d` assign distinct degrees to the
indices of a finite set `s`. If `∑_{i ∈ s} c i · S_{d i} (θ) = 0` for every `θ ∈ (0, π)`, then
`c i = 0` for every `i ∈ s`.

The proof integrates the sum against `S_{d m} sin θ` over `(0, π)`. By orthogonality the
integral is `2 c m / (2 d m + 1)`, and it vanishes because the integrand does. -/
theorem eq_zero_of_sum_mul_zonalHarmonic_eq_zero {ι : Type*} {s : Finset ι} {d : ι → ℕ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, d i = d j → i = j) {c : ι → ℝ}
    (h : ∀ θ ∈ Set.Ioo 0 Real.pi, ∑ i ∈ s, c i * zonalHarmonic (d i) θ = 0) :
    ∀ i ∈ s, c i = 0 := by
  intro m hm
  -- the moment against `S_{d m}` vanishes
  have hcongr := intervalIntegral_congr_Ioo Real.pi_pos.le
    (f := fun θ ↦ (∑ i ∈ s, c i * zonalHarmonic (d i) θ) * zonalHarmonic (d m) θ * Real.sin θ)
    (g := fun _ ↦ (0 : ℝ)) fun θ hθ ↦ by rw [h θ hθ, zero_mul, zero_mul]
  rw [intervalIntegral.integral_zero] at hcongr
  -- the moment is the sum of the moments of the terms
  have hcont (i : ι) : Continuous fun θ ↦
      c i * (zonalHarmonic (d i) θ * zonalHarmonic (d m) θ * Real.sin θ) :=
    continuous_const.mul (((continuous_zonalHarmonic (d i)).mul
      (continuous_zonalHarmonic (d m))).mul Real.continuous_sin)
  have hexp : ∫ θ in (0 : ℝ)..Real.pi,
      (∑ i ∈ s, c i * zonalHarmonic (d i) θ) * zonalHarmonic (d m) θ * Real.sin θ =
      ∑ i ∈ s, c i * ∫ θ in (0 : ℝ)..Real.pi,
        zonalHarmonic (d i) θ * zonalHarmonic (d m) θ * Real.sin θ :=
    calc ∫ θ in (0 : ℝ)..Real.pi,
          (∑ i ∈ s, c i * zonalHarmonic (d i) θ) * zonalHarmonic (d m) θ * Real.sin θ
        = ∫ θ in (0 : ℝ)..Real.pi, ∑ i ∈ s,
            c i * (zonalHarmonic (d i) θ * zonalHarmonic (d m) θ * Real.sin θ) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ s, ∫ θ in (0 : ℝ)..Real.pi,
            c i * (zonalHarmonic (d i) θ * zonalHarmonic (d m) θ * Real.sin θ) :=
          intervalIntegral.integral_finsetSum fun i _ ↦ (hcont i).intervalIntegrable _ _
      _ = ∑ i ∈ s, c i * ∫ θ in (0 : ℝ)..Real.pi,
            zonalHarmonic (d i) θ * zonalHarmonic (d m) θ * Real.sin θ :=
          Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul (c i) _
  -- orthogonality leaves the term of index `m`
  have hsum : ∑ i ∈ s, c i * ∫ θ in (0 : ℝ)..Real.pi,
      zonalHarmonic (d i) θ * zonalHarmonic (d m) θ * Real.sin θ =
      c m * (2 / (2 * ((d m : ℕ) : ℝ) + 1)) := by
    rw [Finset.sum_eq_single m]
    · rw [integral_zonalHarmonic_mul_zonalHarmonic, ite_eq_left (rfl : d m = d m)]
    · intro i hi him
      have hne : d i ≠ d m := fun heq ↦ him (hd i hi m hm heq)
      rw [integral_zonalHarmonic_mul_zonalHarmonic, ite_eq_right hne, mul_zero]
    · intro hm'
      exact absurd hm hm'
  rw [hexp, hsum] at hcongr
  have hpos : (0 : ℝ) < 2 / (2 * ((d m : ℕ) : ℝ) + 1) := by positivity
  exact (mul_eq_zero.mp hcongr).resolve_right hpos.ne'

/-! ### The vector harmonics at any azimuth -/

/-- The axisymmetric vector harmonic of degree `l` and kind `k` at the polar angle `θ` and the
azimuth `φ`: `Y_l = S_l e_r` for `k = 0`, `X_l = S_l' e_θ` for `k = 1` and `Z_l = S_l' e_φ` for
`k = 2`, with the spherical frame at the angles `(θ, φ)`. For `φ = 0` it is `vectorHarmonic`. -/
def vectorHarmonicAt (l : ℕ) (k : Fin 3) (θ φ : ℝ) : ℝ^3 :=
  vectorHarmonicProfile l k θ • frame θ φ k

/-- At azimuth zero the vector harmonic is `vectorHarmonic`. -/
theorem vectorHarmonicAt_zero (l : ℕ) (k : Fin 3) (θ : ℝ) :
    vectorHarmonicAt l k θ 0 = vectorHarmonic l k θ :=
  rfl

/-- The vector harmonic at azimuth `φ` is the vector harmonic of the meridian of azimuth zero,
rotated through `φ` about the axis. -/
theorem axisRotation_vectorHarmonic_eq (φ : ℝ) (l : ℕ) (k : Fin 3) (θ : ℝ) :
    axisRotation φ (vectorHarmonic l k θ) = vectorHarmonicAt l k θ φ :=
  axisRotation_vectorHarmonic φ l k θ

/-- `Y_l = S_l e_r`. -/
theorem vectorHarmonicAt_radial (l : ℕ) (θ φ : ℝ) :
    vectorHarmonicAt l 0 θ φ = zonalHarmonic l θ • radialFrame θ φ :=
  rfl

/-- `X_l = S_l' e_θ`. -/
theorem vectorHarmonicAt_polar (l : ℕ) (θ φ : ℝ) :
    vectorHarmonicAt l 1 θ φ = zonalHarmonicDeriv l θ • polarFrame θ φ :=
  rfl

/-- `Z_l = S_l' e_φ`. -/
theorem vectorHarmonicAt_azimuthal (l : ℕ) (θ φ : ℝ) :
    vectorHarmonicAt l 2 θ φ = zonalHarmonicDeriv l θ • azimuthalFrame φ :=
  rfl

/-- The inner product of two vector harmonics at one point does not depend on the azimuth. -/
theorem inner_vectorHarmonicAt (l m : ℕ) (k j : Fin 3) (θ φ : ℝ) :
    ⟪vectorHarmonicAt l k θ φ, vectorHarmonicAt m j θ φ⟫ =
      ⟪vectorHarmonic l k θ, vectorHarmonic m j θ⟫ := by
  rw [← axisRotation_vectorHarmonic_eq φ l k θ, ← axisRotation_vectorHarmonic_eq φ m j θ,
    inner_axisRotation_axisRotation]

/-- **Orthogonality of the vector harmonics at any azimuth.** For all degrees `l`, `m`, kinds
`k`, `j` and every azimuth `φ`, `∫₀^π ⟪Y_{l,k}, Y_{m,j}⟫ sin θ dθ` is `vectorHarmonicNormSq l k`
if `l = m` and `k = j`, and `0` otherwise. -/
theorem integral_inner_vectorHarmonicAt_mul_sin (l m : ℕ) (k j : Fin 3) (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi,
        ⟪vectorHarmonicAt l k θ φ, vectorHarmonicAt m j θ φ⟫ * Real.sin θ =
      if l = m ∧ k = j then vectorHarmonicNormSq l k else 0 := by
  simp only [inner_vectorHarmonicAt]
  exact integral_inner_vectorHarmonic_mul_sin l m k j

end PDE.Analysis.SpecialFunctions
