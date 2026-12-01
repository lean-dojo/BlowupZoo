/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Construction.AppendixD
public import NavierStokes.Nonuniqueness.Exact.Construction.Symmetry
public import Upstream.PDEAtlas.CoordinateSystems.Spherical.ProfileIntegration
public import Upstream.PDEAtlas.Analysis.Calculus.ReflectionDeriv
public import PDE.Fluid.NavierStokes.Stationary.Linearization
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Tactic.Module

/-!
# Sections 5.3 to 5.5: the equations in spherical components and their weak forms

## Motivation

Sections 5.3 to 5.5 of arXiv:2509.25116v3 (pp. 50-53) write the profile equation (1.6) in
spherical components, (5.6), and the eigenvalue problem (p. 52), then their weak forms: the one
of p. 51 on the whole space, the truncated and rescaled forms (5.7) and (5.8), and the form (5.9)
in the variables `(β, θ)` of Section 5.5. Are these the Cartesian equations and the Cartesian
weak forms of the axisymmetric fields, and with which constants?

## The idea

At a point off the axis every term of the Cartesian residual has frame components given by an
operator of Appendix D (`AppendixD`). So the frame components of the Cartesian residual are the
printed left side of (5.6), and the same holds for the eigenvalue problem and for the
transformed system of p. 52.

For the weak forms, the frame is orthonormal: the inner product of two vectors is the dot
product of their components, and the Frobenius product of two derivative matrices is the same
in every orthonormal frame. So the Cartesian integrand at a point off the axis is the printed
integrand at `(r, θ)`. It does not depend on the azimuth, which gives the factor `2π`. When it is
even under `θ ↦ π - θ` the polar interval folds at the equator, which gives the factor `2`; this
is where the common parity sector of the fields and the test fields enters. The rescaling
`Ũ_κ(x) = Ũ(κx)` turns `r² dr` into `κ³ r² dr` and every derivative into `κ⁻¹` times the
derivative of the rescaled profile, which gives the factors `κ⁻¹` and `κ⁻²` of (5.7) and (5.8).
With `r = κ tan β` the weight `r² dr` becomes `κ³ (tan² β / cos² β) dβ`, the weight of (5.9).

## Main results

The pointwise statements hold for all component functions of the stated smoothness at the point,
at every point off the axis, for every scale `κ > 0`. The integral statements hold for all
profiles that are `C¹` off the axis, with integrable Cartesian integrand and an integrand that is
even under `θ ↦ π - θ`.

* `momentumSph`, `frameCoords_eq_momentumSph`: the first line of (5.6) is the Cartesian residual of
  (1.6). The second line is `divergence_eq_divergenceSph`.
* `eigenMomentumSph`, `eigenvalue_problem`, `eigenvalue_problem_sub`: the eigenvalue problem of
  p. 52.
* `hatMomentum`, `transformed_system`, `transformed_system_tan`: the transformed system of
  p. 52, for the physical radius `κ tan β`, and as printed for `κ = 1`.
* `sphIntegral`, `sphIntegralBall`, `sphcvIntegral`: the inner products `⟨·,·⟩_sph` of p. 51,
  its truncation to `r ≤ R`, and `⟨·,·⟩_sphcv` of p. 53, for a scalar integrand `fᵀ g`.
* `integral_inner_eq_sphIntegral`: `∫_{ℝ³} F · G = 4π ⟨f, g⟩_sph`.
* `weakDensity`, `weakIntegrand`, `weakDensity_point`, `weakForm_p51`: the Cartesian weak form
  of p. 51 is `4π` times the spherical one.
* `scaleProfile`, `weakIntegrand_scaleProfile`, `setIntegral_ball_weakDensity_eq_sph`: the Cartesian
  weak form on `B(0, κR)` is `4π κ³` times (5.7) for the rescaled profiles on `r ≤ R`.
* `eigenWeakDensity`, `eigenWeakIntegrand`, `setIntegral_ball_eigenWeakDensity_eq_sph`: the same for
  (5.8).
* `hatWeakIntegrand`, `weakIntegrand_unhat`, `integral_weakDensity_eq_sphcv`: the Cartesian weak
  form on the whole space is `4π κ³` times (5.9).
* `SectorProfile`, `SectorScalar`, `weakIntegrand_pi_sub`, `eigenWeakIntegrand_pi_sub`: for
  fields of one parity sector the printed integrands are even under `θ ↦ π - θ`.
  `IsEvenInZ.sectorProfile`, `IsOddInZ.sectorProfile`: the components of a field that is even
  or odd in `z` (`Symmetry`) are profiles of the sectors `1` and `-1`.

## Relations

Uses the operators and theorems of
`NavierStokes.Nonuniqueness.Exact.Construction.AppendixD`, the integral formulas of
`Upstream.PDEAtlas.CoordinateSystems.Spherical.ProfileIntegration`
(`integral_eq_quadrant_of_profile`, `setIntegral_ball_mul_eq_quadrant_of_profile`,
`integral_eq_compactified_quadrant_of_profile`), `inner_eq_dotProduct_frameCoords` and
`frameCoords_smul` (`FrameComponents`), `sum_partialDeriv_mul_partialDeriv_eq_frame`
(`PDE.CoordinateSystems.Spherical.CompactifiedQuadrant`) and
`PDE.Analysis.deriv_const_sub_of_reflection`. The Cartesian residuals are
`NavierStokes.stationaryVelocityOperator` and `NavierStokes.stationaryVelocityLinearization`
of PDEAtlas, the same operators as in the weak equations
`NavierStokes.Nonuniqueness.WeakProfileEquation` and `WeakEigenEquation` of level 8.
`physical_inner_product` (`Exact.Numerics.Measure`) is the case of a pairing `F · H` of (5.9)'s
change of variables.

## What stays open

The discretization makes no mathematical claim and has no counterpart here: the truncation
radius `R = 20`, the mesh of `N_r × N_θ = 128 × 64` squares cut into triangles, the `P2`
elements for `Ũ` and `P1` for `P̃`, the assembly with scikit-fem, the eigenvalue solve in MATLAB,
the choices `κ = √(1 + γ_U/4)` and `κ = 2√(1 + γ_U/4)`, Newton's iteration, and Remarks 9 and 10
(pp. 51-53). They are the provenance of the coarse solutions. The boundary values
`Ũ(R, θ) = A(θ)/(κR)`, `∂_r P̃(R, θ) = 0`, `ṽ(R, θ) = 0` and `Û(π/2, θ) = A(θ)/κ` belong to
these discrete problems; the identities here hold for all fields and do not use them.

The spaces `H¹_{0,sph}` and `L²_sph` of the test functions are not defined: the test fields
here are axisymmetric fields with `C¹` components off the axis. The printed double integrals are
read as iterated integrals, the radius outside. That (5.6) holds if and only if its weak form
holds for all test fields is an integration by parts on the half plane and is not proved. The
strong form of the rescaled equation behind (5.7) is not stated. The limit
`Û(β, θ) → A(θ)/κ` as `β → π/2` for a field with `r Ũ(r, θ) → A(θ)` is not proved.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Construction

open MeasureTheory Set Metric Real PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace Matrix

variable {r θ φ κ β : ℝ}

/-! ### (5.6) and the eigenvalue problem in components -/

/-- **The term `r ∂_r Ũ` of (5.6)**, component by component. -/
def radialDerivSph (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) (k : Fin 3) : ℝ :=
  r * deriv (fun s ↦ U s θ k) r

/-- The Cartesian drift `x · ∇Ũ` has the frame components `r ∂_r Ũ`, at a point off the axis
where the components are `C¹`. -/
theorem fderiv_self_eq_radialDerivSph {U : ℝ → ℝ → Fin 3 → ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ)) :
    frameCoords (point r θ φ)
        (fderiv ℝ (axisymmetricField U) (point r θ φ) (point r θ φ)) = radialDerivSph U r θ :=
  frameCoords_fderiv_axisymmetricField_point_self hr hθ hU

/-- **(5.6), first line (p. 50).** "`-½ Ũ - ½ r ∂_r Ũ + Ũ · ∇_sph Ũ + ∇_sph P̃ - Δ_sph Ũ`", with
the operators of Appendix D. The equation (5.6) says that this vanishes. -/
def momentumSph (U : ℝ → ℝ → Fin 3 → ℝ) (P : ℝ → ℝ → ℝ) (r θ : ℝ) : Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • U r θ - (1 / 2 : ℝ) • radialDerivSph U r θ + U r θ ᵥ* gradientSph U r θ +
    pressureGradientSph P r θ - vectorLaplacianSph U r θ

/-- **(5.6) is the profile equation (1.6) in spherical components.** For a velocity with
components `U(r, θ)` that are `C²` and a pressure `P(r, θ)` that is `C¹` at `(r, θ)`, with
`r > 0` and `0 < θ < π`: the frame components of the Cartesian residual
`-½ Ũ - ½ x·∇Ũ + (Ũ·∇)Ũ - ΔŨ + ∇P̃` at the point with spherical coordinates `(r, θ, φ)` are the
printed left side of (5.6). So (5.6) holds at `(r, θ)` exactly when (1.6) holds at that point.
Each term is one theorem of Appendix D. The second line of (5.6), `div_sph Ũ = 0`, is the
divergence by `divergence_eq_divergenceSph`. -/
theorem frameCoords_eq_momentumSph {U : ℝ → ℝ → Fin 3 → ℝ} {P : ℝ → ℝ → ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 2 (Function.uncurry U) (r, θ))
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (r, θ)) :
    frameCoords (point r θ φ)
        (stationaryVelocityOperator (axisymmetricField U) (point r θ φ) +
          gradient (axisymmetricFunction P) (point r θ φ)) =
      momentumSph U P r θ := by
  have hU1 : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ) := hU.of_le (by norm_num)
  simp only [stationaryVelocityOperator, frameCoords_add, frameCoords_sub, frameCoords_smul]
  rw [frameCoords_axisymmetricField_point U hr hθ φ, fderiv_self_eq_radialDerivSph hr hθ hU1,
    advectiveDerivative_eq_vecMul_gradientSph hr hθ hU1,
    laplacian_eq_vectorLaplacianSph hr hθ hU, gradient_eq_pressureGradientSph hr hθ hP,
    momentumSph]
  module

/-- **The eigenvalue problem of Section 5.4 (p. 52), left side.** "`-½ ṽ - ½ r ∂_r ṽ +
Ũ · ∇_sph ṽ + ṽ · ∇_sph Ũ + ∇_sph q̃ - Δ_sph ṽ`". The eigenvalue problem says that this equals
`λ̃ ṽ`, together with `div_sph ṽ = 0`. -/
def eigenMomentumSph (U v : ℝ → ℝ → Fin 3 → ℝ) (q : ℝ → ℝ → ℝ) (r θ : ℝ) : Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • v r θ - (1 / 2 : ℝ) • radialDerivSph v r θ + U r θ ᵥ* gradientSph v r θ +
    v r θ ᵥ* gradientSph U r θ + pressureGradientSph q r θ - vectorLaplacianSph v r θ

/-- **The eigenvalue problem of p. 52 is the Cartesian one in spherical components.** For a
profile with components `U` that are `C¹`, an eigenfunction with components `v` that are `C²` and
a pressure `q` that is `C¹` at `(r, θ)`, with `r > 0` and `0 < θ < π`: the frame components of
`-½ ṽ - ½ x·∇ṽ + (Ũ·∇)ṽ + (ṽ·∇)Ũ - Δṽ + ∇q̃` are the printed left side. -/
theorem eigenvalue_problem {U v : ℝ → ℝ → Fin 3 → ℝ} {q : ℝ → ℝ → ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ))
    (hv : ContDiffAt ℝ 2 (Function.uncurry v) (r, θ))
    (hq : ContDiffAt ℝ 1 (Function.uncurry q) (r, θ)) :
    frameCoords (point r θ φ)
        (stationaryVelocityLinearization (axisymmetricField U) (axisymmetricField v)
            (point r θ φ) + gradient (axisymmetricFunction q) (point r θ φ)) =
      eigenMomentumSph U v q r θ := by
  have hv1 : ContDiffAt ℝ 1 (Function.uncurry v) (r, θ) := hv.of_le (by norm_num)
  simp only [stationaryVelocityLinearization, frameCoords_add, frameCoords_sub,
    frameCoords_smul]
  rw [frameCoords_axisymmetricField_point v hr hθ φ, fderiv_self_eq_radialDerivSph hr hθ hv1,
    advectiveDerivative_eq_vecMul_gradientSph hr hθ hv1,
    advectiveDerivative_eq_vecMul_gradientSph hr hθ hU,
    laplacian_eq_vectorLaplacianSph hr hθ hv, gradient_eq_pressureGradientSph hr hθ hq,
    eigenMomentumSph]
  module

/-- **The eigenvalue problem of p. 52 with its right side.** The frame components of the
Cartesian residual `-L(Ũ)ṽ - λ̃ ṽ`, pressure included, are the printed left side minus
`λ̃ ṽ`. -/
theorem eigenvalue_problem_sub {U v : ℝ → ℝ → Fin 3 → ℝ} {q : ℝ → ℝ → ℝ} (lam : ℝ)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ))
    (hv : ContDiffAt ℝ 2 (Function.uncurry v) (r, θ))
    (hq : ContDiffAt ℝ 1 (Function.uncurry q) (r, θ)) :
    frameCoords (point r θ φ)
        (stationaryVelocityLinearization (axisymmetricField U) (axisymmetricField v)
            (point r θ φ) + gradient (axisymmetricFunction q) (point r θ φ) -
          lam • axisymmetricField v (point r θ φ)) =
      eigenMomentumSph U v q r θ - lam • v r θ := by
  rw [frameCoords_sub, frameCoords_smul, eigenvalue_problem hr hθ hU hv hq,
    frameCoords_axisymmetricField_point v hr hθ φ]

/-! ### The transformed system of Section 5.5 -/

/-- The cancellation `κ tan β · (cos² β / κ) = sin β cos β`, with `T` for `tan β`. -/
private theorem tan_mul_scale_cancel {k T cb sb : ℝ} (hk : k ≠ 0) (hT : T * cb = sb) (X : ℝ) :
    k * T * (cb ^ 2 / k * X) = sb * cb * X := by
  have h1 : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  linear_combination (T * X * cb ^ 2) * h1 + (X * cb) * hT

/-- The term `r ∂_r Ũ` in the variables of Section 5.5: for `Ũ = cos β Û` at the radius
`κ tan β` it is `sin β cos β ∂_β (cos β Û)`, with the product rule applied. The scale `κ` drops
out. -/
theorem radialDerivSph_unhat {U : ℝ → ℝ → Fin 3 → ℝ} (hκ : 0 < κ) (hβ : β ∈ Ioo 0 (π / 2))
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ)) :
    radialDerivSph (unhat κ U) (κ * tan β) θ =
      fun k ↦ sin β * cos β * (-sin β * U β θ k + cos β * deriv (fun b ↦ U b θ k) β) := by
  have hc := (cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, pi_pos], hβ.2⟩).ne'
  funext k
  rw [radialDerivSph, deriv_unhat hκ hβ (differentiableAt_radialSection_apply hU k)]
  linear_combination tan_mul_scale_cancel hκ.ne' (tan_mul_cos hc)
    (-sin β * U β θ k + cos β * deriv (fun b ↦ U b θ k) β)

/-- **The transformed system of Section 5.5 (p. 52), first line, with a scale `κ`.**
"`-½ cos² β (cos β Û + sin β ∂_β Û) + cos β Û · ∇̃_sph Û + ∇̃_sph P̂ - Δ̃_sph Û`", with the factors
`κ⁻¹`, `κ⁻¹` and `κ⁻²` of (5.9) in front of the last three terms. The tilded operators of p. 52
are the hatted operators of Appendix D. -/
def hatMomentum (κ : ℝ) (U : ℝ → ℝ → Fin 3 → ℝ) (P : ℝ → ℝ → ℝ) (β θ : ℝ) : Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • (cos β ^ 2 • (cos β • U β θ + sin β • fun k ↦ deriv (fun b ↦ U b θ k) β)) +
    κ⁻¹ • ((cos β • U β θ) ᵥ* hatGradient U β θ) + κ⁻¹ • hatPressureGradient P β θ -
    (κ ^ 2)⁻¹ • hatLaplacian U β θ

/-- **"In these new variables, equation (5.6) takes the following form" (p. 52), with a scale
`κ`.** For `Û` that is `C²` and `P̂` that is `C¹` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π`
and `κ > 0`: at the point of radius `κ tan β` the frame components of the Cartesian residual of
(1.6) for the physical fields `cos β Û`, `cos β P̂` are the transformed left side. The drift
`-½ (Ũ + r ∂_r Ũ)` becomes `-½ cos² β (cos β Û + sin β ∂_β Û)` by `sin² β + cos² β = 1`. The
second line, `d̃iv_sph Û = 0`, is the divergence by `divergence_unhat_eq_hatDivergence`. -/
theorem transformed_system {U : ℝ → ℝ → Fin 3 → ℝ} {P : ℝ → ℝ → ℝ} (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (β, θ))
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (β, θ)) :
    frameCoords (point (κ * tan β) θ φ)
        (stationaryVelocityOperator (axisymmetricField (unhat κ U)) (point (κ * tan β) θ φ) +
          gradient (axisymmetricFunction (unhatScalar κ P)) (point (κ * tan β) θ φ)) =
      hatMomentum κ U P β θ := by
  have hρ := mul_tan_pos hκ hβ
  have hU1 : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ) := hU.of_le (by norm_num)
  have hf1 := contDiffAt_unhat hκ hβ hU1
  simp only [stationaryVelocityOperator, frameCoords_add, frameCoords_sub, frameCoords_smul]
  rw [frameCoords_axisymmetricField_point (unhat κ U) hρ hθ φ,
    fderiv_self_eq_radialDerivSph hρ hθ hf1,
    advectiveDerivative_eq_vecMul_gradientSph hρ hθ hf1,
    laplacian_unhat_eq_hatLaplacian hκ hβ hθ hU,
    gradient_unhatScalar_eq_hatPressureGradient hκ hβ hθ hP, gradientSph_unhat hκ hβ hU1,
    radialDerivSph_unhat hκ hβ hU1, unhat_mul_tan hκ hβ U θ, hatMomentum]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three, Matrix.smul_apply]
  linear_combination (1 / 2 * U β θ k * cos β) * Real.sin_sq_add_cos_sq β

/-- **The transformed system of p. 52 as printed**, the case `r = tan β`: the frame components
of the Cartesian residual of (1.6) for `Ũ = cos β Û`, `P̃ = cos β P̂` at the radius `tan β` are
`-½ cos² β (cos β Û + sin β ∂_β Û) + cos β Û · ∇̂_sph Û + ∇̂_sph P̂ - Δ̂_sph Û`. This is
`transformed_system` at `κ = 1`. -/
theorem transformed_system_tan {U : ℝ → ℝ → Fin 3 → ℝ} {P : ℝ → ℝ → ℝ}
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 2 (Function.uncurry U) (β, θ))
    (hP : ContDiffAt ℝ 1 (Function.uncurry P) (β, θ)) :
    frameCoords (point (tan β) θ φ)
        (stationaryVelocityOperator (axisymmetricField (unhat 1 U)) (point (tan β) θ φ) +
          gradient (axisymmetricFunction (unhatScalar 1 P)) (point (tan β) θ φ)) =
      -(1 / 2 : ℝ) • (cos β ^ 2 • (cos β • U β θ + sin β • fun k ↦ deriv (fun b ↦ U b θ k) β)) +
        (cos β • U β θ) ᵥ* hatGradient U β θ + hatPressureGradient P β θ -
        hatLaplacian U β θ := by
  have h := transformed_system (φ := φ) (κ := 1) one_pos hβ hθ hU hP
  rw [one_mul] at h
  rw [h, hatMomentum]
  simp only [inv_one, one_pow, one_smul]

/-! ### The inner products of the weak forms -/

/-- **The inner product `⟨f, g⟩_sph` of p. 51**, for the integrand `h = fᵀ g`:
"`⟨f, g⟩_sph = ∫_{[0, π/2]} ∫_{[0, ∞]} fᵀ(r, θ) g(r, θ) r² sin θ dr dθ`". For vectors `fᵀ g` is
the dot product, for scalars the product, for matrices the sum of the products of the entries.
The double integral is read as the iterated integral with the radius outside. -/
def sphIntegral (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), ∫ θ in (0 : ℝ)..(π / 2), h r θ * r ^ 2 * sin θ

/-- **The inner product of (5.7) and (5.8)**: `⟨·,·⟩_sph` on the truncated domain
`r ∈ [0, R]`, "we truncate the domain to a finite domain `B(0, R)`" (p. 51). -/
def sphIntegralBall (R : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(π / 2), h r θ * r ^ 2 * sin θ

/-- **The inner product `⟨f, g⟩_sphcv` of p. 53**, for the integrand `h = fᵀ g`:
"`⟨f, g⟩_sphcv = ∫_{[0, π/2]²} fᵀ(β, θ) g(β, θ) (tan² β / cos² β) sin θ dβ dθ`". -/
def sphcvIntegral (h : ℝ → ℝ → ℝ) : ℝ :=
  ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2), h β θ * (tan β ^ 2 / cos β ^ 2) * sin θ

/-- **`⟨f, g⟩_sph` is the `L²(ℝ³)` inner product up to `4π`.** For two axisymmetric fields with
components `a` and `b`, with integrable pairing and with `a · b` even under `θ ↦ π - θ`:
`∫_{ℝ³} A · B = 4π ⟨a, b⟩_sph`. The azimuth gives `2π` and the fold at the equator gives `2`. -/
theorem integral_inner_eq_sphIntegral {a b : ℝ → ℝ → Fin 3 → ℝ}
    (hint : Integrable fun x ↦ ⟪axisymmetricField a x, axisymmetricField b x⟫)
    (hsym : ∀ r θ, a r (π - θ) ⬝ᵥ b r (π - θ) = a r θ ⬝ᵥ b r θ) :
    ∫ x, ⟪axisymmetricField a x, axisymmetricField b x⟫ =
      4 * π * sphIntegral fun r θ ↦ a r θ ⬝ᵥ b r θ := by
  have hD : ∀ r θ φ, 0 < r → θ ∈ Ioo 0 π →
      ⟪axisymmetricField a (point r θ φ), axisymmetricField b (point r θ φ)⟫ =
        a r θ ⬝ᵥ b r θ := fun r θ φ hr hθ ↦ by
    rw [inner_eq_dotProduct_frameCoords (point r θ φ),
      frameCoords_axisymmetricField_point a hr hθ φ,
      frameCoords_axisymmetricField_point b hr hθ φ]
  rw [integral_eq_quadrant_of_profile hint hD hsym, sphIntegral]

/-! ### The weak form of p. 51 -/

/-- **The integrand of the Cartesian weak form of (5.6) (p. 51).** "`⟨Ũ·∇Ũ, V⟩ - ½⟨x·∇Ũ, V⟩ -
½⟨Ũ, V⟩ - ⟨P̃, div V⟩ - ⟨Q, div Ũ⟩ + ⟨∇Ũ, ∇V⟩`", at the point `x`. The last term is the sum of
the products of the partial derivatives. -/
def weakDensity (U V : ℝ^3 → ℝ^3) (P Q : ℝ^3 → ℝ) (x : ℝ^3) : ℝ :=
  ⟪PDE.advectiveDerivative U U x, V x⟫ - 1 / 2 * ⟪fderiv ℝ U x x, V x⟫ - 1 / 2 * ⟪U x, V x⟫ -
    P x * PDE.divergence V x - Q x * PDE.divergence U x +
    ∑ i, ∑ j, PDE.partialDeriv j (fun y ↦ U y i) x * PDE.partialDeriv j (fun y ↦ V y i) x

/-- **The integrand of the spherical weak forms of p. 51 and of (5.7).** "`κ⁻¹ (Ũ·∇_sph Ũ)ᵀ V -
½ (r ∂_r Ũ)ᵀ V - ½ Ũᵀ V - κ⁻¹ P̃ div_sph V - κ⁻¹ Q div_sph Ũ + κ⁻² ∇_sph Ũ : ∇_sph V`" at
`(r, θ)`. The weak form of p. 51 is the case `κ = 1`. -/
def weakIntegrand (κ : ℝ) (u v : ℝ → ℝ → Fin 3 → ℝ) (p q : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ :=
  κ⁻¹ * ((u r θ ᵥ* gradientSph u r θ) ⬝ᵥ v r θ) - 1 / 2 * (radialDerivSph u r θ ⬝ᵥ v r θ) -
    1 / 2 * (u r θ ⬝ᵥ v r θ) - κ⁻¹ * (p r θ * divergenceSph v r θ) -
    κ⁻¹ * (q r θ * divergenceSph u r θ) +
    (κ ^ 2)⁻¹ * ∑ i, ∑ j, gradientSph u r θ i j * gradientSph v r θ i j

/-- **The Cartesian integrand in spherical components.** For a velocity and a test velocity
with components `u`, `v` that are `C¹` at `(r, θ)`, and a pressure and a test pressure with
values `p`, `q`, with `r > 0` and `0 < θ < π`: the integrand of the Cartesian weak form at the
point `(r, θ, φ)` is the integrand of the spherical weak form of p. 51 at `(r, θ)`. Inner
products become dot products of frame components, and the Frobenius product of the two
derivative matrices is the one of the printed matrices `∇_sph`. -/
theorem weakDensity_point {u v : ℝ → ℝ → Fin 3 → ℝ} (p q : ℝ → ℝ → ℝ) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (hu : ContDiffAt ℝ 1 (Function.uncurry u) (r, θ))
    (hv : ContDiffAt ℝ 1 (Function.uncurry v) (r, θ)) :
    weakDensity (axisymmetricField u) (axisymmetricField v) (axisymmetricFunction p)
        (axisymmetricFunction q) (point r θ φ) = weakIntegrand 1 u v p q r θ := by
  have hθ' : θ ∈ Icc 0 π := Ioo_subset_Icc_self hθ
  have hdu := (contDiffAt_axisymmetricField_point hr hθ φ hu).differentiableAt (by norm_num)
  have hdv := (contDiffAt_axisymmetricField_point hr hθ φ hv).differentiableAt (by norm_num)
  rw [weakDensity, weakIntegrand, inner_eq_dotProduct_frameCoords (point r θ φ),
    inner_eq_dotProduct_frameCoords (point r θ φ),
    inner_eq_dotProduct_frameCoords (point r θ φ),
    advectiveDerivative_eq_vecMul_gradientSph hr hθ hu, fderiv_self_eq_radialDerivSph hr hθ hu,
    frameCoords_axisymmetricField_point u hr hθ φ,
    frameCoords_axisymmetricField_point v hr hθ φ, axisymmetricFunction_point p hr hθ' φ,
    axisymmetricFunction_point q hr hθ' φ, divergence_eq_divergenceSph hr hθ hv,
    divergence_eq_divergenceSph hr hθ hu,
    sum_partialDeriv_mul_partialDeriv_eq_frame hdu hdv θ φ]
  simp only [fderiv_eq_gradientSph hr hθ hu, fderiv_eq_gradientSph hr hθ hv]
  rw [Finset.sum_comm]
  ring

/-- **The weak form of (5.6) on p. 51: Cartesian and spherical.** Let the velocity and the test
velocity have components `u`, `v` that are `C¹` off the axis, let the Cartesian integrand be
integrable on `ℝ³`, and let the spherical integrand be even under `θ ↦ π - θ`. Then the
Cartesian weak form is `4π` times the spherical weak form with the inner product `⟨·,·⟩_sph`.
For fields and test fields of the even sector the last hypothesis is `weakIntegrand_pi_sub`. -/
theorem weakForm_p51 {u v : ℝ → ℝ → Fin 3 → ℝ} {p q : ℝ → ℝ → ℝ}
    (hu : ∀ r θ, 0 < r → θ ∈ Ioo 0 π → ContDiffAt ℝ 1 (Function.uncurry u) (r, θ))
    (hv : ∀ r θ, 0 < r → θ ∈ Ioo 0 π → ContDiffAt ℝ 1 (Function.uncurry v) (r, θ))
    (hint : Integrable (weakDensity (axisymmetricField u) (axisymmetricField v)
      (axisymmetricFunction p) (axisymmetricFunction q)))
    (hsym : ∀ r θ, weakIntegrand 1 u v p q r (π - θ) = weakIntegrand 1 u v p q r θ) :
    ∫ x, weakDensity (axisymmetricField u) (axisymmetricField v) (axisymmetricFunction p)
        (axisymmetricFunction q) x = 4 * π * sphIntegral (weakIntegrand 1 u v p q) := by
  rw [integral_eq_quadrant_of_profile hint
    (fun r θ φ hr hθ ↦ weakDensity_point p q hr hθ (hu r θ hr hθ) (hv r θ hr hθ)) hsym,
    sphIntegral]

/-! ### The rescaling of (5.7) and (5.8) -/

/-- **The rescaling `Ũ_κ(x) = Ũ(κx)` of p. 51**, for a function of `(r, θ)`. -/
def scaleProfile {G : Type*} (κ : ℝ) (f : ℝ → ℝ → G) (r θ : ℝ) : G :=
  f (κ * r) θ

/-- The rescaled field `x ↦ Ũ(κx)` has the rescaled components, at every point off the axis. -/
theorem axisymmetricField_smul_point (U : ℝ → ℝ → Fin 3 → ℝ) (hκ : 0 < κ) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (φ : ℝ) :
    axisymmetricField U (κ • point r θ φ) = frameVector θ φ (scaleProfile κ U r θ) := by
  rw [smul_point, axisymmetricField_point U (mul_pos hκ hr) hθ φ, scaleProfile]

/-- The printed gradient under the rescaling: `∇_sph Ũ` at the radius `κ r` is `κ⁻¹` times
`∇_sph` of the rescaled components at `r`. No smoothness is needed. -/
theorem gradientSph_scaleProfile (hκ : κ ≠ 0) (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) :
    gradientSph U (κ * r) θ = κ⁻¹ • gradientSph (scaleProfile κ U) r θ := by
  have hch (k : Fin 3) : deriv (fun s ↦ U s θ k) (κ * r) =
      κ⁻¹ * deriv (fun s ↦ U (κ * s) θ k) r := by
    rw [deriv_comp_mul_left κ (fun s ↦ U s θ k) r, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hκ, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gradientSph, scaleProfile, hch, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

/-- The printed divergence under the rescaling: `div_sph Ũ` at the radius `κ r` is `κ⁻¹` times
`div_sph` of the rescaled components at `r`. No smoothness is needed. -/
theorem divergenceSph_scaleProfile (hκ : κ ≠ 0) (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) :
    divergenceSph U (κ * r) θ = κ⁻¹ * divergenceSph (scaleProfile κ U) r θ := by
  have h1 : κ * κ⁻¹ = 1 := mul_inv_cancel₀ hκ
  -- `s² Ũ_r(κ s)` is `κ⁻²` times the function `ρ² Ũ_r(ρ)` at `ρ = κ s`
  have hfun : (fun s ↦ s ^ 2 * U (κ * s) θ 0) =
      fun s ↦ (κ ^ 2)⁻¹ * ((κ * s) ^ 2 * U (κ * s) θ 0) := by
    funext s
    linear_combination (-U (κ * s) θ 0 * κ * κ⁻¹ * s ^ 2 - U (κ * s) θ 0 * s ^ 2) * h1
  have hG : deriv (fun s ↦ s ^ 2 * U (κ * s) θ 0) r =
      (κ ^ 2)⁻¹ * (κ * deriv (fun s ↦ s ^ 2 * U s θ 0) (κ * r)) := by
    rw [hfun, deriv_const_mul_field, deriv_comp_mul_left κ (fun s ↦ s ^ 2 * U s θ 0) r,
      smul_eq_mul]
  simp only [divergenceSph, scaleProfile, hG]
  linear_combination (-deriv (fun s ↦ s ^ 2 * U s θ 0) (κ * r) * κ⁻¹ ^ 2 * r⁻¹ ^ 2) * h1

/-- The term `r ∂_r Ũ` under the rescaling: it is the same for `Ũ` at `κ r` and for the rescaled
components at `r`. This is why the drift terms of (5.7) carry no power of `κ`. -/
theorem radialDerivSph_scaleProfile (U : ℝ → ℝ → Fin 3 → ℝ) (r θ : ℝ) :
    radialDerivSph U (κ * r) θ = radialDerivSph (scaleProfile κ U) r θ := by
  funext k
  simp only [radialDerivSph, scaleProfile]
  rw [deriv_comp_mul_left κ (fun s ↦ U s θ k) r, smul_eq_mul]
  ring

/-- **The integrand of p. 51 at the radius `κ r` is the integrand of (5.7) at `r`**, for the
rescaled profiles. Every derivative of a rescaled profile carries a factor `κ`, so the convection
and pressure terms get `κ⁻¹` and the gradient term `κ⁻²`. -/
theorem weakIntegrand_scaleProfile (hκ : κ ≠ 0) (u v : ℝ → ℝ → Fin 3 → ℝ) (p q : ℝ → ℝ → ℝ)
    (r θ : ℝ) :
    weakIntegrand 1 u v p q (κ * r) θ =
      weakIntegrand κ (scaleProfile κ u) (scaleProfile κ v) (scaleProfile κ p)
        (scaleProfile κ q) r θ := by
  rw [weakIntegrand, weakIntegrand, gradientSph_scaleProfile hκ u, gradientSph_scaleProfile hκ v,
    divergenceSph_scaleProfile hκ u, divergenceSph_scaleProfile hκ v,
    radialDerivSph_scaleProfile u]
  simp only [scaleProfile, Matrix.vecMul_apply_eq_sum, dotProduct, Fin.sum_univ_three,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The weak form (5.7): Cartesian and spherical.** Let `κ > 0` and `R ≥ 0`. Let the physical
velocity and the physical test velocity have components `u`, `v` that are `C¹` off the axis for
radii below `κR`, let the Cartesian integrand be integrable on the ball `B(0, κR)`, and let the
spherical integrand be even under `θ ↦ π - θ`. Then the Cartesian weak form on `B(0, κR)` is
`4π κ³` times the left side of (5.7): the spherical weak form with the factors `κ⁻¹`, `κ⁻²`, for
the rescaled profiles `Ũ_κ(r, θ) = Ũ(κ r, θ)`, with the inner product on `r ≤ R`. The paper has
`R = 20`. -/
theorem setIntegral_ball_weakDensity_eq_sph {u v : ℝ → ℝ → Fin 3 → ℝ} {p q : ℝ → ℝ → ℝ} {R : ℝ}
    (hκ : 0 < κ) (hR : 0 ≤ R)
    (hu : ∀ r θ, 0 < r → r < κ * R → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry u) (r, θ))
    (hv : ∀ r θ, 0 < r → r < κ * R → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry v) (r, θ))
    (hint : IntegrableOn (weakDensity (axisymmetricField u) (axisymmetricField v)
      (axisymmetricFunction p) (axisymmetricFunction q)) (ball 0 (κ * R)))
    (hsym : ∀ r θ, weakIntegrand 1 u v p q r (π - θ) = weakIntegrand 1 u v p q r θ) :
    ∫ x in ball (0 : ℝ^3) (κ * R), weakDensity (axisymmetricField u) (axisymmetricField v)
        (axisymmetricFunction p) (axisymmetricFunction q) x =
      4 * π * κ ^ 3 * sphIntegralBall R (weakIntegrand κ (scaleProfile κ u) (scaleProfile κ v)
        (scaleProfile κ p) (scaleProfile κ q)) := by
  rw [setIntegral_ball_mul_eq_quadrant_of_profile hκ hR hint
    (fun r θ φ hr hrR hθ ↦ weakDensity_point p q hr hθ (hu r θ hr hrR hθ) (hv r θ hr hrR hθ))
    hsym, sphIntegralBall]
  simp only [weakIntegrand_scaleProfile hκ.ne']

/-! ### The weak form (5.8) of the eigenvalue problem -/

/-- **The integrand of the Cartesian weak form of the eigenvalue problem**, with the right side
moved to the left: "`⟨Ũ·∇v, u⟩ + ⟨v·∇Ũ, u⟩ - ½⟨x·∇v, u⟩ - ½⟨v, u⟩ - ⟨q, div u⟩ - ⟨p, div v⟩ +
⟨∇v, ∇u⟩ - λ⟨v, u⟩`" at the point `x`. The test velocity `u` of the paper is `w` here. -/
def eigenWeakDensity (lam : ℝ) (U v w : ℝ^3 → ℝ^3) (q p : ℝ^3 → ℝ) (x : ℝ^3) : ℝ :=
  ⟪PDE.advectiveDerivative U v x, w x⟫ + ⟪PDE.advectiveDerivative v U x, w x⟫ -
    1 / 2 * ⟪fderiv ℝ v x x, w x⟫ - 1 / 2 * ⟪v x, w x⟫ - q x * PDE.divergence w x -
    p x * PDE.divergence v x +
    ∑ i, ∑ j, PDE.partialDeriv j (fun y ↦ v y i) x * PDE.partialDeriv j (fun y ↦ w y i) x -
    lam * ⟪v x, w x⟫

/-- **The integrand of (5.8)**, with the right side moved to the left: "`κ⁻¹ (Ũ·∇_sph v)ᵀ u +
κ⁻¹ (v·∇_sph Ũ)ᵀ u - ½ (r ∂_r v)ᵀ u - ½ vᵀ u - κ⁻¹ q div_sph u - κ⁻¹ p div_sph v +
κ⁻² ∇_sph v : ∇_sph u - λ vᵀ u`" at `(r, θ)`. The test velocity `u` of the paper is `w` here. -/
def eigenWeakIntegrand (κ lam : ℝ) (U v w : ℝ → ℝ → Fin 3 → ℝ) (q p : ℝ → ℝ → ℝ) (r θ : ℝ) :
    ℝ :=
  κ⁻¹ * ((U r θ ᵥ* gradientSph v r θ) ⬝ᵥ w r θ) +
    κ⁻¹ * ((v r θ ᵥ* gradientSph U r θ) ⬝ᵥ w r θ) -
    1 / 2 * (radialDerivSph v r θ ⬝ᵥ w r θ) - 1 / 2 * (v r θ ⬝ᵥ w r θ) -
    κ⁻¹ * (q r θ * divergenceSph w r θ) - κ⁻¹ * (p r θ * divergenceSph v r θ) +
    (κ ^ 2)⁻¹ * ∑ i, ∑ j, gradientSph v r θ i j * gradientSph w r θ i j -
    lam * (v r θ ⬝ᵥ w r θ)

/-- The Cartesian integrand of the eigenvalue problem at a point off the axis is the spherical
one with `κ = 1`, for components `U`, `v`, `w` that are `C¹` at `(r, θ)`. -/
theorem eigenWeakDensity_point {U v w : ℝ → ℝ → Fin 3 → ℝ} (lam : ℝ) (q p : ℝ → ℝ → ℝ)
    (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (hU : ContDiffAt ℝ 1 (Function.uncurry U) (r, θ))
    (hv : ContDiffAt ℝ 1 (Function.uncurry v) (r, θ))
    (hw : ContDiffAt ℝ 1 (Function.uncurry w) (r, θ)) :
    eigenWeakDensity lam (axisymmetricField U) (axisymmetricField v) (axisymmetricField w)
        (axisymmetricFunction q) (axisymmetricFunction p) (point r θ φ) =
      eigenWeakIntegrand 1 lam U v w q p r θ := by
  have hθ' : θ ∈ Icc 0 π := Ioo_subset_Icc_self hθ
  have hdv := (contDiffAt_axisymmetricField_point hr hθ φ hv).differentiableAt (by norm_num)
  have hdw := (contDiffAt_axisymmetricField_point hr hθ φ hw).differentiableAt (by norm_num)
  rw [eigenWeakDensity, eigenWeakIntegrand, inner_eq_dotProduct_frameCoords (point r θ φ),
    inner_eq_dotProduct_frameCoords (point r θ φ),
    inner_eq_dotProduct_frameCoords (point r θ φ),
    inner_eq_dotProduct_frameCoords (point r θ φ),
    advectiveDerivative_eq_vecMul_gradientSph hr hθ hv,
    advectiveDerivative_eq_vecMul_gradientSph hr hθ hU, fderiv_self_eq_radialDerivSph hr hθ hv,
    frameCoords_axisymmetricField_point v hr hθ φ,
    frameCoords_axisymmetricField_point w hr hθ φ, axisymmetricFunction_point q hr hθ' φ,
    axisymmetricFunction_point p hr hθ' φ, divergence_eq_divergenceSph hr hθ hw,
    divergence_eq_divergenceSph hr hθ hv,
    sum_partialDeriv_mul_partialDeriv_eq_frame hdv hdw θ φ]
  simp only [fderiv_eq_gradientSph hr hθ hv, fderiv_eq_gradientSph hr hθ hw]
  rw [Finset.sum_comm]
  ring

/-- The integrand of the eigenvalue problem at the radius `κ r`, with `κ = 1`, is the integrand
of (5.8) at `r` for the rescaled profiles. -/
theorem eigenWeakIntegrand_scaleProfile (hκ : κ ≠ 0) (lam : ℝ) (U v w : ℝ → ℝ → Fin 3 → ℝ)
    (q p : ℝ → ℝ → ℝ) (r θ : ℝ) :
    eigenWeakIntegrand 1 lam U v w q p (κ * r) θ =
      eigenWeakIntegrand κ lam (scaleProfile κ U) (scaleProfile κ v) (scaleProfile κ w)
        (scaleProfile κ q) (scaleProfile κ p) r θ := by
  rw [eigenWeakIntegrand, eigenWeakIntegrand, gradientSph_scaleProfile hκ U,
    gradientSph_scaleProfile hκ v, gradientSph_scaleProfile hκ w,
    divergenceSph_scaleProfile hκ v, divergenceSph_scaleProfile hκ w,
    radialDerivSph_scaleProfile v]
  simp only [scaleProfile, Matrix.vecMul_apply_eq_sum, dotProduct, Fin.sum_univ_three,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The weak form (5.8): Cartesian and spherical.** Let `κ > 0` and `R ≥ 0`. Let the profile,
the eigenfunction and the test velocity have components `U`, `v`, `w` that are `C¹` off the axis
for radii below `κR`, let the Cartesian integrand be integrable on `B(0, κR)`, and let the
spherical integrand be even under `θ ↦ π - θ`. Then the Cartesian weak form of
`-L(Ũ) ṽ = λ ṽ` on `B(0, κR)` is `4π κ³` times (5.8), left side minus right side, for the
rescaled profiles with the inner product on `r ≤ R`. For an even profile and an eigenfunction
and test fields of one sector the last hypothesis is `eigenWeakIntegrand_pi_sub`. -/
theorem setIntegral_ball_eigenWeakDensity_eq_sph {U v w : ℝ → ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ → ℝ}
    {R : ℝ} (lam : ℝ) (hκ : 0 < κ) (hR : 0 ≤ R)
    (hU : ∀ r θ, 0 < r → r < κ * R → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry U) (r, θ))
    (hv : ∀ r θ, 0 < r → r < κ * R → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry v) (r, θ))
    (hw : ∀ r θ, 0 < r → r < κ * R → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry w) (r, θ))
    (hint : IntegrableOn (eigenWeakDensity lam (axisymmetricField U) (axisymmetricField v)
      (axisymmetricField w) (axisymmetricFunction q) (axisymmetricFunction p))
      (ball 0 (κ * R)))
    (hsym : ∀ r θ, eigenWeakIntegrand 1 lam U v w q p r (π - θ) =
      eigenWeakIntegrand 1 lam U v w q p r θ) :
    ∫ x in ball (0 : ℝ^3) (κ * R), eigenWeakDensity lam (axisymmetricField U)
        (axisymmetricField v) (axisymmetricField w) (axisymmetricFunction q)
        (axisymmetricFunction p) x =
      4 * π * κ ^ 3 * sphIntegralBall R (eigenWeakIntegrand κ lam (scaleProfile κ U)
        (scaleProfile κ v) (scaleProfile κ w) (scaleProfile κ q) (scaleProfile κ p)) := by
  rw [setIntegral_ball_mul_eq_quadrant_of_profile hκ hR hint
    (fun r θ φ hr hrR hθ ↦ eigenWeakDensity_point lam q p hr hθ (hU r θ hr hrR hθ)
      (hv r θ hr hrR hθ) (hw r θ hr hrR hθ)) hsym, sphIntegralBall]
  simp only [eigenWeakIntegrand_scaleProfile hκ.ne']

/-! ### The weak form (5.9) -/

/-- **The integrand of (5.9) (p. 52).** "`κ⁻¹ (cos β Û · ∇̃_sph Û)ᵀ (cos β V) -
½ (cos² β (cos β Û + sin β ∂_β Û))ᵀ (cos β V) - κ⁻¹ (cos β P̂) d̃iv_sph V -
κ⁻¹ (cos β Q) d̃iv_sph Û + κ⁻² ∇̃_sph Û : ∇̃_sph V`" at `(β, θ)`, for hatted test functions `V`,
`Q`: "taking the physical velocity and scalar test functions to be `cos β V` and `cos β Q`". -/
def hatWeakIntegrand (κ : ℝ) (U V : ℝ → ℝ → Fin 3 → ℝ) (P Q : ℝ → ℝ → ℝ) (β θ : ℝ) : ℝ :=
  κ⁻¹ * (((cos β • U β θ) ᵥ* hatGradient U β θ) ⬝ᵥ (cos β • V β θ)) -
    1 / 2 * ((cos β ^ 2 • (cos β • U β θ + sin β • fun k ↦ deriv (fun b ↦ U b θ k) β)) ⬝ᵥ
      (cos β • V β θ)) -
    κ⁻¹ * (cos β * P β θ * hatDivergence V β θ) - κ⁻¹ * (cos β * Q β θ * hatDivergence U β θ) +
    (κ ^ 2)⁻¹ * ∑ i, ∑ j, hatGradient U β θ i j * hatGradient V β θ i j

/-- **The integrand of p. 51 for the physical fields is the integrand of (5.9).** For `Û`, `V`
that are `C¹` at `(β, θ)`, with `0 < β < π/2`, `0 < θ < π` and `κ > 0`: the spherical integrand
of p. 51 for the physical profiles `cos β Û`, `cos β P̂`, `cos β V`, `cos β Q` at the radius
`κ tan β` is the integrand of (5.9) at `(β, θ)`. The hatted operators are the unhatted ones of
the physical profiles up to `κ⁻¹` (`gradientSph_unhat`, `divergenceSph_unhat`), and the two
drift terms combine by `sin² β + cos² β = 1`. -/
theorem weakIntegrand_unhat {U V : ℝ → ℝ → Fin 3 → ℝ} (P Q : ℝ → ℝ → ℝ) (hκ : 0 < κ)
    (hβ : β ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 π)
    (hU : ContDiffAt ℝ 1 (Function.uncurry U) (β, θ))
    (hV : ContDiffAt ℝ 1 (Function.uncurry V) (β, θ)) :
    weakIntegrand 1 (unhat κ U) (unhat κ V) (unhatScalar κ P) (unhatScalar κ Q) (κ * tan β) θ =
      hatWeakIntegrand κ U V P Q β θ := by
  rw [weakIntegrand, hatWeakIntegrand, gradientSph_unhat hκ hβ hU, gradientSph_unhat hκ hβ hV,
    divergenceSph_unhat hκ hβ hθ hU, divergenceSph_unhat hκ hβ hθ hV,
    radialDerivSph_unhat hκ hβ hU, unhat_mul_tan hκ hβ U θ, unhat_mul_tan hκ hβ V θ,
    unhatScalar_mul_tan hκ hβ P θ, unhatScalar_mul_tan hκ hβ Q θ]
  simp only [Matrix.vecMul_apply_eq_sum, dotProduct, Fin.sum_univ_three, Matrix.smul_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  linear_combination (1 / 2 * U β θ 0 * V β θ 0 * cos β ^ 2 +
    1 / 2 * U β θ 1 * V β θ 1 * cos β ^ 2 + 1 / 2 * U β θ 2 * V β θ 2 * cos β ^ 2) *
    Real.sin_sq_add_cos_sq β

/-- **The weak form (5.9): Cartesian and compactified.** Let `κ > 0`. Let the hatted velocity
and the hatted test velocity `Û`, `V` be `C¹` on `(0, π/2) × (0, π)`, let the Cartesian
integrand of the physical fields `cos β Û`, `cos β P̂`, `cos β V`, `cos β Q` (at the radius
`κ tan β`) be integrable on `ℝ³`, and let the spherical integrand be even under `θ ↦ π - θ`.
Then the Cartesian weak form of p. 51 on the whole space is `4π κ³` times the left side of
(5.9), with the inner product `⟨·,·⟩_sphcv`. For hatted fields of the even sector the last
hypothesis is `weakIntegrand_pi_sub` with `SectorProfile.unhat` and `SectorScalar.unhatScalar`. -/
theorem integral_weakDensity_eq_sphcv {U V : ℝ → ℝ → Fin 3 → ℝ} {P Q : ℝ → ℝ → ℝ} (hκ : 0 < κ)
    (hU : ∀ β θ, β ∈ Ioo 0 (π / 2) → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry U) (β, θ))
    (hV : ∀ β θ, β ∈ Ioo 0 (π / 2) → θ ∈ Ioo 0 π →
      ContDiffAt ℝ 1 (Function.uncurry V) (β, θ))
    (hint : Integrable (weakDensity (axisymmetricField (unhat κ U))
      (axisymmetricField (unhat κ V)) (axisymmetricFunction (unhatScalar κ P))
      (axisymmetricFunction (unhatScalar κ Q))))
    (hsym : ∀ r θ, weakIntegrand 1 (unhat κ U) (unhat κ V) (unhatScalar κ P) (unhatScalar κ Q)
      r (π - θ) = weakIntegrand 1 (unhat κ U) (unhat κ V) (unhatScalar κ P) (unhatScalar κ Q)
      r θ) :
    ∫ x, weakDensity (axisymmetricField (unhat κ U)) (axisymmetricField (unhat κ V))
        (axisymmetricFunction (unhatScalar κ P)) (axisymmetricFunction (unhatScalar κ Q)) x =
      4 * π * κ ^ 3 * sphcvIntegral (hatWeakIntegrand κ U V P Q) := by
  -- the physical profiles are `C¹` at every radius `r > 0`, which is `κ tan (arctan (r/κ))`
  have hβ : ∀ r : ℝ, 0 < r → arctan (r / κ) ∈ Ioo 0 (π / 2) := fun r hr ↦
    ⟨arctan_pos.mpr (div_pos hr hκ), arctan_lt_pi_div_two _⟩
  rw [integral_eq_compactified_quadrant_of_profile hκ hint
    (fun r θ φ hr hθ ↦ weakDensity_point _ _ hr hθ
      (contDiffAt_unhat_arctan (hU _ θ (hβ r hr) hθ))
      (contDiffAt_unhat_arctan (hV _ θ (hβ r hr) hθ))) hsym, sphcvIntegral]
  congr 1
  refine intervalIntegral_congr_Ioo (by positivity) fun β hβ' ↦
    intervalIntegral_congr_Ioo (by positivity) fun θ hθ ↦ ?_
  have hθ' : θ ∈ Ioo 0 π := ⟨hθ.1, hθ.2.trans (by linarith [pi_pos])⟩
  rw [weakIntegrand_unhat P Q hκ hβ' hθ' (hU β θ hβ' hθ') (hV β θ hβ' hθ'),
    tan_eq_sin_div_cos]
  ring

/-! ### Parity sectors -/

/-- **A parity sector for components (Section 5.2, p. 50).** Under `θ ↦ π - θ` the radial and
the azimuthal components take the sign `ε` and the polar component the sign `-ε`. The even
sector is `ε = 1`, the odd sector `ε = -1`. -/
def SectorProfile (ε : ℝ) (u : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ r θ k, u r (π - θ) k = ε * (![1, -1, 1] : Fin 3 → ℝ) k * u r θ k

/-- **A parity sector for a scalar**: under `θ ↦ π - θ` it takes the sign `ε`. -/
def SectorScalar (ε : ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ r θ, p r (π - θ) = ε * p r θ

/-- The physical components `cos β Û` are in the sector of the hatted ones. -/
theorem SectorProfile.unhat {ε : ℝ} {U : ℝ → ℝ → Fin 3 → ℝ} (hU : SectorProfile ε U) (κ : ℝ) :
    SectorProfile ε (unhat κ U) := by
  have hU' : ∀ r θ k, U r (π - θ) k = ε * (![1, -1, 1] : Fin 3 → ℝ) k * U r θ k := hU
  intro r θ k
  simp only [Construction.unhat, compactifiedProfile, hU']
  ring

/-- The physical pressure `cos β P̂` is in the sector of the hatted one. -/
theorem SectorScalar.unhatScalar {ε : ℝ} {P : ℝ → ℝ → ℝ} (hP : SectorScalar ε P) (κ : ℝ) :
    SectorScalar ε (unhatScalar κ P) := by
  have hP' : ∀ r θ, P r (π - θ) = ε * P r θ := hP
  intro r θ
  simp only [Construction.unhatScalar, compactifiedProfile, hP']
  ring

/-- The printed gradient at the reflected angle: the entry `(i, j)` of `∇_sph` takes the sign of
the sector times the signs of the direction `i` and of the component `j`. -/
theorem gradientSph_pi_sub {ε : ℝ} {u : ℝ → ℝ → Fin 3 → ℝ} (hu : SectorProfile ε u) (r θ : ℝ)
    (i j : Fin 3) :
    gradientSph u r (π - θ) i j =
      ε * (![1, -1, 1] : Fin 3 → ℝ) i * (![1, -1, 1] : Fin 3 → ℝ) j * gradientSph u r θ i j := by
  have hR (k : Fin 3) : deriv (fun s ↦ u s (π - θ) k) r =
      ε * (![1, -1, 1] : Fin 3 → ℝ) k * deriv (fun s ↦ u s θ k) r := by
    rw [show (fun s ↦ u s (π - θ) k) = fun s ↦ ε * (![1, -1, 1] : Fin 3 → ℝ) k * u s θ k from
      funext fun s ↦ hu s θ k, deriv_const_mul_field]
  have hΘ (k : Fin 3) : deriv (fun t ↦ u r t k) (π - θ) =
      -(ε * (![1, -1, 1] : Fin 3 → ℝ) k) * deriv (fun t ↦ u r t k) θ :=
    PDE.Analysis.deriv_const_sub_of_reflection (fun t ↦ hu r t k) θ
  have hval (k : Fin 3) : u r (π - θ) k = ε * (![1, -1, 1] : Fin 3 → ℝ) k * u r θ k :=
    hu r θ k
  fin_cases i <;> fin_cases j <;>
    simp only [gradientSph, hR, hΘ, hval, cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    ring

/-- The printed divergence at the reflected angle takes the sign of the sector. -/
theorem divergenceSph_pi_sub {ε : ℝ} {u : ℝ → ℝ → Fin 3 → ℝ} (hu : SectorProfile ε u)
    (r θ : ℝ) : divergenceSph u r (π - θ) = ε * divergenceSph u r θ := by
  have h1 : (fun s ↦ s ^ 2 * u s (π - θ) 0) = fun s ↦ ε * (s ^ 2 * u s θ 0) := by
    funext s
    rw [hu s θ 0]
    simp only [Matrix.cons_val_zero]
    ring
  have h2 : deriv (fun t ↦ u r t 1 * sin t) (π - θ) =
      -(-ε) * deriv (fun t ↦ u r t 1 * sin t) θ :=
    PDE.Analysis.deriv_const_sub_of_reflection (h := fun t ↦ u r t 1 * sin t) (c := -ε)
      (fun t ↦ by
        simp only [hu r t 1, sin_pi_sub, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
        ring) θ
  rw [divergenceSph, divergenceSph, h1, deriv_const_mul_field, h2, sin_pi_sub]
  ring

/-- The term `r ∂_r Ũ` at the reflected angle takes the signs of the components. -/
theorem radialDerivSph_pi_sub {ε : ℝ} {u : ℝ → ℝ → Fin 3 → ℝ} (hu : SectorProfile ε u)
    (r θ : ℝ) (k : Fin 3) :
    radialDerivSph u r (π - θ) k = ε * (![1, -1, 1] : Fin 3 → ℝ) k * radialDerivSph u r θ k := by
  rw [radialDerivSph, radialDerivSph,
    show (fun s ↦ u s (π - θ) k) = fun s ↦ ε * (![1, -1, 1] : Fin 3 → ℝ) k * u s θ k from
      funext fun s ↦ hu s θ k, deriv_const_mul_field]
  ring

/-- **In the even sector the integrand of the weak forms is even under `θ ↦ π - θ`.** If the
velocity and the test velocity are in the even sector (`Ũ_r`, `Ũ_φ` even and `Ũ_θ` odd under
`θ ↦ π - θ`, p. 50) and the pressure and the test pressure are even, then the integrand of the
weak form of p. 51 and of (5.7) takes the same value at `π - θ` and at `θ`. This is the
hypothesis of `weakForm_p51`, `setIntegral_ball_weakDensity_eq_sph` and
`integral_weakDensity_eq_sphcv`. Every term has an even number of sign changes. -/
theorem weakIntegrand_pi_sub (κ : ℝ) {u v : ℝ → ℝ → Fin 3 → ℝ} {p q : ℝ → ℝ → ℝ}
    (hu : SectorProfile 1 u) (hv : SectorProfile 1 v) (hp : SectorScalar 1 p)
    (hq : SectorScalar 1 q) (r θ : ℝ) :
    weakIntegrand κ u v p q r (π - θ) = weakIntegrand κ u v p q r θ := by
  have hu' : ∀ r θ k, u r (π - θ) k = 1 * (![1, -1, 1] : Fin 3 → ℝ) k * u r θ k := hu
  have hv' : ∀ r θ k, v r (π - θ) k = 1 * (![1, -1, 1] : Fin 3 → ℝ) k * v r θ k := hv
  have hp' : ∀ r θ, p r (π - θ) = 1 * p r θ := hp
  have hq' : ∀ r θ, q r (π - θ) = 1 * q r θ := hq
  simp only [weakIntegrand, Matrix.vecMul_apply_eq_sum, dotProduct, Fin.sum_univ_three,
    gradientSph_pi_sub hu, gradientSph_pi_sub hv, divergenceSph_pi_sub hu,
    divergenceSph_pi_sub hv, radialDerivSph_pi_sub hu, hu', hv', hp', hq',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  ring

/-- **For an even profile and fields of one sector the integrand of (5.8) is even under
`θ ↦ π - θ`.** If `Ũ` is in the even sector, the eigenfunction `v` and the test velocity are in
the sector `ε = 1` or `ε = -1`, and `q` and the test pressure take the sign `ε`, then the
integrand of (5.8) takes the same value at `π - θ` and at `θ`. The paper takes `ε = -1`
("we assume `ṽ` is odd", p. 50). This is the hypothesis of
`setIntegral_ball_eigenWeakDensity_eq_sph`. -/
theorem eigenWeakIntegrand_pi_sub (κ lam : ℝ) {U v w : ℝ → ℝ → Fin 3 → ℝ} {q p : ℝ → ℝ → ℝ}
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (hU : SectorProfile 1 U) (hv : SectorProfile ε v)
    (hw : SectorProfile ε w) (hq : SectorScalar ε q) (hp : SectorScalar ε p) (r θ : ℝ) :
    eigenWeakIntegrand κ lam U v w q p r (π - θ) = eigenWeakIntegrand κ lam U v w q p r θ := by
  have hU' : ∀ r θ k, U r (π - θ) k = 1 * (![1, -1, 1] : Fin 3 → ℝ) k * U r θ k := hU
  have hv' : ∀ r θ k, v r (π - θ) k = ε * (![1, -1, 1] : Fin 3 → ℝ) k * v r θ k := hv
  have hw' : ∀ r θ k, w r (π - θ) k = ε * (![1, -1, 1] : Fin 3 → ℝ) k * w r θ k := hw
  have hq' : ∀ r θ, q r (π - θ) = ε * q r θ := hq
  have hp' : ∀ r θ, p r (π - θ) = ε * p r θ := hp
  -- every term carries the factor `ε * ε = 1`
  rcases hε with rfl | rfl
  · simp only [eigenWeakIntegrand, Matrix.vecMul_apply_eq_sum, dotProduct, Fin.sum_univ_three,
      gradientSph_pi_sub hU, gradientSph_pi_sub hv, gradientSph_pi_sub hw,
      divergenceSph_pi_sub hv, divergenceSph_pi_sub hw, radialDerivSph_pi_sub hv, hU', hv', hw',
      hq', hp', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  · simp only [eigenWeakIntegrand, Matrix.vecMul_apply_eq_sum, dotProduct, Fin.sum_univ_three,
      gradientSph_pi_sub hU, gradientSph_pi_sub hv, gradientSph_pi_sub hw,
      divergenceSph_pi_sub hv, divergenceSph_pi_sub hw, radialDerivSph_pi_sub hv, hU', hv', hw',
      hq', hp', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring

/-! ### The sectors and the parity in `z` of Section 5.2 -/

/-- The spherical components of a field with the reflection law `u (σ x) = ε σ (u x)`, on the
meridian of azimuth zero, are a profile of the sector `ε`. This ties `SectorProfile` to the
parities of Section 5.2. -/
theorem sectorProfile_of_reflection {u : ℝ^3 → ℝ^3} {ε : ℝ}
    (hu : ∀ x, u (equatorialReflection x) = ε • equatorialReflection (u x)) :
    SectorProfile ε fun r θ ↦ sphericalComponents u r θ 0 :=
  fun r θ k ↦ inner_frame_pi_sub_of_reflection hu r θ 0 k

/-- The components of a field that is even in `z` (p. 49) are a profile of the even sector. -/
theorem IsEvenInZ.sectorProfile {u : ℝ^3 → ℝ^3} (h : IsEvenInZ u) :
    SectorProfile 1 fun r θ ↦ sphericalComponents u r θ 0 :=
  sectorProfile_of_reflection h.reflection

/-- The components of a field that is odd in `z` (p. 50) are a profile of the odd sector. -/
theorem IsOddInZ.sectorProfile {u : ℝ^3 → ℝ^3} (h : IsOddInZ u) :
    SectorProfile (-1) fun r θ ↦ sphericalComponents u r θ 0 :=
  sectorProfile_of_reflection h.reflection

end NavierStokes.Nonuniqueness.Exact.Construction
