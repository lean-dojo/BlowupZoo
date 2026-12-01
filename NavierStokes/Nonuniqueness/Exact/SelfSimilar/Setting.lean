/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.ProfileScaling
public import PDE.Fluid.NavierStokes.Stationary.Linearization

/-!
# The self-similar setting of Hou, Wang and Yang: (1.4) to (1.9)

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Sections 1.2 and 1.3, p. 3:
the scale-invariant datum `u_in(x) = |x|⁻¹ A(x/|x|)` (1.4), the self-similar solution
`u(t, x) = t^{-1/2} Ũ(x/√t)` (1.5), the profile equation (1.6), which the paper obtains by
"plugging (1.5) into the Navier–Stokes equation", and the linearized operator `L_Ũ` (1.9).

## Motivation

Why does a solution `Ũ` of the profile equation (1.6) give a solution of the Navier–Stokes
equations (1.1), and is nothing lost on the way? Everything after p. 3 works with `Ũ` only, so
this is the step that ties the profile back to the fluid.

## The idea

Write `a = t^{-1/2}`, so that `u(t, x) = a Ũ(a x)` and `p(t, x) = a² P̃(a x)`. Each term of the
momentum equation is `a³` times a term at the point `ξ = a x`: the time derivative is
`-½ a³ (Ũ + ξ·∇Ũ)(ξ)` because `a' = -½ a³`, the convection and the Laplacian are
`a³ ((Ũ·∇)Ũ - ΔŨ)(ξ)`, and the pressure gradient is `a³ ∇P̃(ξ)`. So the residual of (1.1) at
`(t, x)` is `a³` times the residual of (1.6) at `ξ` (`selfSimilar_momentum`). As `a > 0` and
`ξ` runs through all of `ℝ³`, one residual vanishes everywhere exactly when the other does.

## Main results

* `scaleInvariantDatum`, `selfSimilarVelocity`, `selfSimilarPressure`: (1.4), (1.5) and the
  pressure `t⁻¹ P̃(x/√t)`.
* `selfSimilar_momentum` (**all** smooth `Ũ`, differentiable `P̃`, `t > 0`, `x`): the residual
  identity.
* `navierStokes_selfSimilar_iff` (**all**): the self-similar pair solves the momentum equation
  of (1.1) at every point of `(0, ∞) × ℝ³` if and only if `(Ũ, P̃)` solves (1.6) in its pressure
  form at every point.
* `divergence_selfSimilarVelocity` (**all**): `div u(t, x) = t⁻¹ (div Ũ)(x/√t)`.
* `linearizedOperator`, `linearizedOperator_eq_neg` (**all**): `L_Ũ` of (1.9) without the Leray
  projection is minus PDEAtlas's `stationaryVelocityLinearization`, which is why (1.12) has
  `λ̃ < 0` for an unstable eigenvalue.
* `scaleInvariantDatum_smul`, `selfSimilarVelocity_scaleInvariantDatum` (**all** `A` homogeneous
  of degree zero): the datum is homogeneous of degree `-1`, so it is its own self-similar
  profile at every time.

## Readings

* (1.6) is used in its pressure form, `-½ Ũ - ½ ξ·∇Ũ + (Ũ·∇)Ũ - ΔŨ + ∇P̃ = 0`. The paper says
  that "the pressure and the Leray projection formulations are interchangeable"; the passage
  between them for the exact profile is part of its regularity.
* "Solves (1.1)" is the momentum equation at every point of `(0, ∞) × ℝ³`, with the time
  derivative of `t ↦ u(t, x)` and the spatial operators of the slice `u(t, ·)`.
* The statements about the works [1], [27], [31], [32] on pp. 3-4 have no counterpart.

## Relations

Uses PDEAtlas's `dilateField`, `hasDerivAt_dilateField_apply`, `nonlinearField_dilateField` and
`partialDeriv_dilateField`. `hasDerivAt_selfSimilarVelocity` is the time derivative
`hasDerivAt_physicalProfileField` of PDEAtlas for any smooth field instead of the field of an
unstable profile. The profile equation is the field `profile_eq` of `Exact.UnstableProfile`, so
`navierStokes_selfSimilar_iff` applies to every such profile.

## What stays open

Nothing of (1.4) to (1.9) in pressure form. The boundary condition (1.7), the perturbation
equation (1.10) with its linear part (1.11), and Remark 2 are in `Exact.SelfSimilar.Perturbation`.
The passage between the pressure form and the form with the Leray projection is not proved here.
-/

@[expose] public noncomputable section

open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

variable {U : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {A : ℝ^3 → ℝ^3}

/-- **(1.4)**: the scale-invariant datum `u_in(x) = |x|⁻¹ A(x/|x|)`, for `A` homogeneous of
degree zero. -/
def scaleInvariantDatum (A : ℝ^3 → ℝ^3) (x : ℝ^3) : ℝ^3 :=
  ‖x‖⁻¹ • A x

/-- **(1.5)**: the self-similar velocity `u(t, x) = t^{-1/2} Ũ(x/√t)`. -/
def selfSimilarVelocity (U : ℝ^3 → ℝ^3) (t : ℝ) : ℝ^3 → ℝ^3 :=
  dilateField (√t)⁻¹ U

/-- The pressure `p(t, x) = t⁻¹ P̃(x/√t)` of the self-similar solution. -/
def selfSimilarPressure (P : ℝ^3 → ℝ) (t : ℝ) (x : ℝ^3) : ℝ :=
  t⁻¹ * P ((√t)⁻¹ • x)

/-- The self-similar velocity at `(t, x)` is `t^{-1/2} Ũ(x/√t)`. -/
theorem selfSimilarVelocity_apply (U : ℝ^3 → ℝ^3) (t : ℝ) (x : ℝ^3) :
    selfSimilarVelocity U t x = (√t)⁻¹ • U ((√t)⁻¹ • x) :=
  rfl

/-- The factor `a(t) = t^{-1/2}` has the derivative `-½ a³`. -/
theorem hasDerivAt_inv_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (√s)⁻¹) (-(1 / 2) * (√t)⁻¹ ^ 3) t := by
  have hs : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  convert (Real.hasDerivAt_sqrt ht.ne').inv hs using 1
  field_simp

/-- **The time derivative of the self-similar velocity**:
`∂ₜ (a Ũ(a x)) = -½ a³ (Ũ + ξ·∇Ũ)(a x)` with `a = t^{-1/2}`. -/
theorem hasDerivAt_selfSimilarVelocity (hU : ContDiff ℝ (⊤ : ℕ∞) U) {t : ℝ} (ht : 0 < t)
    (x : ℝ^3) :
    HasDerivAt (fun s ↦ selfSimilarVelocity U s x)
      ((-(1 / 2) * (√t)⁻¹ ^ 3) • SpectralProfile.velocityDrift U ((√t)⁻¹ • x)) t :=
  (hasDerivAt_dilateField_apply hU _ x).scomp t (hasDerivAt_inv_sqrt ht)

/-- **The pressure gradient of the self-similar solution**: `∇ (a² P̃(a x)) = a³ ∇P̃(a x)` with
`a = t^{-1/2}`. -/
theorem hasGradientAt_selfSimilarPressure (hP : Differentiable ℝ P) {t : ℝ} (ht : 0 < t)
    (x : ℝ^3) :
    HasGradientAt (selfSimilarPressure P t) ((√t)⁻¹ ^ 3 • gradient P ((√t)⁻¹ • x)) x := by
  have hat : t⁻¹ = (√t)⁻¹ ^ 2 := by rw [inv_pow, Real.sq_sqrt ht.le]
  have hg : HasGradientAt P (gradient P ((√t)⁻¹ • x)) ((√t)⁻¹ • x) := (hP _).hasGradientAt
  have h1 : HasFDerivAt (fun y : ℝ^3 ↦ (√t)⁻¹ • y) ((√t)⁻¹ • ContinuousLinearMap.id ℝ (ℝ^3)) x :=
    (hasFDerivAt_id x).fun_const_smul _
  have h2 : HasFDerivAt (selfSimilarPressure P t) _ x :=
    (hg.hasFDerivAt.comp x h1).const_mul t⁻¹
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h2 using 1
  ext v
  simp [hat]
  ring

/-- **"Plugging (1.5) into the Navier–Stokes equation, we obtain (1.6)"**, as an identity. At
every `t > 0` and `x`, the residual `∂ₜu + (u·∇)u - Δu + ∇p` of the momentum equation of (1.1)
for the self-similar pair is `t^{-3/2}` times the residual
`-½ Ũ - ½ ξ·∇Ũ + (Ũ·∇)Ũ - ΔŨ + ∇P̃` of (1.6) at `ξ = x/√t`. Each of the three terms carries
the factor `a³`, `a = t^{-1/2}`. -/
theorem selfSimilar_momentum (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hP : Differentiable ℝ P) {t : ℝ}
    (ht : 0 < t) (x : ℝ^3) :
    deriv (fun s ↦ selfSimilarVelocity U s x) t + nonlinearField (selfSimilarVelocity U t) x +
        gradient (selfSimilarPressure P t) x =
      (√t)⁻¹ ^ 3 • (stationaryVelocityOperator U ((√t)⁻¹ • x) + gradient P ((√t)⁻¹ • x)) := by
  rw [(hasDerivAt_selfSimilarVelocity hU ht x).deriv, selfSimilarVelocity,
    nonlinearField_dilateField hU, (hasGradientAt_selfSimilarPressure hP ht x).gradient]
  unfold stationaryVelocityOperator PDE.advectiveDerivative SpectralProfile.velocityDrift
    nonlinearField
  module

/-- **The self-similar field solves (1.1) if and only if the profile solves (1.6).** For a
smooth `Ũ` and a differentiable `P̃`: the pair `u(t, x) = t^{-1/2} Ũ(x/√t)`,
`p(t, x) = t⁻¹ P̃(x/√t)` satisfies the momentum equation `∂ₜu + (u·∇)u - Δu + ∇p = 0` at every
point of `(0, ∞) × ℝ³` exactly when `-½ Ũ - ½ ξ·∇Ũ + (Ũ·∇)Ũ - ΔŨ + ∇P̃ = 0` at every `ξ`.
This is the step from (1.5) to (1.6) on p. 3, and nothing is lost in it. -/
theorem navierStokes_selfSimilar_iff (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hP : Differentiable ℝ P) :
    (∀ t, 0 < t → ∀ x, deriv (fun s ↦ selfSimilarVelocity U s x) t +
        nonlinearField (selfSimilarVelocity U t) x + gradient (selfSimilarPressure P t) x = 0) ↔
      ∀ ξ, stationaryVelocityOperator U ξ + gradient P ξ = 0 := by
  refine ⟨fun h ξ ↦ ?_, fun h t ht x ↦ ?_⟩
  · have h1 := h 1 one_pos ξ
    rw [selfSimilar_momentum hU hP one_pos] at h1
    simpa using h1
  · rw [selfSimilar_momentum hU hP ht, h, smul_zero]

/-- **The divergence of the self-similar velocity**: `div u(t, x) = a² (div Ũ)(a x)` with
`a = t^{-1/2}`. So `u(t)` is divergence-free exactly when `Ũ` is, the second line of (1.6). -/
theorem divergence_selfSimilarVelocity (hU : ContDiff ℝ (⊤ : ℕ∞) U) (t : ℝ) (x : ℝ^3) :
    PDE.divergence (selfSimilarVelocity U t) x =
      (√t)⁻¹ ^ 2 * PDE.divergence U ((√t)⁻¹ • x) := by
  have hd : Differentiable ℝ (dilateField (√t)⁻¹ U) :=
    (contDiff_dilateField _ hU).differentiable (by simp)
  have hdU : Differentiable ℝ U := hU.differentiable (by simp)
  unfold PDE.divergence selfSimilarVelocity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← PDE.partialDeriv_apply i i (hd x), ← PDE.partialDeriv_apply i i (hdU _),
    partialDeriv_dilateField hU, PiLp.smul_apply, smul_eq_mul, sq]

/-- **The linearized operator `L_Ũ` of (1.9)**, without the Leray projection:
`L_Ũ v = ½ v + ½ ξ·∇v - (Ũ·∇v + v·∇Ũ) + Δv`. -/
def linearizedOperator (U v : ℝ^3 → ℝ^3) (ξ : ℝ^3) : ℝ^3 :=
  (1 / 2 : ℝ) • v ξ + (1 / 2 : ℝ) • fderiv ℝ v ξ ξ -
    (PDE.advectiveDerivative U v ξ + PDE.advectiveDerivative v U ξ) + PDE.laplacian v ξ

/-- `L_Ũ` of (1.9) is minus the linearization of the stationary operator of (1.6). This is the
sign that the paper flips in (1.12): an eigenvalue `μ > 0` of `L_Ũ` is `λ̃ = -μ < 0` there. -/
theorem linearizedOperator_eq_neg (U v : ℝ^3 → ℝ^3) (ξ : ℝ^3) :
    linearizedOperator U v ξ = -stationaryVelocityLinearization U v ξ := by
  unfold linearizedOperator stationaryVelocityLinearization
  module

/-- The datum (1.4) is homogeneous of degree `-1`: `u_in(c x) = c⁻¹ u_in(x)` for `c > 0`. -/
theorem scaleInvariantDatum_smul (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x) (x : ℝ^3) {c : ℝ}
    (hc : 0 < c) : scaleInvariantDatum A (c • x) = c⁻¹ • scaleInvariantDatum A x := by
  simp only [scaleInvariantDatum, hA x c hc, norm_smul, Real.norm_of_nonneg hc.le, mul_inv,
    smul_smul]

/-- **The datum (1.4) is its own self-similar profile.** For `A` homogeneous of degree zero,
`t^{-1/2} u_in(x/√t) = u_in(x)` at every `t > 0`: the datum is scale invariant, which is why a
solution of the form (1.5) can have it as initial value. -/
theorem selfSimilarVelocity_scaleInvariantDatum (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x)
    {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    selfSimilarVelocity (scaleInvariantDatum A) t x = scaleInvariantDatum A x := by
  have hs : 0 < (√t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  rw [selfSimilarVelocity_apply, scaleInvariantDatum_smul hA x hs, smul_smul,
    mul_inv_cancel₀ hs.ne', one_smul]

end NavierStokes.Nonuniqueness.Exact
