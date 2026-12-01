/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.SelfSimilar.Atlas
import NavierStokes.Periodic.Periodize.PDE
import NavierStokes.R3.Scaling.Viscosity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PDE.FDeriv.Operators
import Questions.NavierStokes

/-!
# The Navier–Stokes residual of a self-similar pair

## Motivation

Which equations must the profiles of an exactly self-similar pair satisfy for the pair to
solve the Navier–Stokes momentum equation, at Leray's exponents `α = β = 1/2` and at any other
speed exponent, and what force does such a pair need otherwise? The first part belongs to
question `zoom` (Hou's fifth question; thought experiment `zoom` of the site). The second part
belongs to question `unforced`, which comes from Hou's second question: the statements are
about exactly self-similar pairs, not about the force of the forced blowup. This file computes
the residual of a self-similar pair, which is that force, and compares powers of the remaining
time. It proves no bound for it.

## The idea

A self-similar velocity is a power of the remaining time times a fixed profile, read at a
rescaled point; the pressure has the square of that power. Each term of the momentum equation
is then again a power of the remaining time times a vector that depends on the rescaled point
only: a derivative in time costs one power, a derivative in space the power of the length, and
the nonlinear term has the amplitude squared. So the residual is a sum of three such terms,
and when two of the powers differ, their coefficients must vanish separately.

In formulas, let `U` be a `C²` velocity profile and `P` a pressure profile on `ℝ³`, `α`, `β`
real exponents, and

`u = field α β U`, `p = field (2 * α) β P`,

so `u (t, x) = (1 - t)^(-α) • U ((1 - t)^(-β) • x)` and
`p (t, x) = (1 - t)^(-2α) • P ((1 - t)^(-β) • x)`. With `τ = 1 - t` and `y = τ^(-β) • x`, the
residual `∂ₜu + (u · ∇)u - ν Δu + ∇p` at viscosity `ν` is

`τ^(-(α + 1)) • (α • U y + β • DU(y) y) + τ^(-(2α + β)) • (DU(y) (U y) + ∇P(y))`
`- (ν * τ^(-(α + 2β))) • ΔU(y)`:

a derivative in time costs `τ⁻¹`, a derivative in space `τ^(-β)`, and the nonlinear term has
the amplitude squared. For `β = 1/2` the first and the third power agree, and the residual is a
combination of two vectors that depend on `y` only, the *drift defect* and the *Euler defect*,
with the powers `τ^(-(α + 1))` and `τ^(-(2α + 1/2))`. These powers are different unless
`α = 1/2`. Two different powers of `τ` are independent. So for `α ≠ 1/2` the pair solves the
equations at the times close to `1` if and only if both defects vanish at every point: the
profile solves a linear drift-diffusion equation and the stationary Euler momentum equation at
once (no condition on the divergence is part of these statements).
For `α = 1/2` the residual vanishes if and only if the sum of the defects vanishes: the momentum
equation of Leray's profile system (the condition `div U = 0` of that system is not imposed).

The same holds for a pair `(u, p)` that is self-similar on a cylinder `T < t < 1`, `‖x‖ < ρ`
only, and solves the equations there: the conditions on the profiles are still conditions at
every point `y` of the whole space, because every `y` is the self-similar variable of points
`(1 - τ, τ^(1/2) • y)` of the cylinder, for all small `τ > 0`.

## Main results

The statements are for all pressure profiles `P` and all velocity profiles `U` on `ℝ³` that
are `C²` at the point (`C²` everywhere in the equivalences), all real `ν`, `α`, all times
`t < 1` (all real `β` in the formula; the equivalences are for `β = 1/2` and `T < 1`). They are
about the momentum equation: the divergence does not appear. Example profiles are in
`NavierStokes/SelfSimilar/Strain.lean`. Below, `τ = 1 - t` and `y = τ^(-β) • x`.

* **definition** `NavierStokes.SelfSimilar.driftDefect`: the vector
  `driftDefect ν α β U y = α • U y + β • DU(y) y - ν • ΔU(y)`, with Mathlib's `Δ`, on a
  finite-dimensional real inner product space.
* **definition** `NavierStokes.SelfSimilar.eulerDefect`: the vector
  `eulerDefect U P y = DU(y) (U y) + ∇P(y)`, the residual of the stationary Euler momentum
  equation, with Mathlib's `∇`, on a real Hilbert space.
* **general lemma** `NavierStokes.SelfSimilar.residual_field`: the formula above, for all real `ν`,
  `α`, `β`, every `t < 1`, every pressure profile and every velocity profile that is `C²` at the
  point `y`.
* **general lemma** `NavierStokes.SelfSimilar.residual_field_half`: for `β = 1/2` the residual is
  `τ^(-(α + 1)) • driftDefect ν α (1/2) U y + τ^(-(2α + 1/2)) • eulerDefect U P y`.
* **general lemma** `NavierStokes.SelfSimilar.residual_leray`: for `α = β = 1/2` the residual is
  `τ^(-3/2) • (driftDefect ν (1/2) (1/2) U y + eulerDefect U P y)`.
* **all** `NavierStokes.SelfSimilar.defects_eq_zero_of_residual_eq_zero`: for `β = 1/2` and
  `α ≠ 1/2`, if the residual vanishes at the points `(1 - τ, τ^(1/2) • y)` for all small
  `τ > 0`, both defects vanish at `y`.
* **all** `NavierStokes.SelfSimilar.residual_leray_eq_zero_iff`: for `α = β = 1/2`, `T < 1`
  and a `C²` velocity profile, the residual vanishes for `T < t < 1` and all `x` if and only
  if the sum of the defects vanishes at every point. This is the momentum equation of Leray's
  profile system; incompressibility is not imposed.
* **all** `NavierStokes.SelfSimilar.residual_eq_zero_iff`: for `β = 1/2`, `α ≠ 1/2`, `T < 1`
  and a `C²` velocity profile, the residual vanishes for `T < t < 1` and all `x` if and only
  if both defects vanish at every point.
* **general lemma** `NavierStokes.SelfSimilar.SelfSimilarOn.residual_eq`: the residual of a pair
  that is self-similar on a neighbourhood of a point is the residual of the pair of self-similar
  fields.
* **all** `NavierStokes.SelfSimilar.SelfSimilarOn.residual_leray_eq_zero_iff`: the equivalence
  at Leray's exponents for a pair that is self-similar on a cylinder `T < t < 1`, `‖x‖ < ρ`
  (`T < 1`, `ρ > 0`), with the residual required to vanish on the cylinder only.
* **all** `NavierStokes.SelfSimilar.SelfSimilarOn.residual_eq_zero_iff`: the equivalence for
  `β = 1/2`, `α ≠ 1/2` for such a pair.

## Relations

* Uses `field`, `cylinder`, `SelfSimilarOn`, `eq_zero_of_rpow_smul_add_eq_zero`,
  `isOpen_cylinder` and `exists_forall_mem_cylinder` of `NavierStokes/SelfSimilar/Basic.lean`,
  and `hasDerivAt_field` of `NavierStokes/SelfSimilar/Atlas.lean` (the lemma of LeanPDE for the
  derivative in time); the spatial terms are
  `NavierStokesR3.ViscosityScaling.rescale_advection`,
  `NavierStokesR3.ViscosityScaling.rescale_laplacian` and
  `NavierStokesR3.ViscosityScaling.rescale_gradient`; the comparison with Mathlib's Laplacian
  is `ContDiffAt.coordinate_laplacian_eq_laplacian` of LeanPDE; the locality of the residual is
  `NavierStokes.PeriodicLocalization.residual_viscosity_congr`.
* Supporting lemmas: `driftDefect_eq_similarityGenerator` (the drift defect is the similarity
  generator of LeanPDE minus the viscous term), `spatialLaplacian_eq_laplacian` and
  `pressureGradient_eq_gradient` (the coordinate Laplacian and the pressure gradient of
  `NavierStokes.ProblemStatement` are Mathlib's `Δ`, for a time slice that is `C²` at the
  point, and `∇`, with no hypothesis, of the time slice), `temporalDerivative_field`,
  `advection_field`, `spatialLaplacian_field` and `pressureGradient_field` (the four terms of
  the residual for a self-similar field), `residual_field_half_zoom` and
  `residual_leray_zoom_eq_zero_iff` (the residual at the time `1 - τ` and the point
  `τ^(1/2) • y`, in terms of `τ` and `y`).
* `spatialLaplacian_eq_laplacian` and `pressureGradient_eq_gradient` contain the private lemmas
  `laplacian_eq` and `gradient_eq` of `NavierStokes.Comparator.Bridge.Periodic` (not changed
  here).
* `residual_field_half` is `residual_field` at `β = 1/2`, and `residual_leray` is
  `residual_field_half` at `α = 1/2`. `residual_eq_zero_iff` follows from
  `residual_field_half` and `defects_eq_zero_of_residual_eq_zero`, and
  `residual_leray_eq_zero_iff` from `residual_leray`. The cylinder versions are the
  whole-space versions and `SelfSimilarOn.residual_eq`.
* Used by `NavierStokes/SelfSimilar/OffCritical.lean`: with the Liouville theorems of
  `NavierStokes/SelfSimilar/Liouville.lean` for the drift defect, the splitting shows, for
  `β = 1/2`, `α > 0`, `α ≠ 1/2` and `ν ≥ 0`, that a velocity profile with the decay or the bound
  of the statements there is zero.
* The residual scaling of the parabolic zoom, `NavierStokes.Experiments.Zoom.residual_zoom`
  (the residual of `l u (1 + l² (t - 1), l x)` is `l³` times the residual), is the invariance
  behind the case `α = β = 1/2`: there all three powers of `residual_field` agree.

## What stays open

* Nothing is proved here about the existence or the absence of profiles with vanishing
  defects; for `α ≠ 1/2` see `NavierStokes/SelfSimilar/OffCritical.lean`. For `α = β = 1/2`,
  Nečas, Růžička and Šverák and Tsai exclude nonzero divergence-free solutions of the full
  Leray system in their stated classes. Those results are not formalized here.
* The pressure is assumed to be self-similar, with the speed exponent `2 * α` and the length
  exponent of the velocity. Nothing is said about a self-similar velocity with another
  pressure.
* For `β ≠ 1/2` this file contains only the formula `residual_field`, not a criterion for the
  residual to vanish (there three powers have to be compared).
* The profiles are classical: `U` is `C²` at the point `y` in the formulas and `C²` on the
  whole space in the equivalences. This is a hypothesis on the profile. It is not derived from
  the regularity of a field that is self-similar on a cylinder. There is no statement for weak
  solutions.
* The pair has to be self-similar on a neighbourhood of the points where the residual is
  taken, because the residual contains derivatives. Nothing is said about a pair that is
  self-similar on a set with empty interior, such as an axis.
* The condition `div u = 0` and a force are not treated: the statements are about the residual
  `NavierStokesR3.ProblemStatement.navierStokesResidual` only.

## Implementation notes

The spatial operators are not differentiated by hand: at a fixed time the field is the spatial
rescaling `NavierStokesR3.ViscosityScaling.rescale` of the profile. The derivatives are Fréchet
derivatives `fderiv`, which are zero where a map is not differentiable. For this reason the
formulas need no hypothesis on the pressure profile: both sides contain the same derivative of
`P`.

## References

* J. Leray, *Sur le mouvement d'un liquide visqueux emplissant l'espace*, Acta Math. 63 (1934),
  193–248: the self-similar form and its profile equation.
* J. Nečas, M. Růžička, V. Šverák, *On Leray's self-similar solutions of the Navier–Stokes
  equations*, Acta Math. 176 (1996), 283–294.
* T.-P. Tsai, *On Leray's self-similar solutions of the Navier–Stokes equations satisfying
  local energy estimates*, Arch. Rational Mech. Anal. 143 (1998), 29–51.
-/

noncomputable section

open NavierStokes.ProblemStatement (Space VelocityField PressureField temporalDerivative
  spatialDerivative advection spatialLaplacian pressureGradient coordinateVector)
open NavierStokesR3.ProblemStatement (navierStokesResidual)
open NavierStokesR3.ViscosityScaling (rescale rescale_advection rescale_laplacian
  rescale_gradient)
open scoped Gradient Laplacian Topology

namespace NavierStokes.SelfSimilar

/-! ## The two defects of a profile -/

/-- The *drift defect* of a profile `U` at the point `y`, for the viscosity `ν` and the
exponents `α`, `β`: the vector `α • U y + β • DU(y) y - ν • ΔU(y)`, with Mathlib's Laplacian. For
`β = 1/2` it is the coefficient of `(1 - t)^(-(α + 1))` in the Navier–Stokes residual of a
self-similar pair (`residual_field_half`). -/
def driftDefect {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (ν α β : ℝ) (U : E → F)
    (y : E) : F :=
  α • U y + β • fderiv ℝ U y y - ν • Δ U y

/-- The *Euler defect* of a velocity profile `U` and a pressure profile `P` at the point `y`:
the vector `DU(y) (U y) + ∇P(y)`, with Mathlib's gradient. It is the residual of the stationary
Euler momentum equation (its vanishing says nothing about the divergence of `U`), and the
coefficient of `(1 - t)^(-(2α + β))` in the Navier–Stokes residual of a self-similar pair
(`residual_field`). -/
def eulerDefect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E → E) (P : E → ℝ) (y : E) : E :=
  fderiv ℝ U y (U y) + ∇ P y

/-- **The drift defect and the similarity generator of LeanPDE.** On `ℝⁿ` the drift defect of a
profile is `similarityGenerator α β U y - ν • ΔU(y)`, with the similarity generator
`α • U y + β • DU(y) y` of `PDE.Representations.Similarity`. The two sides are equal by
definition. -/
theorem driftDefect_eq_similarityGenerator {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ν α β : ℝ) (U : EuclideanSpace ℝ (Fin n) → F)
    (y : EuclideanSpace ℝ (Fin n)) :
    driftDefect ν α β U y =
      PDE.Representations.Similarity.similarityGenerator α β U y - ν • Δ U y := rfl

/-! ## The operators of the problem statement and Mathlib's operators -/

/-- **The coordinate Laplacian is Mathlib's Laplacian.** If the time slice `y ↦ u (t, y)` of a
velocity field is `C²` at `x`, the Laplacian `∑ᵢ ∂ᵢ∂ᵢu` of `NavierStokes.ProblemStatement` at
`(t, x)` is Mathlib's Laplacian of the time slice at `x`. -/
theorem spatialLaplacian_eq_laplacian {u : VelocityField} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ 2 (fun y : Space ↦ u (t, y)) x) :
    spatialLaplacian u t x = Δ (fun y : Space ↦ u (t, y)) x :=
  hu.coordinate_laplacian_eq_laplacian

/-- **The pressure gradient is Mathlib's gradient.** The gradient `∑ᵢ (∂ᵢp) eᵢ` of
`NavierStokes.ProblemStatement` at `(t, x)` is Mathlib's gradient of the time slice
`y ↦ p (t, y)` at `x`. No regularity is assumed: both sides are built from the same Fréchet
derivative. -/
theorem pressureGradient_eq_gradient (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient p t x = ∇ (fun y : Space ↦ p (t, y)) x := by
  apply InnerProductSpace.ext_inner_left_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  intro i
  simp [pressureGradient, coordinateVector, EuclideanSpace.basisFun_apply,
    inner_gradient_right, EuclideanSpace.inner_single_left, Pi.single_apply]

/-! ## The four terms of the residual -/

/-- **The time derivative of a self-similar velocity.** For `t < 1` and a profile `U`
differentiable at `y = (1 - t)^(-β) • x`, the time derivative of `field α β U` at `(t, x)` is
`(1 - t)^(-(α + 1)) • (α • U y + β • DU(y) y)`. -/
theorem temporalDerivative_field (α β : ℝ) {U : Space → Space} {t : ℝ} (ht : t < 1)
    (x : Space) (hU : DifferentiableAt ℝ U ((1 - t) ^ (-β) • x)) :
    temporalDerivative (field α β U) t x =
      (1 - t) ^ (-(α + 1)) • (α • U ((1 - t) ^ (-β) • x) +
        β • fderiv ℝ U ((1 - t) ^ (-β) • x) ((1 - t) ^ (-β) • x)) := by
  have h := (hasDerivAt_field α β ht x hU).deriv
  simp only [temporalDerivative]
  exact h

/-- **The advection term of a self-similar velocity.** For `t < 1` and every profile `U`, the
term `(u · ∇)u` of `u = field α β U` at `(t, x)` is `(1 - t)^(-(2α + β)) • DU(y) (U y)`, with
`y = (1 - t)^(-β) • x`. -/
theorem advection_field (α β : ℝ) (U : Space → Space) {t : ℝ} (ht : t < 1) (x : Space) :
    advection (field α β U) t x =
      (1 - t) ^ (-(2 * α + β)) •
        fderiv ℝ U ((1 - t) ^ (-β) • x) (U ((1 - t) ^ (-β) • x)) := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hpow : ((1 - t) ^ (-α)) ^ 2 * (1 - t) ^ (-β) = (1 - t) ^ (-(2 * α + β)) := by
    rw [pow_two, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1
    ring
  have hslice : advection (field α β U) t x =
      advection (rescale ((1 - t) ^ (-α)) ((1 - t) ^ (-β)) (fun z ↦ U z.2)) t x := by
    simp only [advection, spatialDerivative]
    rfl
  have hprofile : advection (fun z : ℝ × Space ↦ U z.2) t ((1 - t) ^ (-β) • x) =
      fderiv ℝ U ((1 - t) ^ (-β) • x) (U ((1 - t) ^ (-β) • x)) := rfl
  rw [hslice, rescale_advection, hprofile, hpow]

/-- **The Laplacian of a self-similar velocity.** For `t < 1` and a profile `U` that is `C²` at
`y = (1 - t)^(-β) • x`, the coordinate Laplacian of `field α β U` at `(t, x)` is
`(1 - t)^(-(α + 2β)) • ΔU(y)`, with Mathlib's Laplacian of the profile. -/
theorem spatialLaplacian_field (α β : ℝ) {U : Space → Space} {t : ℝ} (ht : t < 1) (x : Space)
    (hU : ContDiffAt ℝ 2 U ((1 - t) ^ (-β) • x)) :
    spatialLaplacian (field α β U) t x =
      (1 - t) ^ (-(α + 2 * β)) • Δ U ((1 - t) ^ (-β) • x) := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hpow : (1 - t) ^ (-α) * ((1 - t) ^ (-β)) ^ 2 = (1 - t) ^ (-(α + 2 * β)) := by
    rw [pow_two, ← Real.rpow_add hτ, ← Real.rpow_add hτ]
    congr 1
    ring
  have hslice : spatialLaplacian (field α β U) t x =
      spatialLaplacian (rescale ((1 - t) ^ (-α)) ((1 - t) ^ (-β)) (fun z ↦ U z.2)) t x := by
    simp only [spatialLaplacian, spatialDerivative]
    rfl
  have hprofile : spatialLaplacian (fun z : ℝ × Space ↦ U z.2) t ((1 - t) ^ (-β) • x) =
      Δ U ((1 - t) ^ (-β) • x) :=
    spatialLaplacian_eq_laplacian (u := fun z ↦ U z.2) (t := t) hU
  rw [hslice, rescale_laplacian, hprofile, hpow]

/-- **The gradient of a self-similar pressure.** For `t < 1` and every profile `P`, the
gradient of `field γ β P` at `(t, x)` is `(1 - t)^(-(γ + β)) • ∇P(y)`, with
`y = (1 - t)^(-β) • x` and Mathlib's gradient of the profile. -/
theorem pressureGradient_field (γ β : ℝ) (P : Space → ℝ) {t : ℝ} (ht : t < 1) (x : Space) :
    pressureGradient (field γ β P) t x =
      (1 - t) ^ (-(γ + β)) • ∇ P ((1 - t) ^ (-β) • x) := by
  have hτ : 0 < 1 - t := sub_pos.2 ht
  have hpow : (1 - t) ^ (-γ) * (1 - t) ^ (-β) = (1 - t) ^ (-(γ + β)) := by
    rw [← Real.rpow_add hτ, neg_add]
  have hslice : pressureGradient (field γ β P) t x =
      pressureGradient (rescale ((1 - t) ^ (-γ)) ((1 - t) ^ (-β)) (fun z ↦ P z.2)) t x := by
    simp only [pressureGradient]
    rfl
  have hprofile : pressureGradient (fun z : ℝ × Space ↦ P z.2) t ((1 - t) ^ (-β) • x) =
      ∇ P ((1 - t) ^ (-β) • x) :=
    pressureGradient_eq_gradient (fun z ↦ P z.2) t _
  rw [hslice, rescale_gradient, hprofile, hpow]

/-! ## The residual -/

/-- **The Navier–Stokes residual of a self-similar pair.** Let `ν`, `α`, `β` be real, `t < 1`,
`x` a point, `y = (1 - t)^(-β) • x`, and let the velocity profile `U` be `C²` at `y`. For every
pressure profile `P`, the residual `∂ₜu + (u · ∇)u - ν Δu + ∇p` of `u = field α β U` and
`p = field (2 * α) β P` at `(t, x)` is

`(1 - t)^(-(α + 1)) • (α • U y + β • DU(y) y) + (1 - t)^(-(2α + β)) • (DU(y) (U y) + ∇P(y))`
`- (ν * (1 - t)^(-(α + 2β))) • ΔU(y)`.

Why it matters: it shows which powers of `1 - t` the three parts of the equations carry for a
self-similar pair, and so which equations the profiles must solve. The residual is the force
that the pair needs; the statement is no bound for the force of the forced blowup. Idea of the
proof: the chain rule for each term (`temporalDerivative_field`, `advection_field`,
`spatialLaplacian_field`, `pressureGradient_field`). -/
@[answers zoom : lemma]
theorem residual_field (ν α β : ℝ) {U : Space → Space} (P : Space → ℝ) {t : ℝ} (ht : t < 1)
    (x : Space) (hU : ContDiffAt ℝ 2 U ((1 - t) ^ (-β) • x)) :
    navierStokesResidual ν (field α β U) (field (2 * α) β P) t x =
      (1 - t) ^ (-(α + 1)) • (α • U ((1 - t) ^ (-β) • x) +
          β • fderiv ℝ U ((1 - t) ^ (-β) • x) ((1 - t) ^ (-β) • x)) +
        (1 - t) ^ (-(2 * α + β)) •
          (fderiv ℝ U ((1 - t) ^ (-β) • x) (U ((1 - t) ^ (-β) • x)) +
            ∇ P ((1 - t) ^ (-β) • x)) -
        (ν * (1 - t) ^ (-(α + 2 * β))) • Δ U ((1 - t) ^ (-β) • x) := by
  rw [navierStokesResidual, temporalDerivative_field α β ht x (hU.differentiableAt (by norm_num)),
    advection_field α β U ht x, spatialLaplacian_field α β ht x hU,
    pressureGradient_field (2 * α) β P ht x]
  simp only [smul_add, smul_smul]
  abel

/-- **The residual for the length exponent `1/2`.** Let `ν`, `α` be real, `t < 1`, `x` a point,
`y = (1 - t)^(-1/2) • x`, and let the velocity profile `U` be `C²` at `y`. For every pressure
profile `P`, the residual of `field α (1/2) U` and `field (2 * α) (1/2) P` at `(t, x)` is

`(1 - t)^(-(α + 1)) • driftDefect ν α (1/2) U y + (1 - t)^(-(2α + 1/2)) • eulerDefect U P y`.

Why it matters: at the diffusive length the time derivative and the viscous term carry the
same power of `1 - t`, so two powers remain, each with one vector that depends on `y` only.
Proof: `residual_field` at `β = 1/2`. -/
theorem residual_field_half (ν α : ℝ) {U : Space → Space} (P : Space → ℝ) {t : ℝ} (ht : t < 1)
    (x : Space) (hU : ContDiffAt ℝ 2 U ((1 - t) ^ (-(1 / 2 : ℝ)) • x)) :
    navierStokesResidual ν (field α (1 / 2) U) (field (2 * α) (1 / 2) P) t x =
      (1 - t) ^ (-(α + 1)) • driftDefect ν α (1 / 2) U ((1 - t) ^ (-(1 / 2 : ℝ)) • x) +
        (1 - t) ^ (-(2 * α + 1 / 2)) • eulerDefect U P ((1 - t) ^ (-(1 / 2 : ℝ)) • x) := by
  rw [residual_field ν α (1 / 2) P ht x hU, driftDefect, eulerDefect,
    show α + 2 * (1 / 2 : ℝ) = α + 1 by ring, smul_sub, smul_smul, mul_comm ν]
  abel

/-- **The momentum equation of Leray's profile system.** Let `ν` be real, `t < 1`, `x` a point,
`y = (1 - t)^(-1/2) • x`, and let the velocity profile `U` be `C²` at `y`. For every pressure
profile `P`, the residual of `field (1/2) (1/2) U` and `field 1 (1/2) P` at `(t, x)` is

`(1 - t)^(-3/2) • (driftDefect ν (1/2) (1/2) U y + eulerDefect U P y)`,

that is `(1 - t)^(-3/2) • (U/2 + DU(y) y / 2 - ν ΔU + DU(y) (U y) + ∇P)` at `y`.

Why it matters: at Leray's exponents the three powers agree, and one equation for the profiles
remains.
Proof: `residual_field_half` at `α = 1/2`. -/
theorem residual_leray (ν : ℝ) {U : Space → Space} (P : Space → ℝ) {t : ℝ} (ht : t < 1)
    (x : Space) (hU : ContDiffAt ℝ 2 U ((1 - t) ^ (-(1 / 2 : ℝ)) • x)) :
    navierStokesResidual ν (field (1 / 2) (1 / 2) U) (field 1 (1 / 2) P) t x =
      (1 - t) ^ (-(3 / 2 : ℝ)) •
        (driftDefect ν (1 / 2) (1 / 2) U ((1 - t) ^ (-(1 / 2 : ℝ)) • x) +
          eulerDefect U P ((1 - t) ^ (-(1 / 2 : ℝ)) • x)) := by
  have h := residual_field_half ν (1 / 2) P ht x hU
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
  rw [h, smul_add]

/-! ## The residual at the zoom points

For every `τ > 0` the point `(1 - τ, τ^(1/2) • y)` of space-time, where
`NavierStokes.SelfSimilar.zoom` reads a field, has the self-similar variable `y`. -/

/-- The point `τ^β • y` at the time `1 - τ` has the self-similar variable `y`. -/
private theorem rpow_neg_smul_rpow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ} (hτ : 0 < τ) (β : ℝ) (y : E) : (1 - (1 - τ)) ^ (-β) • τ ^ β • y = y := by
  rw [sub_sub_cancel, smul_smul, ← Real.rpow_add hτ, neg_add_cancel, Real.rpow_zero, one_smul]

/-- **The residual at a zoom point.** Let `ν`, `α` be real, `τ > 0`, `y` a point, and let the
velocity profile `U` be `C²` at `y`. For every pressure profile `P`, the residual of
`field α (1/2) U` and `field (2 * α) (1/2) P` at the time `1 - τ` and the point `τ^(1/2) • y` is

`τ^(-(α + 1)) • driftDefect ν α (1/2) U y + τ^(-(2α + 1/2)) • eulerDefect U P y`.

This is `residual_field_half` in the variables `(τ, y)` of the profile. -/
theorem residual_field_half_zoom (ν α : ℝ) {U : Space → Space} (P : Space → ℝ) {τ : ℝ}
    (hτ : 0 < τ) {y : Space} (hU : ContDiffAt ℝ 2 U y) :
    navierStokesResidual ν (field α (1 / 2) U) (field (2 * α) (1 / 2) P) (1 - τ)
        (τ ^ (1 / 2 : ℝ) • y) =
      τ ^ (-(α + 1)) • driftDefect ν α (1 / 2) U y +
        τ ^ (-(2 * α + 1 / 2)) • eulerDefect U P y := by
  have hy := rpow_neg_smul_rpow_smul hτ (1 / 2) y
  rw [residual_field_half ν α P (sub_lt_self 1 hτ) (τ ^ (1 / 2 : ℝ) • y) (by rwa [hy]), hy,
    sub_sub_cancel]

/-- **Leray's momentum equation at a zoom point.** Let `ν` be real, `τ > 0`, `y` a point, and
let the velocity profile `U` be `C²` at `y`. For every pressure profile `P`, the residual of
`field (1/2) (1/2) U` and `field 1 (1/2) P` vanishes at the time `1 - τ` and the point
`τ^(1/2) • y` if and only if `driftDefect ν (1/2) (1/2) U y + eulerDefect U P y = 0`. -/
theorem residual_leray_zoom_eq_zero_iff (ν : ℝ) {U : Space → Space} (P : Space → ℝ) {τ : ℝ}
    (hτ : 0 < τ) {y : Space} (hU : ContDiffAt ℝ 2 U y) :
    navierStokesResidual ν (field (1 / 2) (1 / 2) U) (field 1 (1 / 2) P) (1 - τ)
        (τ ^ (1 / 2 : ℝ) • y) = 0 ↔
      driftDefect ν (1 / 2) (1 / 2) U y + eulerDefect U P y = 0 := by
  have hy := rpow_neg_smul_rpow_smul hτ (1 / 2) y
  rw [residual_leray ν P (sub_lt_self 1 hτ) (τ ^ (1 / 2 : ℝ) • y) (by rwa [hy]), hy,
    sub_sub_cancel, smul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hτ _).ne']

/-- **The two defects at a point.** Let `ν` be real, `α ≠ 1/2`, `y` a point, and let the
velocity profile `U` be `C²` at `y`. If, for some `δ > 0` and every `0 < τ < δ`, the residual of
`field α (1/2) U` and `field (2 * α) (1/2) P` vanishes at the time `1 - τ` and the point
`τ^(1/2) • y`, then `driftDefect ν α (1/2) U y = 0` and `eulerDefect U P y = 0`.

Why it matters: it is the splitting of the residual into two equations at one point `y`; it
needs the residual at the zoom points of `y` only, so it also serves pairs that are
self-similar on a cylinder.
Proof: `residual_field_half_zoom`, and two different powers of `τ` are independent
(`eq_zero_of_rpow_smul_add_eq_zero`). -/
theorem defects_eq_zero_of_residual_eq_zero (ν : ℝ) {α : ℝ} (hα : α ≠ 1 / 2)
    {U : Space → Space} (P : Space → ℝ) {y : Space} (hU : ContDiffAt ℝ 2 U y) {δ : ℝ}
    (hδ : 0 < δ)
    (h : ∀ τ : ℝ, 0 < τ → τ < δ →
      navierStokesResidual ν (field α (1 / 2) U) (field (2 * α) (1 / 2) P) (1 - τ)
        (τ ^ (1 / 2 : ℝ) • y) = 0) :
    driftDefect ν α (1 / 2) U y = 0 ∧ eulerDefect U P y = 0 :=
  eq_zero_of_rpow_smul_add_eq_zero (p := -(α + 1)) (q := -(2 * α + 1 / 2))
    (fun hpq ↦ hα (by linarith)) hδ fun τ hτ hτδ ↦ by
      rw [← residual_field_half_zoom ν α P hτ hU]
      exact h τ hτ hτδ

/-! ## Self-similar pairs that solve the equations at all points -/

/-- **Leray's momentum equation is the equation of a self-similar pair with exponents `1/2`.**
Let `ν` be real, `T < 1`, and let the velocity profile `U` be `C²`. For every pressure profile
`P`, the pair `field (1/2) (1/2) U`, `field 1 (1/2) P` has zero Navier–Stokes residual at every
`(t, x)` with `T < t < 1` if and only if
`driftDefect ν (1/2) (1/2) U y + eulerDefect U P y = 0` for every `y`.

Why it matters: at these exponents the three powers coincide and one equation remains, the
momentum part of Leray's profile system. Nečas, Růžička, Šverák and Tsai exclude nonzero
incompressible solutions under their integrability or local-energy hypotheses (not formalized).
Idea of the proof: `residual_leray`, and every `y` is `(1 - t)^(-1/2) • x` for some `x`. -/
@[answers zoom : all]
theorem residual_leray_eq_zero_iff (ν : ℝ) {U : Space → Space} (P : Space → ℝ) {T : ℝ}
    (hT : T < 1) (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field (1 / 2) (1 / 2) U) (field 1 (1 / 2) P) t x = 0) ↔
      ∀ y : Space, driftDefect ν (1 / 2) (1 / 2) U y + eulerDefect U P y = 0 := by
  constructor
  · intro h y
    have hτ : 0 < (1 - T) / 2 := by linarith
    exact (residual_leray_zoom_eq_zero_iff ν P hτ hU.contDiffAt).1
      (h (1 - (1 - T) / 2) (by linarith) (by linarith) _)
  · intro h t _ ht x
    rw [residual_leray ν P ht x hU.contDiffAt, h, smul_zero]

/-- **The splitting for a speed exponent other than `1/2`.** Let `ν` be real, `α ≠ 1/2`,
`T < 1`, and let the velocity profile `U` be `C²`. For every pressure profile `P`, the pair
`field α (1/2) U`, `field (2 * α) (1/2) P` has zero Navier–Stokes residual at every `(t, x)`
with `T < t < 1` if and only if `driftDefect ν α (1/2) U y = 0` and `eulerDefect U P y = 0` for
every `y`: the profile solves the stationary Euler momentum equation and the linear equation
`α • U y + (1/2) • DU(y) y = ν • ΔU(y)`.

Why it matters: with the diffusive length and a speed exponent other than `1/2`, as in the
heat exterior of the flow, a solution without force must solve two equations at once. Idea of
the proof: `residual_field_half`, and two different powers of `1 - t` are independent
(`defects_eq_zero_of_residual_eq_zero`). -/
@[answers zoom unforced : all]
theorem residual_eq_zero_iff (ν : ℝ) {α : ℝ} (hα : α ≠ 1 / 2) {U : Space → Space}
    (P : Space → ℝ) {T : ℝ} (hT : T < 1) (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space,
      navierStokesResidual ν (field α (1 / 2) U) (field (2 * α) (1 / 2) P) t x = 0) ↔
      ∀ y : Space, driftDefect ν α (1 / 2) U y = 0 ∧ eulerDefect U P y = 0 := by
  constructor
  · exact fun h y ↦ defects_eq_zero_of_residual_eq_zero ν hα P hU.contDiffAt (sub_pos.2 hT)
      fun τ hτ hτδ ↦ h (1 - τ) (by linarith) (by linarith) _
  · intro h t _ ht x
    rw [residual_field_half ν α P ht x hU.contDiffAt, (h _).1, (h _).2, smul_zero, smul_zero,
      add_zero]

/-! ## Pairs that are self-similar on a cylinder -/

/-- **The residual sees a pair near a point only.** Let the velocity `u` be self-similar on a
set `S` with exponents `α`, `β` and profile `U`, and the pressure `p` self-similar on `S` with
exponents `γ`, `β'` and profile `P`. At every point `(t, x)` of which `S` is a neighbourhood,
the Navier–Stokes residual of `(u, p)` is the residual of `field α β U` and `field γ β' P`.

Why it matters: it carries the formulas for the fields `field α β U` to pairs that have a
self-similar form on an open set only, such as a cylinder around the singular point.
Proof: the residual at a point depends on the pair near the point only
(`PeriodicLocalization.residual_viscosity_congr`). -/
theorem SelfSimilarOn.residual_eq {u : VelocityField} {p : PressureField} {α β γ β' : ℝ}
    {U : Space → Space} {P : Space → ℝ} {S : Set (ℝ × Space)} (hu : SelfSimilarOn u α β U S)
    (hp : SelfSimilarOn p γ β' P S) (ν : ℝ) {t : ℝ} {x : Space} (hS : S ∈ 𝓝 (t, x)) :
    navierStokesResidual ν u p t x =
      navierStokesResidual ν (field α β U) (field γ β' P) t x :=
  PeriodicLocalization.residual_viscosity_congr ν (z := (t, x)) (hu.eventuallyEq_of_mem hS)
    (hp.eventuallyEq_of_mem hS)

/-- **Leray's momentum equation for a pair that is self-similar on a cylinder.** Let `T < 1`,
`ρ > 0`, and let the velocity `u` and the pressure `p` be self-similar on the cylinder
`T < t < 1`, `‖x‖ < ρ`: `u` with exponents `1/2`, `1/2` and a `C²` profile `U`, and `p` with
exponents `1`, `1/2` and a profile `P`. Then the Navier–Stokes residual of `(u, p)` at viscosity
`ν` vanishes at every point of the cylinder if and only if
`driftDefect ν (1/2) (1/2) U y + eulerDefect U P y = 0` for every `y` of the whole space.

Why it matters: for a pair that is self-similar near the singular point only, the equation of
the profiles still holds on the whole space.
Proof: every `y` is the self-similar variable of points of the cylinder
(`exists_forall_mem_cylinder`); then `SelfSimilarOn.residual_eq` and
`residual_leray_zoom_eq_zero_iff`. -/
theorem SelfSimilarOn.residual_leray_eq_zero_iff {u : VelocityField} {p : PressureField}
    {T ρ : ℝ} {U : Space → Space} {P : Space → ℝ}
    (hu : SelfSimilarOn u (1 / 2) (1 / 2) U (cylinder T ρ))
    (hp : SelfSimilarOn p 1 (1 / 2) P (cylinder T ρ)) (ν : ℝ) (hT : T < 1) (hρ : 0 < ρ)
    (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0) ↔
      ∀ y : Space, driftDefect ν (1 / 2) (1 / 2) U y + eulerDefect U P y = 0 := by
  constructor
  · intro h y
    obtain ⟨δ, hδ, hmem⟩ := exists_forall_mem_cylinder (by norm_num : (0 : ℝ) < 1 / 2) hT hρ y
    have hτ : 0 < δ / 2 := by positivity
    have hz := hmem (δ / 2) hτ (by linarith)
    obtain ⟨hTt, ht, hx⟩ := mem_cylinder.1 hz
    rw [← residual_leray_zoom_eq_zero_iff ν P hτ hU.contDiffAt,
      ← hu.residual_eq hp ν ((isOpen_cylinder T ρ).mem_nhds hz)]
    exact h _ hTt ht _ hx
  · intro h t hTt ht x hx
    rw [hu.residual_eq hp ν ((isOpen_cylinder T ρ).mem_nhds (mem_cylinder.2 ⟨hTt, ht, hx⟩)),
      residual_leray ν P ht x hU.contDiffAt, h, smul_zero]

/-- **The splitting for a pair that is self-similar on a cylinder.** Let `T < 1`, `ρ > 0`,
`α ≠ 1/2`, and let the velocity `u` and the pressure `p` be self-similar on the cylinder
`T < t < 1`, `‖x‖ < ρ`: `u` with exponents `α`, `1/2` and a `C²` profile `U`, and `p` with
exponents `2 * α`, `1/2` and a profile `P`. Then the Navier–Stokes residual of `(u, p)` at
viscosity `ν` vanishes at every point of the cylinder if and only if
`driftDefect ν α (1/2) U y = 0` and `eulerDefect U P y = 0` for every `y` of the whole space.

Why it matters: `eq_zero_of_residual_eq_zero` of `OffCritical.lean` applies a Liouville
statement to the first of the two equations, for a pair on a cylinder.
Proof: every `y` is the self-similar variable of points of the cylinder
(`exists_forall_mem_cylinder`); then `SelfSimilarOn.residual_eq` and
`defects_eq_zero_of_residual_eq_zero`. -/
theorem SelfSimilarOn.residual_eq_zero_iff {u : VelocityField} {p : PressureField}
    {α T ρ : ℝ} {U : Space → Space} {P : Space → ℝ}
    (hu : SelfSimilarOn u α (1 / 2) U (cylinder T ρ))
    (hp : SelfSimilarOn p (2 * α) (1 / 2) P (cylinder T ρ)) (ν : ℝ) (hα : α ≠ 1 / 2)
    (hT : T < 1) (hρ : 0 < ρ) (hU : ContDiff ℝ 2 U) :
    (∀ t : ℝ, T < t → t < 1 → ∀ x : Space, ‖x‖ < ρ → navierStokesResidual ν u p t x = 0) ↔
      ∀ y : Space, driftDefect ν α (1 / 2) U y = 0 ∧ eulerDefect U P y = 0 := by
  constructor
  · intro h y
    obtain ⟨δ, hδ, hmem⟩ := exists_forall_mem_cylinder (by norm_num : (0 : ℝ) < 1 / 2) hT hρ y
    refine defects_eq_zero_of_residual_eq_zero ν hα P hU.contDiffAt hδ fun τ hτ hτδ ↦ ?_
    have hz := hmem τ hτ hτδ
    obtain ⟨hTt, ht, hx⟩ := mem_cylinder.1 hz
    rw [← hu.residual_eq hp ν ((isOpen_cylinder T ρ).mem_nhds hz)]
    exact h _ hTt ht _ hx
  · intro h t hTt ht x hx
    rw [hu.residual_eq hp ν ((isOpen_cylinder T ρ).mem_nhds (mem_cylinder.2 ⟨hTt, ht, hx⟩)),
      residual_field_half ν α P ht x hU.contDiffAt, (h _).1, (h _).2, smul_zero, smul_zero,
      add_zero]

end NavierStokes.SelfSimilar
