/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Analysis.Parametric.Rephase
import NavierStokes.R3.Comparison.Bounds.CompactBounds
import NavierStokes.Relax.Reduction
import NavierStokes.Robustness.Theorem
import Questions.NavierStokes

/-!
# A flow inherits the rotation symmetry of its force

## Motivation

Question `perturbation` (Hou's first question), thought experiment `perturb`: if the force of
the forced Navier–Stokes blowup is replaced by a force that commutes with the rotations about
the vertical axis, for instance by its angular average, does the flow of the new force commute
with them? The thought experiment "angular average of the force" rests on this statement: with
zero datum, the flow of a force that commutes with the rotations about the vertical axis
commutes with them as long as it is smooth, by uniqueness and rotation invariance. This module
proves the statement in the class in which the uniqueness lemma of the paper holds (Lemma 10.5,
at every viscosity `ν > 0` in `NavierStokesR3.Reduction.eq_on_Icc`): flows that are smooth on a
slab `[0, T] × ℝ³` and whose spatial slices are supported in one compact set.

## The idea

The Navier–Stokes equations do not change under a rotation of space. If a velocity and a
pressure are rotated about the vertical axis, every term of the equations is rotated with them,
so the rotated pair solves the equations with the rotated force and the rotated datum. Suppose
that the force and the datum commute with a rotation. Then the flow and the rotated flow solve
the same problem, and by uniqueness they are the same flow: the velocity commutes with the
rotation as long as it is smooth. The angular average of a force commutes with every rotation
about the axis, so a flow of an averaged force from an axisymmetric datum is axisymmetric.

The terms of the equations are treated one at a time. `temporalDerivative_rotate`,
`spatialDerivative_rotate`, `advection_rotate`, `pressureGradient_rotateScalar` and
`spatialDivergence_rotate`: the time derivative, the spatial derivative, the advection term and
the pressure gradient of the rotated fields at `(t, x)` are the rotated terms of the fields at
`(t, R_{-θ} x)`, and the divergence is the divergence at `(t, R_{-θ} x)`. No differentiability
is assumed: the derivatives of the library are totalized and `R_θ` is a linear equivalence.
`spatialLaplacian_rotate`: the same for the Laplacian, at the points `(t, x)` such that the
spatial derivative `y ↦ Du (t, y)` is differentiable at `R_{-θ} x`. This holds where the
spatial slice of `u` is `C²` (`differentiableAt_spatialDerivative`). The hypothesis makes the
totalized second derivative a bilinear map, which the proof uses. The rotation keeps smoothness
on `times × ℝ³` (`rotate_contDiffOn`, `rotateScalar_contDiffOn`), the supports of the slices
(`tsupport_rotate_subset`), the kinetic energy at each time (`kineticEnergy_rotate`,
`uniformFiniteEnergy_rotate`), the force class (`compactPositiveTimeSupport_rotate`) and the
zero datum (`rotate_eq_zero`).

## Main results

Notation. `R_θ = CylindricalResidual.frame θ` is the rotation by the angle `θ` about the vertical
axis. A velocity field `u` commutes with `R_θ` at the time `t` when
`u (t, R_θ x) = R_θ (u (t, x))` for all `x`; this is the form of the field `core` of
`NavierStokesR3.RefinedProperties`. Every statement is for one angle `θ`, which is arbitrary. A
field is axisymmetric when it commutes with `R_θ` for every `θ`.

* **definition** `NavierStokes.Experiments.Axisymmetry.frameEquiv`: `R_θ` as a linear isometry
  equivalence of `ℝ³`; its inverse is `R_{-θ}`.
* **definition** `NavierStokes.Experiments.Axisymmetry.rotate`, `rotateScalar`: `rotate θ u` is
  the rotated velocity `(t, x) ↦ R_θ (u (t, R_{-θ} x))`, and `rotateScalar θ p` is the rotated
  pressure `(t, x) ↦ p (t, R_{-θ} x)`.
* **definition** `NavierStokes.Experiments.Axisymmetry.angularAverage`: the mean of `rotate φ f`
  over the angles `φ ∈ [0, 2π]`.
* **definition** `NavierStokes.Experiments.Axisymmetry.jet`: a stationary velocity field that is
  smooth, divergence free, axisymmetric, of compact support and not zero, built from the profile
  `bumpProfile`. It is the instance of the hypotheses.

Covariance of the equations, for all angles and every real viscosity:

* **general lemma** `NavierStokes.Experiments.Axisymmetry.residual_rotate`: the residual
  `∂ₜu + (u · ∇) u - ν Δu + ∇p` of the rotated pair at `(t, x)` is `R_θ` applied to the residual
  of `(u, p)` at `(t, R_{-θ} x)`, at the points `(t, x)` such that the spatial derivative
  `y ↦ Du (t, y)` is differentiable at `R_{-θ} x`.
* **general lemma** `NavierStokes.Experiments.Axisymmetry.residual_frame`: if `u` and `p` commute
  with `R_θ` at all points, the residual commutes with `R_θ` at the points where `y ↦ Du (t, y)` is
  differentiable.
* **all** `NavierStokes.Experiments.Axisymmetry.candidate_rotate`: the rotated fields of a flow
  with the properties of Theorem 1.1 have these properties for the rotated force and the
  rotated compact set.

Symmetry inheritance, for `ν > 0`:

* **all** `NavierStokes.Experiments.Axisymmetry.eq_rotate_on_Icc`: let `(u, p)` and `(v, q)` be
  smooth and divergence free on a slab `[0, T] × ℝ³`, `u` with slices supported in one compact
  set, `v` of bounded energy. If the residual and the initial velocity of `(v, q)` are those of
  `(u, p)` rotated by `θ`, then `v` is `u` rotated by `θ` on the slab.
* **all** `NavierStokes.Experiments.Axisymmetry.equivariant_on_Icc`: the case
  `(v, q) = (u, p)`. A smooth flow with slices in one compact set whose residual, at the times
  of `(0, T)`, and whose initial velocity commute with `R_θ` commutes with `R_θ` at all times of
  `[0, T]`. No bound for the energy is assumed.
* **all** `NavierStokes.Experiments.Axisymmetry.candidate_equivariant_at`,
  `candidate_equivariant`: for every flow with the properties of Theorem 1.1, if the force
  commutes with `R_θ` at the times of `(0, t)`, `t < 1`, the velocity commutes with `R_θ` at the
  time `t`.
* **all** `NavierStokes.Experiments.Axisymmetry.globalSolution_equivariant`: the same for a
  global solution of bounded energy whose slices are supported in one compact set at the times
  of `[0, T]`.
* **general lemma** `NavierStokes.Experiments.Axisymmetry.angularAverage_frame`,
  `angularAverage_of_equivariant`: the angular average of every field commutes with every
  `R_θ`, and an axisymmetric field is its own angular average.
* **general lemma** `NavierStokes.Experiments.Axisymmetry.angularAverage_contDiff`,
  `compactPositiveTimeSupport_angularAverage`: the angular average of a smooth field is smooth,
  and it has compact support in positive time if the field has. So the angular average of a
  force of the class of Theorem 1.1 is a force of that class.
* **all** `NavierStokes.Experiments.Axisymmetry.axisymmetric_of_angularAverage`: a flow of the
  class above whose residual is an angular average, from an axisymmetric datum, is axisymmetric
  on `[0, T]`.

Instances:

* **one example** `NavierStokes.Experiments.Axisymmetry.jet_contDiffOn`, `jet_tsupport_subset`,
  `jet_divergence`, `jet_residual_frame`, `jet_frame`, `jet_origin_ne_zero`: the hypotheses of
  `equivariant_on_Icc` and of `axisymmetric_of_angularAverage` hold for `jet` with the pressure
  zero, for every `ν > 0`, every `T` and all angles, and `jet` is not zero. Two `example`s
  apply the two theorems to `jet`.
* **one example** `NavierStokes.Experiments.Axisymmetry.frame_zero`: for the angle zero `R_θ` is
  the identity. So the hypothesis of `candidate_equivariant` holds for every flow of
  Theorem 1.1 and that of `globalSolution_equivariant` for the stopped flows of
  `CandidateProperties.exists_stopped` (two `example`s). For the fields of
  `NavierStokesR3.breakdown_refined` the hypothesis of `candidate_equivariant_at` holds for
  all angles at the times `t ≤ 1 - 2^(-5 × 10⁶⁹)`, at which the flow is at rest (an `example`).

## Relations

Earlier results used: `NavierStokesR3.Reduction.eq_on_Icc` (Lemma 10.5 of the paper at a
viscosity `ν > 0`) in `eq_rotate_on_Icc`;
`NavierStokesR3.CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab` in
`equivariant_on_Icc`; `NavierStokes.AxisymmetricFields.velocity` and
`NavierStokes.AxisymmetricCore.velocity_frame` (the axisymmetric fields (4.5) of the paper and
their symmetry) for `jet`.

Inside the module: `candidate_rotate` uses `residual_rotate`. `equivariant_on_Icc` is the case
`(v, q) = (u, p)` of `eq_rotate_on_Icc`. `candidate_equivariant_at` and
`globalSolution_equivariant` are corollaries of `equivariant_on_Icc`, for a flow of
Theorem 1.1 on the slab `[0, t]` and for a global solution, and `candidate_equivariant` is a
corollary of `candidate_equivariant_at`. `axisymmetric_of_angularAverage` is a corollary of
`equivariant_on_Icc` and `angularAverage_frame`. `jet_residual_frame` is `residual_frame` for
`jet`.

Used later: `NavierStokes.Experiments.Circulation.lintegral_frame`, of the module
`NavierStokes.Experiments.CircleMean`, uses `frameEquiv`.
`NavierStokes.Experiments.FlatAverage` uses `rotate`, `rotate_contDiff`, `rotate_eq_iff`,
`rotate_eq_zero`, `frameEquiv`, `angularAverage`, `angularAverage_frame`,
`angularAverage_of_equivariant`, `angularAverage_contDiff` and
`compactPositiveTimeSupport_angularAverage`, and
`NavierStokes.Experiments.FlatAverage.flat_change_not_decisive` uses `candidate_rotate`.

## What stays open

* No existence. The file does not show that a force which commutes with the rotations, for
  instance the angular average of the force of a flow of Theorem 1.1, has a smooth solution
  with slices of compact support on any time interval. The theorems are about flows that are
  given.
* The class. The flow that is rotated must be smooth with slices supported in one compact set,
  as in Lemma 10.5. For a solution of bounded energy without compact support the symmetry is
  not proved.
* Nothing about regularity. The file does not say whether an axisymmetric flow of this class
  stays smooth. The regularity theorem of Constantin, Ignatova and Vicol for asymptotically
  axisymmetric solutions is not formalized.
* The pressure is not shown to commute with the rotations.
* Flows of Theorem 1.1. No flow with the properties of Theorem 1.1 is shown to have a force that
  commutes with a rotation other than the identity at all times before one, or a velocity that
  fails to commute with a rotation. So for these flows `candidate_equivariant` has only the
  instance of the angle zero here. The contrapositive of `candidate_equivariant_at` (a velocity
  that does not commute with a rotation at a time has a force that did not at an earlier time)
  is not stated as a theorem, and no instance of it is given in this file. (A flow of
  Theorem 1.1 translated far from the axis is one: its velocity does not commute with the half
  turn. That instance is not formalized.)
* Only the rotations about the vertical axis are treated.

## Implementation notes

The trace identities for the gradient and the Laplacian are computed in coordinates:
`sum_frame_frame` says that `∑ᵢ B (R_θ eᵢ) (R_θ eᵢ) = ∑ᵢ B eᵢ eᵢ` for every continuous bilinear
map `B` on `ℝ³`, by `cos² θ + sin² θ = 1`. The divergence uses the lemma `trace_rotation` of
`NavierStokes.Profiles.Axis.Regularity.CylindricalResidual`. The smoothness of the angular
average is `NavierStokes.ParametricRephase.intervalIntegral_contDiffOn_of_joint`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 1.1; Lemma 10.5; the axisymmetric fields (4.5).
* P. Constantin, M. Ignatova and V. Vicol, *Regularity of asymptotically axisymmetric solutions
  to the 3D Navier-Stokes equations with analytic forcing*,
  [arXiv:2609.20803v2](https://arxiv.org/abs/2609.20803v2). Not formalized.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.Experiments.Axisymmetry

open NavierStokesR3 NavierStokesR3.ProblemStatement
open NavierStokes.ProblemStatement (temporalDerivative spatialDerivative advection
  spatialDivergence pressureGradient spatialLaplacian coordinateVector)
open CylindricalResidual (frame frame_apply frame_inverse frame_inverse')
open AxisymmetricCore (norm_frame)

open NavierStokes.CylindricalResidual (trace_rotation)

/-! ## The rotations about the vertical axis -/

/-- The rotation `frame θ` by the angle `θ` about the vertical axis as a linear isometry
equivalence of `ℝ³`. Its inverse is `frame (-θ)`. -/
def frameEquiv (θ : ℝ) : ℝ^3 ≃ₗᵢ[ℝ] ℝ^3 where
  toLinearEquiv := LinearEquiv.ofLinearMap (frame θ : ℝ^3 →ₗ[ℝ] ℝ^3) (frame (-θ) : ℝ^3 →ₗ[ℝ] ℝ^3)
    (LinearMap.ext (frame_inverse' θ)) (LinearMap.ext (frame_inverse θ))
  norm_map' := norm_frame θ

/-- The rotation by the angle zero is the identity.

Why it matters: for the angle zero every field commutes with the rotation, so the hypotheses of
`candidate_equivariant` and of `globalSolution_equivariant` have an instance for every flow.
Proof idea: `cos 0 = 1` and `sin 0 = 0`, coordinate by coordinate. -/
theorem frame_zero (x : ℝ^3) : frame 0 x = x := by
  ext i
  fin_cases i <;> simp [frame_apply]

/-- The rotation by a sum of angles is the composition of the rotations. -/
theorem frame_add (a b : ℝ) (x : ℝ^3) : frame (a + b) x = frame a (frame b x) := by
  ext i
  fin_cases i <;> simp [frame_apply, Real.cos_add, Real.sin_add] <;> ring

/-- `R_θ e₀ = cos θ e₀ + sin θ e₁`. -/
theorem frame_coordinateVector_zero (θ : ℝ) :
    frame θ (coordinateVector 0) =
      Real.cos θ • coordinateVector 0 + Real.sin θ • coordinateVector 1 := by
  ext i
  fin_cases i <;> simp [frame_apply, coordinateVector]

/-- `R_θ e₁ = -sin θ e₀ + cos θ e₁`. -/
theorem frame_coordinateVector_one (θ : ℝ) :
    frame θ (coordinateVector 1) =
      (-Real.sin θ) • coordinateVector 0 + Real.cos θ • coordinateVector 1 := by
  ext i
  fin_cases i <;> simp [frame_apply, coordinateVector]

/-- `R_θ e₂ = e₂`: the rotation fixes the vertical axis. -/
theorem frame_coordinateVector_two (θ : ℝ) :
    frame θ (coordinateVector 2) = coordinateVector 2 := by
  ext i
  fin_cases i <;> simp [frame_apply, coordinateVector]

/-- **The trace of a bilinear map is invariant under the rotations.** For every continuous
bilinear map `B` on `ℝ³` with values in a real normed space and every angle `θ`,
`∑ᵢ B (R_θ eᵢ) (R_θ eᵢ) = ∑ᵢ B eᵢ eᵢ`, the sums over the three coordinate vectors. -/
theorem sum_frame_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : ℝ^3 →L[ℝ] ℝ^3 →L[ℝ] E) (θ : ℝ) :
    ∑ i : Fin 3, B (frame θ (coordinateVector i)) (frame θ (coordinateVector i)) =
      ∑ i : Fin 3, B (coordinateVector i) (coordinateVector i) := by
  simp only [Fin.sum_univ_three, frame_coordinateVector_zero, frame_coordinateVector_one,
    frame_coordinateVector_two, map_add, map_smul, add_apply, smul_apply]
  linear_combination (norm := module) Real.cos_sq_add_sin_sq θ •
    (B (coordinateVector 0) (coordinateVector 0) + B (coordinateVector 1) (coordinateVector 1))

/-- The derivative of `y ↦ R_θ (g y)` at `x` is `R_θ` composed with the derivative of `g` at `x`,
for every map `g` into `ℝ³`, differentiable at `x` or not. -/
theorem fderiv_frame_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℝ)
    (g : E → ℝ^3) (x : E) :
    fderiv ℝ (fun y ↦ frame θ (g y)) x = (frame θ).comp (fderiv ℝ g x) :=
  (frameEquiv θ).comp_fderiv

/-- The derivative of `y ↦ g (R_θ y)` at `x` is the derivative of `g` at `R_θ x` composed with
`R_θ`, for every map `g` on `ℝ³`, differentiable at `R_θ x` or not. -/
theorem fderiv_comp_frame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (θ : ℝ)
    (g : ℝ^3 → E) (x : ℝ^3) :
    fderiv ℝ (fun y ↦ g (frame θ y)) x = (fderiv ℝ g (frame θ x)).comp (frame θ) :=
  (frameEquiv θ).toContinuousLinearEquiv.comp_right_fderiv

/-- For a map `c` into the continuous linear maps that is differentiable at `x`, the derivative
of `y ↦ c y v` at `x` in the direction `w` is `(Dc x w) v`. -/
private theorem fderiv_apply_vector {c : ℝ^3 → ℝ^3 →L[ℝ] ℝ^3} {x : ℝ^3}
    (hc : DifferentiableAt ℝ c x) (v w : ℝ^3) :
    fderiv ℝ (fun y ↦ c y v) x w = fderiv ℝ c x w v := by
  rw [(hc.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

/-! ## The rotated fields -/

/-- The velocity field `u` rotated by the angle `θ` about the vertical axis:
`(t, x) ↦ R_θ (u (t, R_{-θ} x))`. -/
def rotate (θ : ℝ) (u : VelocityField) : VelocityField :=
  fun z ↦ frame θ (u (z.1, frame (-θ) z.2))

/-- The field `g`, with values in any type, composed with the rotation of space by `-θ`:
`(t, x) ↦ g (t, R_{-θ} x)`. For a pressure this is the rotated pressure. -/
def rotateScalar {V : Type*} (θ : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z ↦ g (z.1, frame (-θ) z.2)

/-- The value of the rotated velocity at `(t, x)`. -/
theorem rotate_apply (θ : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    rotate θ u (t, x) = frame θ (u (t, frame (-θ) x)) := rfl

/-- At a fixed time, the rotated velocity is the velocity if and only if the velocity commutes
with the rotation: `rotate θ u (t, x) = u (t, x)` for all `x` if and only if
`u (t, R_θ x) = R_θ (u (t, x))` for all `x`. -/
theorem rotate_eq_iff (θ : ℝ) (u : VelocityField) (t : ℝ) :
    (∀ x : ℝ^3, rotate θ u (t, x) = u (t, x)) ↔
      ∀ x : ℝ^3, u (t, frame θ x) = frame θ (u (t, x)) := by
  constructor
  · intro h x
    rw [← h (frame θ x), rotate_apply, frame_inverse]
  · intro h x
    rw [rotate_apply, ← h, frame_inverse']

/-! ## Covariance of the terms of the equations -/

/-- **The time derivative of a rotated velocity.** For every velocity `u`, every angle `θ` and
every point `(t, x)`: `∂ₜ (rotate θ u) (t, x) = R_θ (∂ₜu (t, R_{-θ} x))`. The time derivative is the
totalized derivative `temporalDerivative`; no differentiability is assumed. -/
theorem temporalDerivative_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    temporalDerivative (rotate θ u) t x = frame θ (temporalDerivative u t (frame (-θ) x)) := by
  change fderiv ℝ (fun s : ℝ ↦ frame θ (u (s, frame (-θ) x))) t 1 = _
  rw [fderiv_frame_comp]
  rfl

/-- **The spatial derivative of a rotated velocity.** For every velocity `u`, every angle `θ` and
every point `(t, x)`: `D (rotate θ u) (t, x) = R_θ ∘ Du (t, R_{-θ} x) ∘ R_{-θ}`. No
differentiability is assumed. -/
theorem spatialDerivative_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    spatialDerivative (rotate θ u) t x =
      (frame θ).comp ((spatialDerivative u t (frame (-θ) x)).comp (frame (-θ))) := by
  change fderiv ℝ (fun y : ℝ^3 ↦ frame θ (u (t, frame (-θ) y))) x = _
  rw [fderiv_frame_comp, fderiv_comp_frame (-θ) (fun y : ℝ^3 ↦ u (t, y)) x]
  rfl

/-- **The advection term of a rotated velocity.** For every velocity `u`, every angle `θ` and
every point `(t, x)`: `((rotate θ u) · ∇) (rotate θ u) (t, x) = R_θ ((u · ∇) u (t, R_{-θ} x))`. No
differentiability is assumed. -/
theorem advection_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    advection (rotate θ u) t x = frame θ (advection u t (frame (-θ) x)) := by
  simp only [advection, spatialDerivative_rotate, ContinuousLinearMap.comp_apply, rotate_apply,
    frame_inverse]

/-- **The divergence of a rotated velocity.** For every velocity `u`, every angle `θ` and every
point `(t, x)`: `div (rotate θ u) (t, x) = div u (t, R_{-θ} x)`. No differentiability is
assumed. -/
theorem spatialDivergence_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3) :
    spatialDivergence (rotate θ u) t x = spatialDivergence u t (frame (-θ) x) := by
  have h := trace_rotation (spatialDerivative u t (frame (-θ) x)) (-θ)
  rw [neg_neg] at h
  simp only [spatialDivergence, spatialDerivative_rotate, ContinuousLinearMap.comp_apply]
  exact h.symm

/-- **The gradient of a rotated pressure.** For every pressure `p`, every angle `θ` and every
point `(t, x)`: `∇ (rotateScalar θ p) (t, x) = R_θ (∇p (t, R_{-θ} x))`. No differentiability is
assumed. -/
theorem pressureGradient_rotateScalar (θ : ℝ) (p : PressureField) (t : ℝ) (x : ℝ^3) :
    pressureGradient (rotateScalar θ p) t x = frame θ (pressureGradient p t (frame (-θ) x)) := by
  have hd : fderiv ℝ (fun y : ℝ^3 ↦ rotateScalar θ p (t, y)) x =
      (fderiv ℝ (fun y : ℝ^3 ↦ p (t, y)) (frame (-θ) x)).comp (frame (-θ)) :=
    fderiv_comp_frame (-θ) (fun y : ℝ^3 ↦ p (t, y)) x
  have h := sum_frame_frame ((fderiv ℝ (fun y : ℝ^3 ↦ p (t, y)) (frame (-θ) x)).smulRight
    (ContinuousLinearMap.id ℝ ℝ^3)) (-θ)
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.id_apply] at h
  rw [pressureGradient, pressureGradient, hd, ← h, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, map_smul, frame_inverse']

/-- The spatial derivative of a velocity whose spatial slice at time `t` is `C²` at `x` is
differentiable at `x`. -/
theorem differentiableAt_spatialDerivative {u : VelocityField} {t : ℝ} {x : ℝ^3}
    (hu : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ u (t, y)) x) :
    DifferentiableAt ℝ (spatialDerivative u t) x :=
  (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt_one

/-- **The Laplacian of a rotated velocity.** Let the spatial derivative `y ↦ Du (t, y)` of the
velocity `u` at the time `t` be differentiable at the point `R_{-θ} x` (it is if the spatial slice
of `u` at time `t` is `C²` there, `differentiableAt_spatialDerivative`). Then
`Δ (rotate θ u) (t, x) = R_θ (Δu (t, R_{-θ} x))`. -/
theorem spatialLaplacian_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) (x : ℝ^3)
    (hu : DifferentiableAt ℝ (spatialDerivative u t) (frame (-θ) x)) :
    spatialLaplacian (rotate θ u) t x = frame θ (spatialLaplacian u t (frame (-θ) x)) := by
  have h2 (v : ℝ^3) : fderiv ℝ (fun y ↦ spatialDerivative (rotate θ u) t y v) x v =
      frame θ (fderiv ℝ (spatialDerivative u t) (frame (-θ) x) (frame (-θ) v)
        (frame (-θ) v)) := by
    have h : (fun y ↦ spatialDerivative (rotate θ u) t y v) =
        fun y ↦ frame θ (spatialDerivative u t (frame (-θ) y) (frame (-θ) v)) :=
      funext fun y ↦ by rw [spatialDerivative_rotate]; rfl
    rw [h, fderiv_frame_comp,
      fderiv_comp_frame (-θ) (fun y ↦ spatialDerivative u t y (frame (-θ) v)) x,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, fderiv_apply_vector hu]
  simp only [spatialLaplacian, h2, fderiv_apply_vector hu]
  rw [← sum_frame_frame (fderiv ℝ (spatialDerivative u t) (frame (-θ) x)) (-θ), map_sum]

/-- **Covariance of the Navier–Stokes residual under the rotations about the vertical axis.** Let
the spatial derivative `y ↦ Du (t, y)` of the velocity `u` at the time `t` be differentiable at
the point `R_{-θ} x`. Then for every viscosity `ν` (any real number) and every pressure `p` the
residual `∂ₜu + (u · ∇) u - ν Δu + ∇p` of the rotated pair at `(t, x)` is `R_θ` applied to the
residual of `(u, p)` at `(t, R_{-θ} x)`.

Why it matters: a rotated flow solves the equations with the rotated force. This gives the
invariance of the class of Theorem 1.1 (`candidate_rotate`) and, with uniqueness, the
inheritance of a symmetry (`eq_rotate_on_Icc`).
Proof idea: each term of the residual is covariant (`temporalDerivative_rotate`,
`advection_rotate`, `spatialLaplacian_rotate`, `pressureGradient_rotateScalar`), and `R_θ` is
linear. -/
@[answers perturbation : lemma]
theorem residual_rotate (ν θ : ℝ) (u : VelocityField) (p : PressureField) (t : ℝ) (x : ℝ^3)
    (hu : DifferentiableAt ℝ (spatialDerivative u t) (frame (-θ) x)) :
    navierStokesResidual ν (rotate θ u) (rotateScalar θ p) t x =
      frame θ (navierStokesResidual ν u p t (frame (-θ) x)) := by
  simp only [navierStokesResidual, temporalDerivative_rotate, advection_rotate,
    spatialLaplacian_rotate θ u t x hu, pressureGradient_rotateScalar, map_add, map_sub,
    map_smul]

/-- **A symmetric flow has a symmetric residual.** Let the velocity `u` and the pressure `p`
commute with the rotation by `θ` at all points of space-time: `u (s, R_θ y) = R_θ (u (s, y))` and
`p (s, R_θ y) = p (s, y)`. Then at every point `(t, x)` at which the spatial derivative
`y ↦ Du (t, y)` is differentiable, and for every viscosity `ν`, the residual commutes with the
rotation: `g (t, R_θ x) = R_θ (g (t, x))` for `g = ∂ₜu + (u · ∇) u - ν Δu + ∇p`.

Why it matters: it gives the symmetry of the residual, the hypothesis of `equivariant_on_Icc`,
for fields that are known to be symmetric (`jet_residual_frame`).
Proof idea: for such fields the rotated pair is the pair itself, so the claim is
`residual_rotate` at the point `R_θ x`. -/
theorem residual_frame {ν θ : ℝ} {u : VelocityField} {p : PressureField}
    (hu : ∀ (s : ℝ) (y : ℝ^3), u (s, frame θ y) = frame θ (u (s, y)))
    (hp : ∀ (s : ℝ) (y : ℝ^3), p (s, frame θ y) = p (s, y)) {t : ℝ} {x : ℝ^3}
    (hd : DifferentiableAt ℝ (spatialDerivative u t) x) :
    navierStokesResidual ν u p t (frame θ x) = frame θ (navierStokesResidual ν u p t x) := by
  have hu' : rotate θ u = u := funext fun z ↦ by
    change frame θ (u (z.1, frame (-θ) z.2)) = u (z.1, z.2)
    rw [← hu, frame_inverse']
  have hp' : rotateScalar θ p = p := funext fun z ↦ by
    change p (z.1, frame (-θ) z.2) = p (z.1, z.2)
    rw [← hp z.1 (frame (-θ) z.2), frame_inverse']
  have h := residual_rotate ν θ u p t (frame θ x) (by rwa [frame_inverse])
  rwa [hu', hp', frame_inverse] at h

/-! ## What the rotation keeps -/

/-- The rotation keeps the regularity of a field on a set of the form `times × ℝ³`: if `g` is
`C^n` on `times × ℝ³`, so is `rotateScalar θ g`. -/
theorem rotateScalar_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : WithTop ℕ∞} {times : Set ℝ} {g : SpaceTime → V}
    (hg : ContDiffOn ℝ n g (times ×ˢ univ)) (θ : ℝ) :
    ContDiffOn ℝ n (rotateScalar θ g) (times ×ˢ univ) :=
  hg.comp (contDiff_fst.prodMk ((frame (-θ)).contDiff.comp contDiff_snd)).contDiffOn
    fun _ hz ↦ ⟨hz.1, mem_univ _⟩

/-- The rotation keeps the regularity of a velocity on a set of the form `times × ℝ³`, for
instance on a slab `[0, T] × ℝ³` and on `[0, 1) × ℝ³`: if `u` is `C^n` there, so is
`rotate θ u`. -/
theorem rotate_contDiffOn {n : WithTop ℕ∞} {times : Set ℝ} {u : VelocityField}
    (hu : ContDiffOn ℝ n u (times ×ˢ univ)) (θ : ℝ) :
    ContDiffOn ℝ n (rotate θ u) (times ×ˢ univ) :=
  (frame θ).contDiff.comp_contDiffOn (rotateScalar_contDiffOn hu θ)

/-- The rotation keeps the regularity of a field on space-time: if `f` is `C^n`, so is
`rotate θ f`. -/
theorem rotate_contDiff {n : WithTop ℕ∞} {f : VelocityField} (hf : ContDiff ℝ n f) (θ : ℝ) :
    ContDiff ℝ n (rotate θ f) :=
  (frame θ).contDiff.comp
    (hf.comp (contDiff_fst.prodMk ((frame (-θ)).contDiff.comp contDiff_snd)))

/-- If the support of the spatial slice of `g` at time `t` lies in `K`, the support of the slice
of `rotateScalar θ g` at time `t` lies in the rotated set `R_θ K`. -/
theorem tsupport_rotateScalar_subset {V : Type*} [Zero V] {g : SpaceTime → V} {t : ℝ}
    {K : Set ℝ^3} (h : tsupport (fun x : ℝ^3 ↦ g (t, x)) ⊆ K) (θ : ℝ) :
    tsupport (fun x : ℝ^3 ↦ rotateScalar θ g (t, x)) ⊆ frame θ '' K := by
  intro x hx
  have h2 : frame (-θ) x ∈ tsupport (fun y : ℝ^3 ↦ g (t, y)) :=
    tsupport_comp_subset_preimage (fun y : ℝ^3 ↦ g (t, y)) (frame (-θ)).continuous hx
  exact ⟨frame (-θ) x, h h2, frame_inverse' θ x⟩

/-- If the support of the spatial slice of `u` at time `t` lies in `K`, the support of the slice
of `rotate θ u` at time `t` lies in the rotated set `R_θ K`. -/
theorem tsupport_rotate_subset {u : VelocityField} {t : ℝ} {K : Set ℝ^3}
    (h : tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K) (θ : ℝ) :
    tsupport (fun x : ℝ^3 ↦ rotate θ u (t, x)) ⊆ frame θ '' K :=
  (tsupport_comp_subset (map_zero (frame θ)) (fun x : ℝ^3 ↦ rotateScalar θ u (t, x))).trans
    (tsupport_rotateScalar_subset h θ)

/-- The support in space-time of a rotated velocity field lies in the image of the support of
the field under `(t, x) ↦ (t, R_θ x)`. -/
theorem tsupport_rotate_subset_image (θ : ℝ) (f : VelocityField) :
    tsupport (rotate θ f) ⊆ (fun z : SpaceTime ↦ (z.1, frame θ z.2)) '' tsupport f := by
  intro z hz
  have h1 : z ∈ tsupport (fun w : SpaceTime ↦ f (w.1, frame (-θ) w.2)) :=
    tsupport_comp_subset (map_zero (frame θ)) (fun w : SpaceTime ↦ f (w.1, frame (-θ) w.2)) hz
  have h2 : (z.1, frame (-θ) z.2) ∈ tsupport f :=
    tsupport_comp_subset_preimage f
      (continuous_fst.prodMk ((frame (-θ)).continuous.comp continuous_snd)) h1
  exact ⟨_, h2, Prod.ext rfl (frame_inverse' θ z.2)⟩

/-- The rotation keeps the force class of Theorem 1.1: if the support of `f` is compact and
contained in positive time, so is the support of `rotate θ f`. -/
theorem compactPositiveTimeSupport_rotate {f : VelocityField}
    (hf : CompactPositiveTimeSupport f) (θ : ℝ) : CompactPositiveTimeSupport (rotate θ f) := by
  refine ⟨(hf.1.isCompact.image (continuous_fst.prodMk
    ((frame θ).continuous.comp continuous_snd))).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_rotate_subset_image θ f), fun z hz ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := tsupport_rotate_subset_image θ f hz
  exact ⟨(hf.2 hw).1, mem_univ _⟩

/-- A rotated velocity vanishes at every time at which the velocity vanishes; in particular the
rotation keeps the zero datum. -/
theorem rotate_eq_zero {u : VelocityField} {t : ℝ} (h : ∀ x : ℝ^3, u (t, x) = 0) (θ : ℝ)
    (x : ℝ^3) : rotate θ u (t, x) = 0 := by
  rw [rotate_apply, h, map_zero]

/-- **The rotation keeps the kinetic energy.** For every velocity `u`, every angle `θ` and every
time `t`, the kinetic energy of `rotate θ u` at time `t` is that of `u`. No integrability is
assumed: `kineticEnergy` is a Bochner integral, which is zero for a function that is not
integrable. -/
theorem kineticEnergy_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) :
    kineticEnergy (rotate θ u) t = kineticEnergy u t := by
  have h := MeasureTheory.integral_comp (frameEquiv (-θ)) (fun y : ℝ^3 ↦ ‖u (t, y)‖ ^ 2)
  simp only [kineticEnergy, rotate_apply, norm_frame]
  exact congrArg (fun r : ℝ ↦ 1 / 2 * r) h

/-- The rotated velocity is square integrable at time `t` if and only if the velocity is. -/
theorem squareIntegrableAtTime_rotate (θ : ℝ) (u : VelocityField) (t : ℝ) :
    SquareIntegrableAtTime (rotate θ u) t ↔ SquareIntegrableAtTime u t := by
  have h := MeasureTheory.integrable_comp (frameEquiv (-θ)) (fun y : ℝ^3 ↦ ‖u (t, y)‖ ^ 2)
  simp only [SquareIntegrableAtTime, rotate_apply, norm_frame]
  exact h

/-- The rotated velocity has uniformly bounded kinetic energy on a set of times if and only if
the velocity has. -/
theorem uniformFiniteEnergy_rotate (θ : ℝ) (times : Set ℝ) (u : VelocityField) :
    UniformFiniteEnergy times (rotate θ u) ↔ UniformFiniteEnergy times u := by
  simp only [UniformFiniteEnergy, squareIntegrableAtTime_rotate, kineticEnergy_rotate]

/-- **The class of Theorem 1.1 is invariant under the rotations about the vertical axis.** If
`(u, p, f)` have the properties of Theorem 1.1 at viscosity `ν` (any real number) with the
compact set `K`, then for every angle `θ` the rotated fields `rotate θ u`, `rotateScalar θ p`,
`rotate θ f` have them at the same viscosity with the compact set `R_θ K`.

Why it matters: the rotated force is again a force of Theorem 1.1, so the theorem singles out
no direction about the axis. `NavierStokes.Experiments.FlatAverage.flat_change_not_decisive`
uses this for the rotated forces.
Proof idea: each property is checked for the rotated fields. The rotation keeps smoothness, the
supports, the force class, the kinetic energy and the speed, and the equation is
`residual_rotate`. -/
@[answers perturbation : all]
theorem candidate_rotate {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : CandidateProperties ν u p f K) (θ : ℝ) :
    CandidateProperties ν (rotate θ u) (rotateScalar θ p) (rotate θ f) (frame θ '' K) where
  velocity_smooth := rotate_contDiffOn hc.velocity_smooth θ
  pressure_smooth := rotateScalar_contDiffOn hc.pressure_smooth θ
  support_compact := hc.support_compact.image (frame θ).continuous
  velocity_support := fun t ht ↦ tsupport_rotate_subset (hc.velocity_support t ht) θ
  pressure_support := fun t ht ↦ tsupport_rotateScalar_subset (hc.pressure_support t ht) θ
  force_smooth := rotate_contDiff hc.force_smooth θ
  force_support := compactPositiveTimeSupport_rotate hc.force_support θ
  zero_initial_velocity := rotate_eq_zero hc.zero_initial_velocity θ
  divergence_free := fun t ht x ↦ by rw [spatialDivergence_rotate, hc.divergence_free t ht]
  navier_stokes := fun t ht x ↦
    (residual_rotate ν θ u p t x (differentiableAt_spatialDerivative
      ((hc.velocity_smooth.contDiff_prodMk_right ⟨ht.1.le, ht.2⟩).contDiffAt.of_le
        (by simp)))).trans (congrArg (frame θ) (hc.navier_stokes t ht _))
  energy_bounded := (uniformFiniteEnergy_rotate θ _ u).2 hc.energy_bounded
  speed_unbounded := by
    intro M hM δ hδ
    obtain ⟨t, x, ht, hnear, hlarge⟩ := hc.speed_unbounded M hM δ hδ
    exact ⟨t, frame θ x, ht, hnear, by rwa [rotate_apply, frame_inverse, norm_frame]⟩

/-! ## Symmetry inheritance -/

/-- **The flow of the rotated force and the rotated datum is the rotated flow.** Let `ν > 0`, let
`T` be real (the slab is empty for `T < 0`) and let `θ` be an angle. Let `(u, p)` and `(v, q)` be
smooth on the slab `[0, T] × ℝ³` and divergence free at the times of `(0, T)`. Let the supports
of the spatial slices of `u` at the times of `[0, T]` lie in one compact set `K`, and let `v`
have uniformly bounded kinetic energy on `[0, T]`. Suppose that at the times of `(0, T)` the
residual of `(v, q)` is the rotated residual of `(u, p)`, `g_v (t, R_θ x) = R_θ (g_u (t, x))` for
all `x`, with `g = ∂ₜu + (u · ∇) u - ν Δu + ∇p`, and that the initial velocity of `v` is the
rotated initial velocity of `u`: `v (0, R_θ x) = R_θ (u (0, x))` for all `x`. Then `v` is the
rotated velocity on the slab: `v (t, R_θ x) = R_θ (u (t, x))` for all `t ∈ [0, T]` and all `x`.

Why it matters: this is the step that turns uniqueness into symmetry. With `(v, q) = (u, p)` it
says that a flow inherits a rotation symmetry of its residual and its datum
(`equivariant_on_Icc`).

The proof applies the uniqueness lemma `NavierStokesR3.Reduction.eq_on_Icc` to the rotated pair
`(rotate θ u, rotateScalar θ p)` and to `(v, q)`. The pressures enter only through their
smoothness and the residuals; they are not compared. -/
theorem eq_rotate_on_Icc {ν T θ : ℝ} (hν : 0 < ν) {u v : VelocityField} {p q : PressureField}
    {K : Set ℝ^3}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T)) (hv : ContDiffOn ℝ ∞ v (Comparison.slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T)) (hq : ContDiffOn ℝ ∞ q (Comparison.slab 0 T))
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K)
    (hev : UniformFiniteEnergy (Icc (0 : ℝ) T) v)
    (hdu : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3, spatialDivergence u t x = 0)
    (hdv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3, spatialDivergence v t x = 0)
    (hres : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3,
      navierStokesResidual ν v q t (frame θ x) = frame θ (navierStokesResidual ν u p t x))
    (hzero : ∀ x : ℝ^3, v (0, frame θ x) = frame θ (u (0, x))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3, v (t, frame θ x) = frame θ (u (t, x)) := by
  rcases le_or_gt T 0 with hT | hT
  · intro t ht x
    rw [le_antisymm (ht.2.trans hT) ht.1]
    exact hzero x
  have key := NavierStokesR3.Reduction.eq_on_Icc hν hT (rotate_contDiffOn hu θ) hv
    (rotateScalar_contDiffOn hp θ) hq (hK.image (frame θ).continuous)
    (fun t ht ↦ tsupport_rotate_subset (hsupp t ht) θ) hev
    (fun t ht x ↦ by rw [spatialDivergence_rotate, hdu t ht]) hdv
    (fun t ht x ↦ by
      rw [residual_rotate ν θ u p t x (differentiableAt_spatialDerivative
        ((hu.contDiff_prodMk_right ⟨ht.1.le, ht.2.le⟩).contDiffAt.of_le (by simp))),
        ← hres t ht, frame_inverse'])
    (fun x ↦ by rw [rotate_apply, ← hzero, frame_inverse'])
  intro t ht x
  rw [← key t ht (frame θ x), rotate_apply, frame_inverse]

/-- **A flow inherits the rotation symmetry of its residual and of its datum.** Let `ν > 0`, let
`T` be real and let `θ` be an angle. Let `u`, `p` be smooth on the slab `[0, T] × ℝ³`, let the
supports of the spatial slices of `u` at the times of `[0, T]` lie in one compact set `K`, and
let `u` be divergence free at the times of `(0, T)`. Suppose that the residual
`g = ∂ₜu + (u · ∇) u - ν Δu + ∇p` commutes with the rotation by `θ` about the vertical axis at
the times of `(0, T)`, `g (t, R_θ x) = R_θ (g (t, x))` for all `x`, and that the initial velocity
does: `u (0, R_θ x) = R_θ (u (0, x))` for all `x`. Then the velocity commutes with the rotation
on the slab: `u (t, R_θ x) = R_θ (u (t, x))` for all `t ∈ [0, T]` and all `x`.

This is `eq_rotate_on_Icc` with `(v, q) = (u, p)`. No bound for the kinetic energy is assumed:
for a smooth velocity with slices supported in one compact set it holds
(`NavierStokesR3.CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab`). Nothing is
assumed or concluded about the symmetry of the pressure.

Why it matters: this is the statement on which the thought experiment rests. A force and a
datum with a rotation symmetry give a velocity with that symmetry, as long as the flow is
smooth with slices in one compact set. The statement is about a flow that is given. -/
@[answers perturbation : all]
theorem equivariant_on_Icc {ν T θ : ℝ} (hν : 0 < ν) {u : VelocityField} {p : PressureField}
    {K : Set ℝ^3}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T)) (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3, spatialDivergence u t x = 0)
    (hres : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3,
      navierStokesResidual ν u p t (frame θ x) = frame θ (navierStokesResidual ν u p t x))
    (hzero : ∀ x : ℝ^3, u (0, frame θ x) = frame θ (u (0, x))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3, u (t, frame θ x) = frame θ (u (t, x)) :=
  eq_rotate_on_Icc hν hu hu hp hp hK hsupp
    (NavierStokesR3.CompactComparisonBounds.uniformFiniteEnergy_of_compact_slab hu hK hsupp)
    hdiv hdiv hres hzero

/-- **A flow of Theorem 1.1 inherits the rotation symmetry of its force, time by time.** Let
`(u, p, f)` have the properties of Theorem 1.1 at a viscosity `ν > 0`, let `θ` be an angle and
let `0 ≤ t < 1`. If the force commutes with the rotation by `θ` at every earlier time,
`f (s, R_θ y) = R_θ (f (s, y))` for `0 < s < t` and all `y`, then the velocity commutes with it at
the time `t`: `u (t, R_θ x) = R_θ (u (t, x))` for all `x`.

Why it matters: for the flows of Theorem 1.1 the symmetry of the velocity at a time is decided
by the force before that time.
Proof idea: `equivariant_on_Icc` on the slab `[0, t]`, where the residual is the force and the
initial velocity is zero. -/
theorem candidate_equivariant_at {ν θ : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hν : 0 < ν) (hc : CandidateProperties ν u p f K) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1)
    (hf : ∀ s ∈ Ioo (0 : ℝ) t, ∀ y : ℝ^3, f (s, frame θ y) = frame θ (f (s, y))) (x : ℝ^3) :
    u (t, frame θ x) = frame θ (u (t, x)) := by
  have hsub : Comparison.slab 0 t ⊆ preSingularDomain :=
    fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt ht.2⟩, mem_univ _⟩
  exact equivariant_on_Icc hν (hc.velocity_smooth.mono hsub) (hc.pressure_smooth.mono hsub)
    hc.support_compact (fun s hs ↦ hc.velocity_support s ⟨hs.1, hs.2.trans_lt ht.2⟩)
    (fun s hs y ↦ hc.divergence_free s ⟨hs.1.le, hs.2.trans ht.2⟩ y)
    (fun s hs y ↦ by
      have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
      rw [hc.navier_stokes s hs1, hc.navier_stokes s hs1, hf s hs])
    (fun y ↦ by rw [hc.zero_initial_velocity, hc.zero_initial_velocity, map_zero])
    t ⟨ht.1, le_rfl⟩ x

/-- **A flow of Theorem 1.1 inherits the rotation symmetry of its force.** Let `(u, p, f)` have
the properties of Theorem 1.1 at a viscosity `ν > 0` and let `θ` be an angle. If
`f (t, R_θ x) = R_θ (f (t, x))` for `0 < t < 1` and all `x`, then
`u (t, R_θ x) = R_θ (u (t, x))` for `0 ≤ t < 1` and all `x`. Applied to every angle: if the force
is axisymmetric before the singular time, so is the velocity. The statement is about a flow that
is given. It does not say that a flow with these properties exists for a force that commutes
with a rotation other than the identity.

Why it matters: it states the inheritance for all times before the singular time at once: a
flow of Theorem 1.1 cannot lose a rotation symmetry that its force has until then.
Proof idea: `candidate_equivariant_at` at each time. -/
theorem candidate_equivariant {ν θ : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hν : 0 < ν) (hc : CandidateProperties ν u p f K)
    (hf : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ^3, f (t, frame θ x) = frame θ (f (t, x))) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, u (t, frame θ x) = frame θ (u (t, x)) :=
  fun _ ht x ↦ candidate_equivariant_at hν hc ht
    (fun s hs y ↦ hf s ⟨hs.1, hs.2.trans ht.2⟩ y) x

/-- **A global solution with compact support inherits the rotation symmetry of its force.** Let
`ν > 0`, let `T` be real, let `s` be a global smooth solution of uniformly bounded energy from
rest for the force `g` at viscosity `ν`, and let the supports of the spatial slices of its
velocity at the times of `[0, T]` lie in one compact set. If `g (t, R_θ x) = R_θ (g (t, x))` for
`0 < t < T` and all `x`, then the velocity of `s` commutes with the rotation by `θ` at all times
of `[0, T]`. Without the compact set nothing is proved: the uniqueness lemma needs it.

Why it matters: it is the same statement for the global solutions of bounded energy from rest,
the class `GlobalFiniteEnergySolution` of the problem statement.
Proof idea: `equivariant_on_Icc` on the slab `[0, T]`, where the residual is the force and the
initial velocity is zero. -/
theorem globalSolution_equivariant {ν T θ : ℝ} (hν : 0 < ν) {g : VelocityField}
    (s : GlobalFiniteEnergySolution ν g) {K : Set ℝ^3} (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ s.velocity (t, x)) ⊆ K)
    (hg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3, g (t, frame θ x) = frame θ (g (t, x))) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3,
      s.velocity (t, frame θ x) = frame θ (s.velocity (t, x)) := by
  have hsub : Comparison.slab 0 T ⊆ futureDomain := fun z hz ↦ ⟨hz.1.1, mem_univ _⟩
  exact equivariant_on_Icc hν (s.velocity_smooth.mono hsub) (s.pressure_smooth.mono hsub) hK
    hsupp (fun t ht x ↦ s.divergence_free t ht.1.le x)
    (fun t ht x ↦ by rw [s.navier_stokes t ht.1, s.navier_stokes t ht.1, hg t ht])
    (fun x ↦ by rw [s.zero_initial_velocity, s.zero_initial_velocity, map_zero])

/-! ## The angular average of a force -/

/-- The rotated field at a rotated point: `rotate φ f (t, R_θ x) = R_θ (rotate (φ - θ) f (t, x))`,
for every field `f` and all angles `φ`, `θ`. -/
theorem rotate_frame (f : VelocityField) (φ θ t : ℝ) (x : ℝ^3) :
    rotate φ f (t, frame θ x) = frame θ (rotate (φ - θ) f (t, x)) := by
  have h1 : -φ + θ = -(φ - θ) := by ring
  have h2 : θ + (φ - θ) = φ := by ring
  rw [rotate_apply, rotate_apply, ← frame_add, ← frame_add, h1, h2]

/-- The angular average of a velocity field about the vertical axis: the mean over the angles
`φ ∈ [0, 2π]` of the rotated fields, `(t, x) ↦ (2π)⁻¹ ∫₀^{2π} R_φ (f (t, R_{-φ} x)) dφ`. The
integral is the Bochner integral, which is zero if the integrand is not integrable. -/
def angularAverage (f : VelocityField) : VelocityField :=
  fun z ↦ (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, rotate φ f z

/-- **The angular average commutes with every rotation about the vertical axis.** For every
velocity field `f`, every angle `θ` and every point `(t, x)`:
`angularAverage f (t, R_θ x) = R_θ (angularAverage f (t, x))`. No continuity or integrability
is assumed: the integrand is `2π`-periodic in the angle, and a linear isometry commutes with the
Bochner integral.

Why it matters: an angular average satisfies the symmetry hypothesis of `equivariant_on_Icc`
for every angle, which gives `axisymmetric_of_angularAverage`. -/
theorem angularAverage_frame (f : VelocityField) (θ t : ℝ) (x : ℝ^3) :
    angularAverage f (t, frame θ x) = frame θ (angularAverage f (t, x)) := by
  have hper : Function.Periodic (fun φ : ℝ ↦ rotate φ f (t, x)) (2 * Real.pi) := fun φ ↦ by
    change rotate (φ + 2 * Real.pi) f (t, x) = rotate φ f (t, x)
    rw [rotate_apply, rotate_apply, PhysicalCurlCovariance.frame_periodic φ, neg_add',
      PhysicalCurlCovariance.frame_periodic.sub_eq]
  have h2 : ∫ φ in (0 : ℝ)..2 * Real.pi, frame θ (rotate (φ - θ) f (t, x)) =
      frame θ (∫ φ in (0 : ℝ)..2 * Real.pi, rotate (φ - θ) f (t, x)) :=
    (frameEquiv θ).toLinearIsometry.intervalIntegral_comp_comm fun φ ↦ rotate (φ - θ) f (t, x)
  have h3 : ∫ φ in (0 : ℝ)..2 * Real.pi, rotate (φ - θ) f (t, x) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, rotate φ f (t, x) := by
    have h := hper.intervalIntegral_add_eq (0 - θ) 0
    rw [intervalIntegral.integral_comp_sub_right (fun φ : ℝ ↦ rotate φ f (t, x)) θ,
      show 2 * Real.pi - θ = 0 - θ + 2 * Real.pi by ring, h, zero_add]
  simp only [angularAverage, rotate_frame]
  rw [h2, h3, map_smul]

/-- **The angular average of an axisymmetric field is the field.** If at the time `t` the field
`f` commutes with every rotation about the vertical axis, `f (t, R_θ x) = R_θ (f (t, x))` for all
`θ` and `x`, then `angularAverage f (t, x) = f (t, x)` for all `x`.

Why it matters: the average changes nothing in a field that is already axisymmetric. So an
axisymmetric residual is an angular average (the instance `jet`), and the average of an average
is that average (`NavierStokes.Experiments.FlatAverage.angularAverage_angularAverage`).
Proof idea: every rotated field has the value of the field at the point, so the mean is the
mean of a constant. -/
theorem angularAverage_of_equivariant {f : VelocityField} {t : ℝ}
    (h : ∀ (θ : ℝ) (x : ℝ^3), f (t, frame θ x) = frame θ (f (t, x))) (x : ℝ^3) :
    angularAverage f (t, x) = f (t, x) := by
  have h' (φ : ℝ) : rotate φ f (t, x) = f (t, x) := (rotate_eq_iff φ f t).2 (h φ) x
  simp only [angularAverage, h']
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

/-- The angular average of a smooth field is smooth.

Why it matters: with `compactPositiveTimeSupport_angularAverage` it shows that the angular
average of a force of the class of Theorem 1.1 is a force of that class.
Proof idea: the rotated field is smooth jointly in the point and the angle, and the integral
over a compact interval of a jointly smooth function is smooth
(`NavierStokes.ParametricRephase.intervalIntegral_contDiffOn_of_joint`). -/
theorem angularAverage_contDiff {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (angularAverage f) := by
  have hF : ContDiff ℝ ∞ (fun w : SpaceTime × ℝ ↦ rotate w.2 f w.1) :=
    (CylindricalResidual.contDiff_frame.comp contDiff_snd).clm_apply
      (hf.comp (contDiff_fst.fst.prodMk
        ((CylindricalResidual.contDiff_frame.comp contDiff_snd.neg).clm_apply
          contDiff_fst.snd)))
  have h := ParametricRephase.intervalIntegral_contDiffOn_of_joint
    (fun w : SpaceTime × ℝ ↦ rotate w.2 f w.1) univ isOpen_univ hF.contDiffOn 0 (2 * Real.pi)
    Real.two_pi_pos.le
  exact (contDiffOn_univ.1 h).const_smul _

/-- **The angular average keeps the force class of Theorem 1.1.** If the support of `f` is
compact and contained in positive time, so is the support of `angularAverage f`: it lies in the
union of the rotated supports.

Why it matters: with `angularAverage_contDiff` it shows that the angular average of a force of
the class of Theorem 1.1 is a force of that class.
Proof idea: the union of the rotated supports is the image of the compact set
`[0, 2π] × tsupport f` under a continuous map. Outside it every rotated field vanishes, so the
average vanishes. -/
theorem compactPositiveTimeSupport_angularAverage {f : VelocityField}
    (hf : CompactPositiveTimeSupport f) : CompactPositiveTimeSupport (angularAverage f) := by
  have hcont : Continuous (fun q : ℝ × SpaceTime ↦ ((q.2.1, frame q.1 q.2.2) : SpaceTime)) :=
    continuous_snd.fst.prodMk
      (((CylindricalResidual.contDiff_frame (n := 0)).continuous.comp continuous_fst).clm_apply
        continuous_snd.snd)
  have hS : IsCompact ((fun q : ℝ × SpaceTime ↦ ((q.2.1, frame q.1 q.2.2) : SpaceTime)) ''
      (Icc 0 (2 * Real.pi) ×ˢ tsupport f)) := (isCompact_Icc.prod hf.1.isCompact).image hcont
  have hsub : tsupport (angularAverage f) ⊆
      (fun q : ℝ × SpaceTime ↦ ((q.2.1, frame q.1 q.2.2) : SpaceTime)) ''
        (Icc 0 (2 * Real.pi) ×ˢ tsupport f) := by
    refine closure_minimal (fun z hz ↦ ?_) hS.isClosed
    by_contra hzS
    refine Function.mem_support.1 hz ?_
    have h0 : EqOn (fun φ : ℝ ↦ rotate φ f z) (fun _ ↦ 0) (uIcc (0 : ℝ) (2 * Real.pi)) := by
      intro φ hφ
      by_contra hne
      rw [uIcc_of_le Real.two_pi_pos.le] at hφ
      refine hzS ⟨(φ, (z.1, frame (-φ) z.2)),
        ⟨hφ, subset_tsupport f (Function.mem_support.2 fun h ↦ hne ?_)⟩,
        Prod.ext rfl (frame_inverse' φ z.2)⟩
      change frame φ (f (z.1, frame (-φ) z.2)) = 0
      rw [h, map_zero]
    change (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, rotate φ f z = 0
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, smul_zero]
  refine ⟨hS.of_isClosed_subset (isClosed_tsupport _) hsub, fun z hz ↦ ?_⟩
  obtain ⟨q, hq, rfl⟩ := hsub hz
  exact ⟨(hf.2 hq.2).1, mem_univ _⟩

/-- **With the angular average of a force, a flow of the comparison class is axisymmetric.** Let
`ν > 0` and let `T` be real. Let `u`, `p` be smooth on the slab `[0, T] × ℝ³`, let the supports
of the spatial slices of `u` at the times of `[0, T]` lie in one compact set, and let `u` be
divergence free at the times of `(0, T)`. If at the times of `(0, T)` the residual
`∂ₜu + (u · ∇) u - ν Δu + ∇p` is the angular average of a field `f` (any field), and the initial
velocity commutes with every rotation about the vertical axis (for instance it is zero), then
the velocity commutes with every rotation about the vertical axis at all times of `[0, T]`. The
statement is about a flow that is given: it does not say that such a flow exists for a given
`f`, and it says nothing about how long the flow stays smooth.

Why it matters: this is the answer to the thought experiment in this class. If the averaged
force has a smooth flow with slices in one compact set, that flow is axisymmetric.
Proof idea: `equivariant_on_Icc` for every angle. The residual commutes with each rotation by
`angularAverage_frame`. -/
@[answers perturbation : all]
theorem axisymmetric_of_angularAverage {ν T : ℝ} (hν : 0 < ν) {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3}
    (hu : ContDiffOn ℝ ∞ u (Comparison.slab 0 T)) (hp : ContDiffOn ℝ ∞ p (Comparison.slab 0 T))
    (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x : ℝ^3 ↦ u (t, x)) ⊆ K)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3, spatialDivergence u t x = 0)
    (hres : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x : ℝ^3,
      navierStokesResidual ν u p t x = angularAverage f (t, x))
    (hzero : ∀ (θ : ℝ) (x : ℝ^3), u (0, frame θ x) = frame θ (u (0, x))) :
    ∀ θ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3, u (t, frame θ x) = frame θ (u (t, x)) :=
  fun θ ↦ equivariant_on_Icc hν hu hp hK hsupp hdiv
    (fun t ht x ↦ by rw [hres t ht, hres t ht, angularAverage_frame]) (hzero θ)

/-! ## Instances of the hypotheses -/

-- For the angle zero the rotation is the identity, so the hypothesis of `candidate_equivariant`
-- holds for every flow with the properties of Theorem 1.1.
example {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3} (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) :
    ∀ t ∈ Ico (0 : ℝ) 1, ∀ x : ℝ^3, u (t, frame 0 x) = frame 0 (u (t, x)) :=
  candidate_equivariant hν hc fun _ _ x ↦ by rw [frame_zero, frame_zero]

-- For fields with `RefinedProperties`, which exist at every viscosity `ν > 0`
-- (`NavierStokesR3.breakdown_refined`), the hypothesis of `candidate_equivariant_at` holds for
-- every angle at every time `t ≤ 1 - 2^(-5 × 10⁶⁹)`: the force vanishes before that time. The
-- conclusion is known there: the flow is at rest at these times.
example {ν θ : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3} (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) (r : RefinedProperties u p f) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t ≤ 1 - (2 : ℝ) ^ (-(5 * 10 ^ 69 : ℤ))) (x : ℝ^3) :
    u (t, frame θ x) = frame θ (u (t, x)) :=
  candidate_equivariant_at hν hc ht (fun s hs y ↦ by
    rw [r.force_rest s (hs.2.trans_le ht'), r.force_rest s (hs.2.trans_le ht'), map_zero]) x

-- The hypotheses of `globalSolution_equivariant` hold with the angle zero for the stopped flows
-- of `CandidateProperties.exists_stopped`: global solutions, for a smooth force of compact
-- support, whose velocity is that of a flow of Theorem 1.1 until the time `T₁` and has its
-- spatial slices in the compact set of that flow.
example {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set ℝ^3} (hν : 0 < ν)
    (hc : CandidateProperties ν u p f K) {T₁ T₂ : ℝ} (h0 : 0 < T₁) (h12 : T₁ < T₂)
    (h2 : T₂ < 1) :
    ∃ g : VelocityField, ∃ s : GlobalFiniteEnergySolution ν g, ∀ t ∈ Icc (0 : ℝ) T₁,
      ∀ x : ℝ^3, s.velocity (t, frame 0 x) = frame 0 (s.velocity (t, x)) := by
  obtain ⟨g, -, -, -, -, s, -, -, hs, -⟩ := hc.exists_stopped h0 h12 h2
  exact ⟨g, s, globalSolution_equivariant hν s hc.support_compact (fun t ht ↦ hs t ht.1)
    fun _ _ x ↦ by rw [frame_zero, frame_zero]⟩

/-- The profile `(t, s, z) ↦ σ (1 - s) σ (1 - z²)`, where `σ` is Mathlib's smooth transition, which
is `0` on `(-∞, 0]` and `1` on `[1, ∞)`. The profile is smooth, it is `1` at `s = 0`, `z = 0`, and
it vanishes for `s ≥ 1` and for `|z| ≥ 1`. -/
def bumpProfile : AxisymmetricFields.Profile :=
  fun q ↦ Real.smoothTransition (1 - q.2.1) * Real.smoothTransition (1 - q.2.2 ^ 2)

/-- The profile `bumpProfile` is smooth. -/
theorem contDiff_bumpProfile : ContDiff ℝ ∞ bumpProfile :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_fst.comp contDiff_snd))).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_snd.comp contDiff_snd).pow 2)))

/-- The value of `bumpProfile` at `s = 0`, `z = 0` is `1`, at every time. -/
theorem bumpProfile_origin (t : ℝ) : bumpProfile (t, (0, 0)) = 1 := by
  change Real.smoothTransition (1 - 0) * Real.smoothTransition (1 - (0 : ℝ) ^ 2) = 1
  rw [sub_zero, zero_pow two_ne_zero, sub_zero, Real.smoothTransition.one, mul_one]

/-- The velocity field `jet`: the stationary axisymmetric field of (4.5) of the paper with the
profiles `H = bumpProfile` and `K = 0`, that is the spatial curl of the potential
`(-(1/2) x₁ H, (1/2) x₀ H, 0)` with `H` evaluated at `(t, s, z) = (t, (x₀² + x₁²) / 2, x₂)`. -/
def jet : VelocityField := AxisymmetricFields.velocity bumpProfile fun _ ↦ 0

/-- `jet` is smooth on every set of the form `times × ℝ³`.

Why it matters: it is the smoothness hypothesis of `equivariant_on_Icc` for the instance `jet`.
Proof idea: the profile is smooth (`contDiff_bumpProfile`), and the field (4.5) of a smooth
profile is smooth. -/
theorem jet_contDiffOn (times : Set ℝ) : ContDiffOn ℝ ∞ jet (times ×ˢ univ) :=
  AxisymmetricFields.contDiffOn_velocity contDiff_bumpProfile.contDiffOn contDiffOn_const
    (by simp)

/-- `jet` commutes with every rotation about the vertical axis, at every point.

Why it matters: it is the symmetry of the datum in the instance, and it gives the symmetry of
the residual (`jet_residual_frame`).
Proof idea: the fields (4.5) commute with the rotations about the axis
(`AxisymmetricCore.velocity_frame`). -/
theorem jet_frame (θ t : ℝ) (x : ℝ^3) : jet (t, frame θ x) = frame θ (jet (t, x)) :=
  AxisymmetricCore.velocity_frame _ _ t θ x
    (contDiff_bumpProfile.differentiable (by simp) _) (differentiableAt_const _)

/-- `jet` is divergence free.

Why it matters: it is the hypothesis on the divergence of `equivariant_on_Icc` for the instance.
Proof idea: the fields (4.5) of a `C²` profile are divergence free
(`AxisymmetricFields.divergence_velocity_on`). -/
theorem jet_divergence (t : ℝ) (x : ℝ^3) : spatialDivergence jet t x = 0 :=
  AxisymmetricFields.divergence_velocity_on (times := univ)
    (contDiff_bumpProfile.of_le (by simp)).contDiffOn contDiffOn_const (mem_univ t) x

/-- At the origin `jet` is the vertical unit vector, at every time: the field is not zero. -/
theorem jet_origin (t : ℝ) : jet (t, 0) = coordinateVector 2 := by
  have h := AxisymmetricFields.velocity_on_axis bumpProfile (fun _ ↦ 0) t 0
    (contDiff_bumpProfile.differentiable (by simp) _) (differentiableAt_const _) (by simp)
    (by simp)
  rw [jet, h, PiLp.zero_apply, bumpProfile_origin, one_smul]

/-- `jet` does not vanish at the origin, at any time.

Why it matters: the instance of `equivariant_on_Icc` is not the zero field.
Proof idea: at the origin `jet` is the vertical unit vector (`jet_origin`). -/
theorem jet_origin_ne_zero (t : ℝ) : jet (t, 0) ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun v : ℝ^3 ↦ v 2) ((jet_origin t).symm.trans h)
  simp [coordinateVector] at h2

/-- The spatial slices of `jet` are supported in the compact cylinder `x₀² + x₁² ≤ 2`,
`|x₂| ≤ 1`.

Why it matters: it is the hypothesis on the supports of `equivariant_on_Icc` for the instance.
Proof idea: `jet` is the curl of a potential that vanishes where the profile vanishes, and the
profile vanishes outside the cylinder. -/
theorem jet_tsupport_subset (t : ℝ) :
    tsupport (fun x : ℝ^3 ↦ jet (t, x)) ⊆
      {x : ℝ^3 | AxisymmetricFields.radialEnergy x ≤ 1 ∧ |x 2| ≤ 1} := by
  refine (Core.SpatialCurl.tsupport_curl_subset
    (fun y : ℝ^3 ↦ AxisymmetricFields.potential bumpProfile (fun _ ↦ 0) (t, y))).trans
    (closure_minimal (fun x hx ↦ ?_) (AxisymmetricFields.isCompact_cylinder 1 1).isClosed)
  by_contra hC
  have h0 : bumpProfile (AxisymmetricFields.profilePoint t x) = 0 := by
    change Real.smoothTransition (1 - AxisymmetricFields.radialEnergy x) *
      Real.smoothTransition (1 - x 2 ^ 2) = 0
    rcases not_and_or.1 hC with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · have h2 : 1 < x 2 ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 (not_le.1 h)
      rw [Real.smoothTransition.zero_of_nonpos (x := 1 - x 2 ^ 2) (by linarith), mul_zero]
  refine absurd ?_ (Function.mem_support.1 hx)
  simp [AxisymmetricFields.potential, h0]

/-- The residual of `jet` with the pressure zero commutes with every rotation about the vertical
axis, at every point and for every viscosity.

Why it matters: it is the symmetry of the residual, the main hypothesis of `equivariant_on_Icc`
and of `axisymmetric_of_angularAverage`, for the instance.
Proof idea: `residual_frame` for the symmetric field `jet` (`jet_frame`) and the pressure zero. -/
theorem jet_residual_frame (ν θ t : ℝ) (x : ℝ^3) :
    navierStokesResidual ν jet (fun _ ↦ 0) t (frame θ x) =
      frame θ (navierStokesResidual ν jet (fun _ ↦ 0) t x) :=
  residual_frame (fun s y ↦ jet_frame θ s y) (fun _ _ ↦ rfl)
    (differentiableAt_spatialDerivative
      (((jet_contDiffOn univ).contDiff_prodMk_right (mem_univ t)).contDiffAt.of_le (by simp)))

-- The hypotheses of `equivariant_on_Icc` hold for the velocity `jet` with the pressure zero, for
-- every viscosity `ν > 0`, every `T` and every angle; `jet` is not zero (`jet_origin_ne_zero`).
example {ν : ℝ} (hν : 0 < ν) (T θ : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3, jet (t, frame θ x) = frame θ (jet (t, x)) :=
  equivariant_on_Icc hν (p := fun _ ↦ 0) (jet_contDiffOn _) contDiffOn_const
    (AxisymmetricFields.isCompact_cylinder 1 1) (fun t _ ↦ jet_tsupport_subset t)
    (fun t _ x ↦ jet_divergence t x) (fun t _ x ↦ jet_residual_frame ν θ t x)
    (fun x ↦ jet_frame θ 0 x)

-- The hypotheses of `axisymmetric_of_angularAverage` hold for `jet` with the pressure zero: its
-- residual commutes with every rotation, so it is its own angular average.
example {ν : ℝ} (hν : 0 < ν) (T : ℝ) :
    ∀ θ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : ℝ^3, jet (t, frame θ x) = frame θ (jet (t, x)) :=
  axisymmetric_of_angularAverage hν (p := fun _ ↦ 0)
    (f := fun z ↦ navierStokesResidual ν jet (fun _ ↦ 0) z.1 z.2) (jet_contDiffOn _)
    contDiffOn_const (AxisymmetricFields.isCompact_cylinder 1 1)
    (fun t _ ↦ jet_tsupport_subset t) (fun t _ x ↦ jet_divergence t x)
    (fun t _ x ↦ (angularAverage_of_equivariant
      (f := fun z ↦ navierStokesResidual ν jet (fun _ ↦ 0) z.1 z.2)
      (fun θ y ↦ jet_residual_frame ν θ t y) x).symm)
    (fun θ x ↦ jet_frame θ 0 x)

end NavierStokes.Experiments.Axisymmetry
