/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

The affine time derivative and pressure calculation are adapted from
`CCPoint.Exact.hasDerivWithinAt_fullField` and `CCPoint.Exact.pressure_pd3` in
`sources/ccpoint-lean/CCPoint/Exact/Layer.lean`.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ExactAffineEuler.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Wave
public import Euler.Torus.Statement
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# The exact wave of Craik and Criminale over a linear flow on `ℝ³`

## Motivation

Is the sum of a linear flow `D(t) x` and a plane wave `a(t) F(k(t) · x)` a solution of the Euler
equations? This is the first assertion of Lemma 2.1 of the paper (Subsection 2.1): if `D` has
trace zero and `D' + D²` is symmetric, and the wave vector `k` and the amplitude `a` solve the
equations (2.1) with `k · a = 0`, then `D x + a F(k · x)` is divergence-free and solves the Euler
equations on `ℝ³` with the pressure `-x · (D' + D²) x / 2 - p_w P(k · x)`, where `P' = F`. This
wave is the building block of the construction: every wave that is added on the torus is a
localized copy of it, transported by the flow of the earlier waves. This module proves the
assertion. The proof of Theorem 1.1 uses the two equations (2.1) and not this solution on `ℝ³`,
which enters only the statement of Lemma 2.1 in the form of the paper.

## The idea

The gradient of the wave is `F'(k · x) a ⊗ k`, so its divergence is `F'(k · x) k · a = 0`. In the
material acceleration `∂ₜu + (u · ∇)u` of `u = D x + a F(k · x)` three things happen. The linear
flow gives `(D' + D²) x`. The phase `k · x` is constant along the linear flow, because
`k' = -Dᵀ k`: the terms `F'(k · x) (k' · x + k · D x) a` cancel. And the wave `w = a F(k · x)`
does not advect itself, because `(w · ∇) w = (k · a) F F' a = 0`. What is left is
`F(k · x) (a' + D a) = F(k · x) p_w k`, the gradient of `p_w P(k · x)`. Since `D' + D²` is
symmetric, `(D' + D²) x` is the gradient of `x · (D' + D²) x / 2`. So the pressure of the lemma
balances the acceleration.

## Main results

* **definition** `TorusEuler.affineWaveVelocity`: the velocity
  `u(t, x) = D(t) x + F(k(t) · x) a(t)`.
* **definition** `TorusEuler.affineWavePressureCoeff`: the coefficient `p_w = 2 k · D a / |k|²` of
  (2.1).
* **definition** `TorusEuler.affineWavePressure`: the pressure
  `p(x) = -x · S x / 2 - p_w P(k · x)` at a fixed time, with `S = D' + D²`.
* **family** `TorusEuler.affineWave_materialAcceleration`: at a time `t` at which `k' = -Dᵀ k` and
  `k · a = 0`, the acceleration `∂ₜu + (u · ∇)u` of the wave equals
  `(D' + D²) x + F(k · x) (a' + D a)`.
* **family** `TorusEuler.affineWave_solvesEulerOn`: for every set `s` of times with unique
  derivatives, every differentiable profile `F` with a primitive `P`, every `D` that is
  differentiable within `s` with `tr D = 0` and `D' + D²` symmetric on `s`, and every pair
  `(k, a)` with `k' = -Dᵀ k`, `a' = -D a + p_w k` and `k · a = 0` on `s`: at every time of `s` and
  every point of `ℝ³`, `∂ₜu + (u · ∇)u + ∇p = 0` and `div u = 0`, with the time derivative taken
  within `s`.

## Relations

The gradient of the plane wave is `TorusEuler.hasFDerivAt_planeWave` (`Euler.Torus.Affine.Wave`).
The divergence and the type of a velocity are those of `Euler.Torus.Statement`.
`TorusEuler.PaperAffine.exactWave` (`Euler.Torus.Paper.AffineStatements`), Lemma 2.1 in the form
of the paper, combines `affineWave_solvesEulerOn` with `TorusEuler.affineWave_propagation`
(`Euler.Torus.Affine.Propagation`). No other module uses the declarations of this module.
Declarations of this module are adapted from an earlier Lean development, which the header
comment of the file names.

## What stays open

The profile is any differentiable function with a primitive: that it is odd, of period one and
has `F'(0) = 1` is not needed for the equations. The condition `k · a = 0` is a hypothesis at
all times of `s`. That it holds at all times once it holds at one time is
`TorusEuler.affineWave_propagation`, and that a pair `(k, a)` exists is
`TorusEuler.affineWave_exists_Icc` (`Euler.Torus.Affine.Existence`). The equations are on `ℝ³`:
the wave is not periodic, and this is not a solution on the torus.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

/-- The affine velocity plus one plane wave in Lemma 2.1 (cc:lem:wave):
`affineWaveVelocity F D k a t x = D t x + F ⟪k t, x⟫ • a t`, the linear flow `D(t) x` plus the
wave `a(t) F(k(t) · x)` with the profile `F`, the wave vector `k` and the amplitude `a`. This is
the wave of Craik and Criminale on `ℝ³`, the model of every wave of the construction. -/
noncomputable def affineWaveVelocity (F : ℝ → ℝ) (D : ℝ → Vec3 →L[ℝ] Vec3) (k a : ℝ → Vec3) :
    Velocity :=
  fun t x => D t x + F ⟪k t, x⟫_ℝ • a t

/-- The coefficient of the wave pressure in (cc:eq:wave-ode), equation (2.1) of the paper:
`p_w = 2 k · D a / |k|²`. It is the multiple of `k` in the amplitude equation
`a' = -D a + p_w k` for which `k · a` stays zero. -/
noncomputable def affineWavePressureCoeff (D : Vec3 →L[ℝ] Vec3) (k a : Vec3) : ℝ :=
  2 * ⟪k, D a⟫_ℝ / ‖k‖ ^ 2

/-- The pressure at a fixed time in Lemma 2.1, with `S = D' + D²`:
`affineWavePressure P S p k x = -(1/2) ⟪x, S x⟫ - p * P ⟪k, x⟫`, the quadratic pressure of the
linear flow minus `p` times the primitive `P` of the profile at the phase `k · x`. With `p` the
coefficient `p_w` it balances the acceleration of the wave in `affineWave_solvesEulerOn`. -/
noncomputable def affineWavePressure (P : ℝ → ℝ) (S : Vec3 →L[ℝ] Vec3)
    (p : ℝ) (k : Vec3) (x : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * ⟪x, S x⟫_ℝ - p * P ⟪k, x⟫_ℝ

section

variable {F : ℝ → ℝ} {D : ℝ → Vec3 →L[ℝ] Vec3} {k a : ℝ → Vec3} {t : ℝ}
  {s : Set ℝ} {D' : Vec3 →L[ℝ] Vec3} {k' a' : Vec3} {dF : ℝ} {x : Vec3}

/-- The spatial derivative of the affine velocity plus the wave. -/
theorem hasFDerivAt_affineWaveVelocity (hF : HasDerivAt F dF ⟪k t, x⟫_ℝ) :
    HasFDerivAt (affineWaveVelocity F D k a t)
      (D t + (dF • innerSL ℝ (k t)).smulRight (a t)) x :=
  (D t).hasFDerivAt.add (hasFDerivAt_planeWave F (a t) (k t) x dF hF)

/-- The time derivative of the affine velocity plus the wave, with position fixed. -/
theorem hasDerivWithinAt_affineWaveVelocity
    (hD : HasDerivWithinAt D D' s t) (hk : HasDerivWithinAt k k' s t)
    (ha : HasDerivWithinAt a a' s t) (hF : HasDerivAt F dF ⟪k t, x⟫_ℝ) :
    HasDerivWithinAt (fun r => affineWaveVelocity F D k a r x)
      (D' x + (F ⟪k t, x⟫_ℝ • a' + (dF * ⟪k', x⟫_ℝ) • a t)) s t := by
  have hlinear : HasDerivWithinAt (fun r => D r x) (D' x) s t := by
    simpa using hD.clm_apply (hasDerivWithinAt_const t s x)
  have hphase : HasDerivWithinAt (fun r => ⟪k r, x⟫_ℝ) ⟪k', x⟫_ℝ s t := by
    simpa using hk.inner ℝ (hasDerivWithinAt_const t s x)
  exact HasDerivWithinAt.add hlinear ((hF.comp_hasDerivWithinAt t hphase).smul ha)

end

section

variable {F : ℝ → ℝ} {D : ℝ → Vec3 →L[ℝ] Vec3} {k a : ℝ → Vec3}
  {t : ℝ} {s : Set ℝ} {D' : Vec3 →L[ℝ] Vec3} {a' : Vec3} {dF : ℝ} {x : Vec3}

/-- The wave-vector ODE cancels phase transport, and perpendicularity
cancels self-advection in the material acceleration. Precisely, at a time `t` of a set `s` that
has unique derivatives at `t`, let `D` and `a` be differentiable within `s`, let `k` have the
derivative `-(D t)ᵀ (k t)`, let `F` be differentiable at the phase `⟪k t, x⟫`, and let
`⟪k t, a t⟫ = 0`. Then the material acceleration `∂ₜu + (u · ∇)u` of the velocity
`u = affineWaveVelocity F D k a` at `(t, x)` equals `(D' + D²) x + F ⟪k t, x⟫ • (a' + D a)`: the
terms with the derivative of `F` have cancelled. `affineWave_solvesEulerOn` balances what
remains with the gradient of the pressure. The proof inserts the two derivatives of the
velocity and expands. -/
theorem affineWave_materialAcceleration (hs : UniqueDiffWithinAt ℝ s t)
    (hD : HasDerivWithinAt D D' s t)
    (hk : HasDerivWithinAt k (-((D t).adjoint (k t))) s t)
    (ha : HasDerivWithinAt a a' s t) (hF : HasDerivAt F dF ⟪k t, x⟫_ℝ)
    (hperp : ⟪k t, a t⟫_ℝ = 0) :
    derivWithin (fun r => affineWaveVelocity F D k a r x) s t +
      fderiv ℝ (affineWaveVelocity F D k a t) x (affineWaveVelocity F D k a t x) =
      (D' + (D t).comp (D t)) x + F ⟪k t, x⟫_ℝ • (a' + D t (a t)) := by
  rw [(hasDerivWithinAt_affineWaveVelocity hD hk ha hF).derivWithin hs,
    (hasFDerivAt_affineWaveVelocity (D := D) (a := a) hF).fderiv]
  simp only [affineWaveVelocity, add_apply, ContinuousLinearMap.comp_apply,
    map_add, map_smul, ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, hperp, mul_zero, zero_smul, add_zero,
    smul_add, smul_eq_mul, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, mul_neg,
    neg_smul]
  abel

/-- The divergence is the background trace plus the rank-one wave trace. -/
theorem divergence_affineWaveVelocity (hF : HasDerivAt F dF ⟪k t, x⟫_ℝ) :
    divergence (affineWaveVelocity F D k a t) x =
      LinearMap.trace ℝ Vec3 (D t : Vec3 →ₗ[ℝ] Vec3) + dF * ⟪k t, a t⟫_ℝ := by
  rw [divergence, (hasFDerivAt_affineWaveVelocity (D := D) (a := a) hF).fderiv]
  let M := D t + (dF • innerSL ℝ (k t)).smulRight (a t)
  change ∑ i : Fin 3, (M (EuclideanSpace.single i 1)) i = _
  have htrace : ∑ i : Fin 3, (M (EuclideanSpace.single i 1)) i =
      LinearMap.trace ℝ Vec3 (M : Vec3 →ₗ[ℝ] Vec3) := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [htrace]
  change LinearMap.trace ℝ Vec3 ((D t : Vec3 →ₗ[ℝ] Vec3) +
    ((dF • innerSL ℝ (k t) : Vec3 →L[ℝ] ℝ) : Vec3 →ₗ[ℝ] ℝ).smulRight (a t)) = _
  rw [map_add, LinearMap.trace_smulRight]
  rfl

end

/-- The gradient of the quadratic background pressure and the wave primitive. -/
theorem hasGradientAt_affineWavePressure {F P : ℝ → ℝ} {S : Vec3 →L[ℝ] Vec3}
    (hS : IsSelfAdjoint S) (p : ℝ) (k x : Vec3)
    (hP : HasDerivAt P (F ⟪k, x⟫_ℝ) ⟪k, x⟫_ℝ) :
    HasGradientAt (affineWavePressure P S p k)
      (-(S x + F ⟪k, x⟫_ℝ • (p • k))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hq := (hasFDerivAt_id x).inner ℝ S.hasFDerivAt
  have hw := hP.comp_hasFDerivAt x (innerSL ℝ k).hasFDerivAt
  refine ((hq.const_mul (-(1 / 2) : ℝ)).sub (hw.const_mul p)).congr_fderiv ?_
  ext v
  have hsymm : ⟪x, S v⟫_ℝ = ⟪v, S x⟫_ℝ := by
    rw [← S.adjoint_inner_left, hS.adjoint_eq, real_inner_comm]
  simp [fderivInnerCLM_apply, hsymm, real_inner_comm v (S x)]
  ring

/-- The exact affine plane wave in Lemma 2.1 satisfies the momentum and
incompressibility equations on ℝ³ for any time set with unique time derivatives. Precisely, let
`s` be a set of times with unique derivatives, let `F` be differentiable with a primitive `P`,
and let `D` have the derivative `D' t` within `s`, with `D t` of trace zero and
`D' t + D t ∘ D t` self-adjoint for `t ∈ s`. Let `k` and `a` solve `k' = -Dᵀ k` and
`a' = -D a + p_w k` within `s`, with `p_w = affineWavePressureCoeff (D t) (k t) (a t)`, and let
`⟪k t, a t⟫ = 0` for `t ∈ s`. Then at every `t ∈ s` and every `x` the velocity
`u = affineWaveVelocity F D k a` and the pressure `affineWavePressure P (D' + D²) p_w k` satisfy
`∂ₜu + (u · ∇)u + ∇p = 0`, with the time derivative within `s`, and `div u = 0`. This is the
first assertion of Lemma 2.1 of the paper. `PaperAffine.exactWave` combines it with
`affineWave_propagation`, and the main theorem does not use it. The proof adds
`affineWave_materialAcceleration` and the gradient of the pressure, and the divergence is the
trace of `D` plus `F' k · a`. -/
theorem affineWave_solvesEulerOn {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {F P : ℝ → ℝ} (hF : Differentiable ℝ F) (hP : ∀ z, HasDerivAt P (F z) z)
    {D D' : ℝ → Vec3 →L[ℝ] Vec3} {k a : ℝ → Vec3}
    (hD : ∀ t ∈ s, HasDerivWithinAt D (D' t) s t)
    (hS : ∀ t ∈ s, IsSelfAdjoint (D' t + (D t).comp (D t)))
    (htr : ∀ t ∈ s, LinearMap.trace ℝ Vec3 (D t : Vec3 →ₗ[ℝ] Vec3) = 0)
    (hk : ∀ t ∈ s, HasDerivWithinAt k (-((D t).adjoint (k t))) s t)
    (ha : ∀ t ∈ s, HasDerivWithinAt a
      (-(D t (a t)) + affineWavePressureCoeff (D t) (k t) (a t) • k t) s t)
    (hperp : ∀ t ∈ s, ⟪k t, a t⟫_ℝ = 0) :
    ∀ t ∈ s, ∀ x,
      derivWithin (fun r => affineWaveVelocity F D k a r x) s t +
        fderiv ℝ (affineWaveVelocity F D k a t) x (affineWaveVelocity F D k a t x) +
        gradient (affineWavePressure P (D' t + (D t).comp (D t))
          (affineWavePressureCoeff (D t) (k t) (a t)) (k t)) x = 0 ∧
      divergence (affineWaveVelocity F D k a t) x = 0 := by
  intro t ht x
  have hFx := (hF ⟪k t, x⟫_ℝ).hasDerivAt
  constructor
  · rw [affineWave_materialAcceleration (hs t ht) (hD t ht) (hk t ht) (ha t ht) hFx
      (hperp t ht), (hasGradientAt_affineWavePressure (hS t ht) _ _ _ (hP _)).gradient]
    simp
  · rw [divergence_affineWaveVelocity hFx, htr t ht, hperp t ht, mul_zero, add_zero]

end TorusEuler
