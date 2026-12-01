/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PeriodicMultiplierBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.TorusLerayModes
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The Leray symbol as an orthogonal projection

The vectors `a ∈ ℂ³` with `k·a = 0` are the orthogonal complement of the line spanned by a frequency
`k ∈ ℤ³`, so the Leray symbol `a - (k·a/|k|²) k` is the orthogonal projection onto them, and the
identity at `k = 0`. `TorusEuler.lerayModeProjection_toLp` states it: the projection
`TorusEuler.lerayModeProjection` at `k` sends `a` to `lerayMode k a`. It is self-adjoint by
`TorusEuler.inner_lerayModeProjection_left_eq_right`, and `Euler.Torus.Endpoint.PeriodicLerayL2`
shows that the Leray projection on `L²` of the torus acts on the mode `k` by this map.

## Motivation

Is the Leray symbol at a frequency `k` the orthogonal projection of `ℂ³` onto the vectors
perpendicular to `k`? Appendix A of the paper (Theorem A.1 and Lemma A.2) uses the periodic Leray
projection `ℙ` as an orthogonal projection on the Fourier modes. This module proves the statement
for one mode. The folder `Endpoint` assembles the modes into the projection on `L²` of the torus,
which the endpoint problem of Section 4 and the residual of Proposition 5.11 use.

## The idea

The vectors `a ∈ ℂ³` with `k·a = 0` form the orthogonal complement of the line spanned by `k` for
the Hermitian inner product, because `k` is a real vector. The orthogonal projection onto this
complement subtracts from `a` its component along `k`. This is the formula `a - (k·a/|k|²) k` of the
Leray symbol. At `k = 0` the line is zero and the projection is the identity. An orthogonal
projection is self-adjoint.

## Main results

* **definition** `TorusEuler.transverseModeSpace`: the subspace of `ℂ³` orthogonal to the frequency
  `k`; it is all of `ℂ³` for `k = 0`.
* **definition** `TorusEuler.lerayModeProjection`: the orthogonal projection onto that subspace, as
  a continuous linear map.
* **lemma** `TorusEuler.mem_transverseModeSpace_iff`: for every `k ∈ ℤ³`, a vector `a` is in the
  subspace exactly when `k·a = 0`.
* **lemma** `TorusEuler.lerayModeProjection_toLp`: for every `k` and `a`, the projection of `a` is
  `lerayMode k a`.
* **lemma** `TorusEuler.inner_lerayModeProjection_left_eq_right`: for every `k`, the projection is
  self-adjoint for the Hermitian inner product.

## Relations

The module uses `lerayMode`, `complexFrequency`, `frequencyContraction` and `frequencyNormSq` of
`Euler.Torus.Fourier.TorusLerayModes` and Mathlib's orthogonal projection onto a subspace.
`Euler.Torus.Endpoint.PeriodicLerayL2` shows that the Leray projection on `L²` acts on the mode `k`
by `lerayModeProjection k`, and it uses the self-adjointness to compute the Fourier coefficients of
a projected field. `Euler.Torus.Endpoint.PeriodicLerayReal` and
`Euler.Torus.Endpoint.MixedProjection` use `mem_transverseModeSpace_iff` to test whether a field is
divergence free on its coefficients. `Euler.Torus.Endpoint.FreezingConcreteMultipliers` uses
`lerayModeProjection_toLp`.

## What stays open

The module is about one frequency. The projection of fields, its bound on `L²` and its bounds in
Hölder norms are not here. They are in `Euler.Torus.Endpoint.PeriodicLerayL2`, in the multiplier
modules of the folder `Endpoint` and in `Euler.Torus.Fourier.PeriodicLerayHolderLift`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

/-- The orthogonal complement of the complex span of the real wave vector. At frequency zero this
subspace is the entire coefficient space. It consists of the coefficients `a` with `k·a = 0`
(`mem_transverseModeSpace_iff`), which are the coefficients at the frequency `k` of divergence-free
fields. `Euler.Torus.Endpoint.PeriodicLerayL2` describes the solenoidal subspace of `L²` by it. -/
def transverseModeSpace (k : Fin 3 → ℤ) : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) :=
  (ℂ ∙ WithLp.toLp 2 (complexFrequency k))ᗮ

/-- The continuous linear Leray symbol on complex Euclidean coefficients: the orthogonal projection
of `ℂ³`, with its Hermitian norm, onto `transverseModeSpace k`. It agrees with the formula
`lerayMode` (`lerayModeProjection_toLp`). `Euler.Torus.Endpoint.PeriodicLerayL2` shows that the
Leray projection on `L²` of the torus acts on the mode of frequency `k` by this map. -/
def lerayModeProjection (k : Fin 3 → ℤ) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (transverseModeSpace k).starProjection

private theorem inner_frequency (k : Fin 3 → ℤ) (a : ComplexVec3) :
    ⟪WithLp.toLp 2 (complexFrequency k), WithLp.toLp 2 a⟫_ℂ = frequencyContraction k a := by
  rw [PiLp.inner_apply]
  simp [frequencyContraction, complexFrequency, RCLike.inner_apply, mul_comm]

private theorem norm_sq_frequency (k : Fin 3 → ℤ) :
    ‖(WithLp.toLp 2 (complexFrequency k) : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = frequencyNormSq k := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [frequencyNormSq, complexFrequency, Complex.norm_intCast, sq_abs]

/-- A coefficient vector `a ∈ ℂ³` lies in the transverse space of the frequency `k` exactly when its
contraction with `k` vanishes, `k·a = 0`. The modules of the folder `Endpoint` test whether a field
is divergence free through this criterion on its Fourier coefficients. The proof computes the
Hermitian inner product with the real vector `k`. -/
theorem mem_transverseModeSpace_iff (k : Fin 3 → ℤ) (a : ComplexVec3) :
    (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin 3)) ∈ transverseModeSpace k ↔
      frequencyContraction k a = 0 := by
  rw [transverseModeSpace, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_frequency]

/-- The orthogonal projection onto the transverse space is the Leray symbol: for every frequency `k`
and every `a ∈ ℂ³`, `lerayModeProjection k a` is `lerayMode k a = a - (k·a/|k|²) k`, the identity
when `k = 0`. This links the formula used on trigonometric polynomials with the projection used on
`L²`. The proof is the formula for the projection onto the orthogonal complement of a line. -/
theorem lerayModeProjection_toLp (k : Fin 3 → ℤ) (a : ComplexVec3) :
    lerayModeProjection k (WithLp.toLp 2 a) = WithLp.toLp 2 (lerayMode k a) := by
  change (ℂ ∙ (WithLp.toLp 2 (complexFrequency k) : EuclideanSpace ℂ (Fin 3)))ᗮ.starProjection
    (WithLp.toLp 2 a) = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    inner_frequency, norm_sq_frequency]
  rfl

/-- At the zero frequency the Leray symbol is the identity map. -/
@[simp] theorem lerayModeProjection_zero : lerayModeProjection 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro a
  change lerayModeProjection 0 (WithLp.toLp 2 a.ofLp) = WithLp.toLp 2 a.ofLp
  rw [lerayModeProjection_toLp, lerayMode_zero]

/-- The Leray symbol is self-adjoint for the Hermitian inner product of `ℂ³`:
`⟪ℙₖ a, b⟫ = ⟪a, ℙₖ b⟫` for every frequency `k`. `Euler.Torus.Endpoint.PeriodicLerayL2` uses it to
compute the Fourier coefficients of a projected field. It holds for every orthogonal projection. -/
theorem inner_lerayModeProjection_left_eq_right (k : Fin 3 → ℤ)
    (a b : EuclideanSpace ℂ (Fin 3)) :
    ⟪lerayModeProjection k a, b⟫_ℂ = ⟪a, lerayModeProjection k b⟫_ℂ :=
  (transverseModeSpace k).inner_starProjection_left_eq_right a b

end

end TorusEuler
