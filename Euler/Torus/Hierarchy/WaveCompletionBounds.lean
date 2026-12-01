/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/WaveCompletionBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.WaveCompletionRelay
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# The norm of a cross product, and the cross product as a bounded linear map

For vectors of `ℝ³`, `‖k × v‖ ≤ ‖k‖ ‖v‖`, since the norm of a cross product is the product of the
norms times a sine. This is `TorusEuler.norm_cross3_le`, and from it `TorusEuler.cross3LeftCLM`, the
map `v ↦ (w ↦ v × w)` as a bounded linear map, has operator norm at most one
(`TorusEuler.norm_cross3LeftCLM_le`). `Euler.Torus.Hierarchy.RelayPotentialCoefficientBounds`
composes a field of wave vectors with this map to bound the derivatives of the coefficients of the
curl potential, and `Euler.Torus.Hierarchy.RelayCoframeCoefficientBounds` uses it for the rows of a
curl.

## Motivation

The curl potential `Q[V] = -∂ₛ⁻¹ (κ × V)/|κ|²` of (3.5) and the integrand of its time derivative
in (5.33) are built from cross products with the wave vector `κ`. How large is such a cross
product? This module holds the one inequality that the bounds at order zero for the potential
and for its time derivative rest on, `|k × v| ≤ |k| |v|`. It is used for the coefficients of
the estimates (5.31) and (5.32) of Lemma 5.5 of the paper (Section 5.5), where it gives the
factor `|κ|⁻¹`, that is `λ⁻¹`, of the divergence correction. Lemma 5.5 is used at every level
of the expansion in each step of the proof of Theorem 1.1. The bounds at higher order
differentiate `κ ↦ κ × ·`, so the module also states the cross product once as a bounded
linear map of its first factor, with norm at most one.

## The idea

The norm of a cross product of two vectors of `ℝ³` is the product of their norms times the sine
of the angle between them, and a sine is at most one. So `w ↦ v × w` has operator norm at most
`|v|`, and the linear map `v ↦ (w ↦ v × w)` has operator norm at most one.

## Main results

* **lemma** `TorusEuler.norm_cross3_le`: for all vectors `k` and `v` of `ℝ³`,
  `‖cross3 k v‖ ≤ ‖k‖ * ‖v‖`.
* **lemma** `TorusEuler.norm_cross3Left_le`: the map `w ↦ v × w` has operator norm at most `‖v‖`.
* **definition** `TorusEuler.cross3LeftCLM`: the bounded linear map `v ↦ (w ↦ v × w)` from `ℝ³` to
  the bounded linear maps of `ℝ³`.
* **lemma** `TorusEuler.norm_cross3LeftCLM_le`: its operator norm is at most one.

## Relations

The product `TorusEuler.cross3` is defined in `Euler.Torus.Limit.CurlProjection`, the map
`TorusEuler.cross3Left` in `Euler.Torus.Phase.WaveCompletion`, and the formula for the norm of a
cross product comes from Mathlib. `norm_cross3Left_le` follows from `norm_cross3_le`, and
`norm_cross3LeftCLM_le` from `norm_cross3Left_le`. The map `cross3LeftCLM` and its bound are
used in `Euler.Torus.Hierarchy.RelayCoframeCoefficientBounds` and
`Euler.Torus.Hierarchy.RelayPotentialCoefficientBounds`, which bound the coefficients of the
linear term left by a divergence correction, in `Euler.Torus.Launch.ActivationPrimaryJetBounds`
and in `Euler.Torus.Terminal.WaveRelayTimeCoefficients`. Each of the first three modules had
its own copy of the map before.

## What stays open

The module contains these bounds at order zero only. The bounds for the potential and for its
time derivative at every order are in `Euler.Torus.Hierarchy.LinearRelayBounds`, and the formula
(5.33) is in `Euler.Torus.Hierarchy.WaveCompletionRelay`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-- The norm of the cross product of two vectors of `ℝ³` is at most the product of their norms.
The bounds for the curl potential, for the integrand of its time derivative and for the rows of
a curl use it to bound the map `v ↦ k × v` by `‖k‖`. The norm of the cross product is the
product of the norms times the sine of the angle, which is at most one. -/
theorem norm_cross3_le (k v : V₃) : ‖cross3 k v‖ ≤ ‖k‖ * ‖v‖ := by
  rw [cross3, InnerProductGeometry.norm_ofLp_crossProduct]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg k) (norm_nonneg v)) (Real.sin_le_one _)

/-- The linear map `w ↦ v × w` of `ℝ³` has operator norm at most `‖v‖`. The bounds for the rows
of a curl use it at one point. It is `norm_cross3_le` read as a bound for an operator norm. -/
theorem norm_cross3Left_le (v : V₃) : ‖cross3Left v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (norm_cross3_le v)

/-- The cross product from the left, `v ↦ (w ↦ v × w)`, as a continuous linear map from vectors
to linear maps of `ℝ³`. The derivative bounds for the curl potential and for the rows of a curl
compose a field of wave vectors with it, since a bounded linear map commutes with
differentiation. It is linear because the cross product is bilinear, and bounded by
`norm_cross3Left_le`. -/
def cross3LeftCLM : V₃ →L[ℝ] (V₃ →L[ℝ] V₃) :=
  LinearMap.mkContinuous
    { toFun := cross3Left
      map_add' := fun v w => by
        ext x : 1
        apply WithLp.ofLp_injective
        simp only [_root_.add_apply, cross3Left_apply, cross3, WithLp.ofLp_add,
          WithLp.ofLp_toLp, map_add, LinearMap.add_apply]
      map_smul' := fun c v => by
        ext x : 1
        apply WithLp.ofLp_injective
        simp only [RingHom.id_apply, _root_.smul_apply, cross3Left_apply, cross3,
          WithLp.ofLp_smul, WithLp.ofLp_toLp, map_smul, LinearMap.smul_apply] }
    1 fun v => (norm_cross3Left_le v).trans_eq (one_mul _).symm

/-- The value of `cross3LeftCLM` at `v` is the cross product with `v` from the left. -/
theorem cross3LeftCLM_apply (v : V₃) : cross3LeftCLM v = cross3Left v := rfl

/-- The map `v ↦ (w ↦ v × w)` has operator norm at most one. A derivative bound for a field of
wave vectors therefore passes to the field of its cross-product maps with the same constant.
The proof is `norm_cross3Left_le` at every `v`. -/
theorem norm_cross3LeftCLM_le : ‖cross3LeftCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [cross3LeftCLM_apply, one_mul]
    exact norm_cross3Left_le v

end

end TorusEuler
