/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

The rank-one curl and cross-product orthogonality adapt `CCPoint.Exact.antisymmVec_dyad`
and `CCPoint.Exact.inner_cross3_left` from
`sources/ccpoint-lean/CCPoint/Exact/Algebra3.lean`.
The projection argument adapts `CCPoint.Construction.norm_twoLayerCurl_lower` from
`sources/ccpoint-lean/CCPoint/Lib/R03/PointFrame.lean`.
The signed lower bound follows the frozen paper, §8.2, (8.1)–(8.2).

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/CurlProjection.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# The curl of two rank-one layers, projected on the newest wave vector

A field with the gradient `a ⊗ k` has the curl `k × a`, which is perpendicular to `k`, so the
component of the curl of a stage along its newest wave vector `k'` does not contain the newest wave.
`TorusEuler.norm_twoLayerCurl_ge_of_projection` turns this into a lower bound: if `k' ≠ 0`,
`‖b‖ ≤ B` and `s ≤ (k'/|k'|)·(k × a)`, then `s - B ≤ ‖b + k × a + χ (k' × a')‖` for every real `χ`.
`Euler.Torus.Limit.InductiveVorticityBounds` applies it to a stage at the origin.

## Motivation

At the origin the gradient of a stage is an older gradient plus the rank-one gradients `a ⊗ k` of
the last two waves, and the newest wave is only partly switched on. How can the vorticity be
bounded from below without a lower bound for the newest wave? This module is the vector algebra
of equations (8.1) and (8.2) of the paper (Section 8.2, proof of Proposition 8.2). That
proposition gives the growth of the vorticity at the origin in Theorem 1.1.

## The idea

A field with gradient `a ⊗ k` has the curl `k × a`, which is perpendicular to `k`. So the
component of the whole curl along the newest wave vector `k'` does not contain the newest wave,
whatever its cutoff coefficient is. What remains is the component of the curl `k × a` of the
preceding wave along `k'/|k'|`, plus that of the older curl and of the errors. In its own frame
the preceding wave has `k × a = σ E` with a strength `σ ≥ 0` and a unit axis `E`. If the rescaled
newest wave vector `k'/λ` has a component at least `c` along `E` and a length at most `ℓ`, then
the component of `σ E` along `k'/|k'|` is at least `σ c / ℓ`. The norm of a vector is at least its
component along a unit vector, and this gives the lower bound for the curl.

## Main results

* **definition** `TorusEuler.cross3`: the cross product `k × a` on `EuclideanSpace ℝ (Fin 3)`.
* **lemma** `TorusEuler.coordinateCurl_rankOne`: for all vectors `a` and `k`, the coordinate curl
  of the linear map `v ↦ (k·v) a`, which is the gradient `a ⊗ k`, is `k × a`.
* **lemma** `TorusEuler.inner_normalize_cross3_left`: for all `k` and `a`, the component of
  `k × a` along `k/|k|` is zero. This is the second identity of (8.1).
* **lemma** `TorusEuler.inner_normalize_cross3_ge_of_frame`: let `k' ≠ 0` and `k × a = σ E` with
  `σ ≥ 0`. If for some `λ > 0` and `c ≥ 0` the vector `k'/λ` has `c ≤ (k'/λ)·E` and
  `|k'/λ| ≤ ℓ`, then `σ c / ℓ ≤ (k'/|k'|)·(k × a)`. This is the first inequality of (8.1), with
  `c / ℓ` in the place of the paper's `c L⁻⁸`.
* **lemma** `TorusEuler.inner_normalize_twoLayerCurl`: for all vectors and every real `χ`, the
  component of `b + k × a + χ (k' × a')` along `k'/|k'|` equals that of `b + k × a`.
* **lemma** `TorusEuler.norm_twoLayerCurl_ge_of_projection`: if `k' ≠ 0`, `|b| ≤ B` and
  `s ≤ (k'/|k'|)·(k × a)`, then `s - B ≤ |b + k × a + χ (k' × a')|` for every real `χ`. This is
  the pointwise step from (8.1) to (8.2).

## Relations

The module uses Mathlib only. As the header of this file records, the rank-one curl identity, the
orthogonality `TorusEuler.inner_cross3_left` and the projection argument of
`TorusEuler.norm_twoLayerCurl_ge_of_projection` are adapted from an earlier Lean development, of a
blowup for the Euler equations with a force.

`Euler.Torus.Limit.InductiveVorticityBounds` applies the three lemmas on the stages:
`TorusEuler.preceding_curl_projection_of_scaled_coordinates` uses
`inner_normalize_cross3_ge_of_frame`, and `TorusEuler.norm_curlOfDerivative_ge_of_two_stage_splits`
uses `coordinateCurl_rankOne` and `norm_twoLayerCurl_ge_of_projection`. The product `cross3` and
`coordinateCurl_rankOne` are also used outside this folder, for the moving frame of a wave
(`Euler.Torus.Affine.MovingFrame`), for the curl of a plane wave (`Euler.Torus.Affine.WaveCurl`)
and for the curl completion of the expansion (`Euler.Torus.Hierarchy.ConcreteCompletion`).

## What stays open

These are identities and inequalities for vectors at one point and one time. The frame identity
`k × a = σ E`, the component `c` and the length `ℓ` are hypotheses here.
`Euler.Torus.Limit.InductiveVorticityBounds` supplies them from the moving frame of the preceding
wave and from bounds for the coordinates of the newest wave vector in that frame, and it bounds
`σ` from below. No rate in the frequencies appears in this module.
-/

@[expose] public section

open scoped InnerProductSpace
open NormedSpace (normalize)

namespace TorusEuler

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard oriented cross product on three-dimensional Euclidean space. The comments of
this library write `k × a` for `cross3 k a`. The curl of a field with the rank-one gradient
`a ⊗ k` is `cross3 k a` (`coordinateCurl_rankOne`), so the library writes the curl of every wave,
and the third vector of the moving frame of a wave, with this product. -/
noncomputable def cross3 (k a : ℝ³) : ℝ³ :=
  WithLp.toLp 2 (crossProduct k.ofLp a.ofLp)

/-- The cross product of two continuous fields is continuous: if `u` and `v` are continuous on a
set `S` of a topological space, with values in `ℝ³`, then so is `x ↦ u(x) × v(x)`. The couplings of
a wave and the relay terms of the hierarchy are such products. The proof: each coordinate of the
product is a polynomial in the coordinates of the factors. -/
theorem continuousOn_cross3 {X : Type*} [TopologicalSpace X] {S : Set X} {u v : X → ℝ³}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun x => cross3 (u x) (v x)) S := by
  unfold cross3
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    (continuousOn_pi.mpr ?_)
  have hu' (i : Fin 3) : ContinuousOn (fun t => (u t).ofLp i) S :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hu
  have hv' (i : Fin 3) : ContinuousOn (fun t => (v t).ofLp i) S :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn hv
  intro i
  fin_cases i
  · exact ((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1))
  · exact ((hu' 2).mul (hv' 0)).sub ((hu' 0).mul (hv' 2))
  · exact ((hu' 0).mul (hv' 1)).sub ((hu' 1).mul (hv' 0))

/-- The coordinate curl of the rank-one gradient `a ⊗ k` is `k × a`, for all vectors `a` and `k`.
Here `a ⊗ k` is the linear map `v ↦ (k·v) a`, and the coordinate curl is the vector of the
antisymmetric parts of its matrix, the formula of `curlOfDerivative` in the statement file. The
lemma computes the curl of each wave at the origin
(`norm_curlOfDerivative_ge_of_two_stage_splits`) and the curl of a plane wave. The proof expands
both sides in coordinates. -/
theorem coordinateCurl_rankOne (a k : ℝ³) :
    let D := (innerSL ℝ k).smulRight a
    let D₀ := D (EuclideanSpace.single 0 1)
    let D₁ := D (EuclideanSpace.single 1 1)
    let D₂ := D (EuclideanSpace.single 2 1)
    WithLp.toLp 2 ![D₁ 2 - D₂ 1, D₂ 0 - D₀ 2, D₀ 1 - D₁ 0] = cross3 k a := by
  dsimp only
  simp [cross3, cross_apply, EuclideanSpace.inner_single_right]

/-- The cross product `k × a` is perpendicular to its first factor `k`. -/
@[simp] theorem inner_cross3_left (k a : ℝ³) : ⟪k, cross3 k a⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, cross3,
    WithLp.ofLp_toLp, dotProduct_comm]
  exact dot_self_cross k.ofLp a.ofLp

/-- The newest layer has zero curl component along its normalized wave vector: for all `k` and
`a`, the component of `k × a` along `k/|k|` is zero. This is the second identity of (8.1) of the
paper, and it is the reason why the projected curl of a stage does not contain the newest wave
(`inner_normalize_twoLayerCurl`). The proof: `k/|k|` is a multiple of `k`, and `k × a` is
perpendicular to `k`. -/
@[simp] theorem inner_normalize_cross3_left (k a : ℝ³) :
    ⟪normalize k, cross3 k a⟫_ℝ = 0 := by
  rw [NormedSpace.normalize, real_inner_smul_left, inner_cross3_left, mul_zero]

/-- A lower bound on the newest scaled wave vector's component along the preceding
frame axis gives the signed projection onto the normalized newest direction.

Let `k' ≠ 0` be the newest wave vector, and let the curl of the preceding wave be
`k × a = strength • frameAxis` with `strength ≥ 0`. If, for a scale `carrier > 0`, the vector
`k'/carrier` has a component at least `component ≥ 0` along `frameAxis` and a norm at most
`lengthBound`, then the component of `k × a` along `k'/|k'|` is at least
`strength * (component / lengthBound)`. This is the first inequality of (8.1) of the paper;
`preceding_curl_projection_of_scaled_coordinates` applies it with the frequency of the newest wave
as the scale. The proof: `k'/|k'|` is also the normalization of `k'/carrier`, whose component
along `frameAxis`, divided by its norm, is at least `component / lengthBound`. -/
theorem inner_normalize_cross3_ge_of_frame {k a k' frameAxis : ℝ³}
    {strength carrier component lengthBound : ℝ} (hk' : k' ≠ 0)
    (hframe : cross3 k a = strength • frameAxis) (hstrength : 0 ≤ strength)
    (hcarrier : 0 < carrier) (hcomponent : 0 ≤ component)
    (haxis : component ≤ ⟪carrier⁻¹ • k', frameAxis⟫_ℝ)
    (hlength : ‖carrier⁻¹ • k'‖ ≤ lengthBound) :
    strength * (component / lengthBound) ≤ ⟪normalize k', cross3 k a⟫_ℝ := by
  let scaled := carrier⁻¹ • k'
  have hcarrierInv : 0 < carrier⁻¹ := inv_pos.mpr hcarrier
  have hscaled : 0 < ‖scaled‖ := norm_pos_iff.mpr (smul_ne_zero hcarrierInv.ne' hk')
  have hratio : component / lengthBound ≤ ⟪scaled, frameAxis⟫_ℝ / ‖scaled‖ :=
    (div_le_div_of_nonneg_left hcomponent hscaled hlength).trans
      (div_le_div_of_nonneg_right haxis hscaled.le)
  calc
    strength * (component / lengthBound) ≤
        strength * (⟪scaled, frameAxis⟫_ℝ / ‖scaled‖) :=
      mul_le_mul_of_nonneg_left hratio hstrength
    _ = ⟪normalize k', cross3 k a⟫_ℝ := by
      rw [← NormedSpace.normalize_smul_of_pos hcarrierInv k', hframe]
      change _ = ⟪normalize scaled, strength • frameAxis⟫_ℝ
      simp only [real_inner_smul_right, NormedSpace.normalize, real_inner_smul_left, div_eq_inv_mul]

/-- The projected curl is independent of the newest layer's cutoff coefficient: for all vectors
and every real `cutoff`, the component of `b + k × a + cutoff • (k' × a')` along `k'/|k'|` is the
sum of the components of `b` and of `k × a`. Here `b` stands for the older curl and the errors,
`k × a` for the curl of the preceding wave and `k' × a'` for that of the newest wave. So no lower
bound for the partly switched newest wave is needed in (8.2). The proof is linearity of the inner
product and `inner_normalize_cross3_left`. -/
theorem inner_normalize_twoLayerCurl (b k a k' a' : ℝ³) (cutoff : ℝ) :
    ⟪normalize k', b + cross3 k a + cutoff • cross3 k' a'⟫_ℝ =
      ⟪normalize k', b⟫_ℝ + ⟪normalize k', cross3 k a⟫_ℝ := by
  simp [inner_add_right, real_inner_smul_right]

/-- The full curl norm is bounded below by the signed projection of the preceding
layer minus a norm bound for the older curl and errors.

If `k' ≠ 0`, `‖b‖ ≤ backgroundBound` and `signedLower ≤ (k'/|k'|)·(k × a)`, then
`signedLower - backgroundBound ≤ ‖b + k × a + cutoff • (k' × a')‖` for every real `cutoff`. This
is the pointwise step from (8.1) to (8.2) of the paper;
`norm_curlOfDerivative_ge_of_two_stage_splits` applies it to the gradient of a stage at the
origin. The proof: the norm is at least the component along the unit vector `k'/|k'|`, that
component does not contain the newest wave (`inner_normalize_twoLayerCurl`), and the component
of `b` is at least `-‖b‖`. -/
theorem norm_twoLayerCurl_ge_of_projection {b k a k' a' : ℝ³}
    {backgroundBound signedLower : ℝ} (cutoff : ℝ) (hk' : k' ≠ 0)
    (hb : ‖b‖ ≤ backgroundBound) (hprojection : signedLower ≤ ⟪normalize k', cross3 k a⟫_ℝ) :
    signedLower - backgroundBound ≤ ‖b + cross3 k a + cutoff • cross3 k' a'‖ := by
  have hunit : ‖normalize k'‖ = 1 := NormedSpace.norm_normalize hk'
  have hbackground : -backgroundBound ≤ ⟪normalize k', b⟫_ℝ := by
    have habs := abs_real_inner_le_norm (normalize k') b
    rw [hunit, one_mul] at habs
    exact neg_le_of_abs_le (habs.trans hb)
  calc
    signedLower - backgroundBound = -backgroundBound + signedLower := sub_eq_neg_add _ _
    _ ≤ ⟪normalize k', b⟫_ℝ + ⟪normalize k', cross3 k a⟫_ℝ :=
      add_le_add hbackground hprojection
    _ = ⟪normalize k', b + cross3 k a + cutoff • cross3 k' a'⟫_ℝ :=
      (inner_normalize_twoLayerCurl b k a k' a' cutoff).symm
    _ ≤ ‖b + cross3 k a + cutoff • cross3 k' a'‖ := by
      simpa only [hunit, one_mul] using
        real_inner_le_norm (normalize k') (b + cross3 k a + cutoff • cross3 k' a')

end TorusEuler
