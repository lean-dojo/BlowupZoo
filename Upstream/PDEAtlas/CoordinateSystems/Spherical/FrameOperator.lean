/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.FrameIntegration
public import PDE.CoordinateSystems.Spherical.Symmetry

/-!
# Operator fields given by a matrix in the spherical frame

## Motivation

A matrix field on `ℝ³` is often stored by its entries in the frame `(e_r, e_θ, e_φ)` as
functions of the radius and the polar angle only. What is its pairing with two axisymmetric
vector fields over a ball, in the two variables `(r, θ)`?

## The idea

The frame turns with the azimuthal angle, so the Cartesian operator of such a field commutes
with the rotations about the axis: `K(R x) = R K(x) R⁻¹` off the axis. The pairing
`⟪u, K v⟫` of two equivariant fields is then invariant, and its integral over a ball is `2π`
times the integral over the meridian half-disc. At a meridian point the pairing of two vectors
with frame coefficients `c`, `d` is `∑ᵢⱼ cᵢ Sᵢⱼ(r, θ) dⱼ`.

## Main results

All of them hold for every matrix function `S` of `(r, θ)` (scope: all).

* `frameOperator`: the operator field with matrix `S(|x|, θ(x))` in the frame at `x`.
* `frameOperator_axialRotation`: equivariance under the rotations about the axis.
* `inner_frameOperator_point`: the pairing at a meridian point in frame coefficients.
* `isInvariantUnderAxisRotation_inner_frameOperator`: the pairing of two equivariant fields is
  invariant.
* `integral_ball_inner_frameOperator_eq_frame`:
  `∫_{B(0,R)} ⟪u, K v⟫ = 2π ∫₀ᴿ r² ∫₀^π (∑ᵢⱼ cᵢ Sᵢⱼ dⱼ) sin θ dθ dr`.

## Relations

`matrixInFrame`, `matrixInFrame_conj` and `frame_azimuthalAngle_axialRotation` are those of
`PDE.CoordinateSystems.Spherical`, and the reduction of the ball integral is
`setIntegral_ball_eq_intervalIntegral`. These statements are the general forms of
`CompensationCoefficients.cartesianOperator_axialRotation`, `inner_cartesianOperator_point` and
`integral_ball_inner_cartesianOperator_eq_frame` of the nonuniqueness proof, which are the case
of one coefficient structure. `integral_ball_inner_eq_frame` is the case of the identity
matrix.

## What stays open

The integrability of the pairing is a hypothesis; it holds for a bounded measurable field and
continuous `u`, `v`.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, (6.6), p. 63.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace Matrix

namespace PDE.CoordinateSystems.Spherical

open PDE.CoordinateSystems

/-- The operator field on `ℝ³` whose matrix in the spherical frame `(e_r, e_θ, e_φ)` at `x` is
`S` at the radius and the polar angle of `x`. -/
def frameOperator (S : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  matrixInFrame (polarAngle x) (azimuthalAngle x) (S ‖x‖ (polarAngle x))

variable (S : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)

/-- **Equivariance.** Off the axis the operator field of a frame matrix commutes with the
rotations about the axis: `K(R x) = R K(x) R⁻¹`. -/
theorem frameOperator_axialRotation (α : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) (v : ℝ^3) :
    frameOperator S (axialRotation α x) v =
      axialRotation α (frameOperator S x ((axialRotation α).symm v)) := by
  have h := matrixInFrame_conj (axialRotation α) (fun _ ↦ 1)
    (fun k ↦ by rw [one_smul]; exact frame_azimuthalAngle_axialRotation (polarAngle x) α hx k)
    (A := S ‖x‖ (polarAngle x)) (fun i j ↦ by ring) v
  have hp : polarAngle (axialRotation α x) = polarAngle x := by
    rw [axialRotation_apply, polarAngle_axisRotation]
  rw [frameOperator, hp, LinearIsometryEquiv.norm_map, h]
  rfl

/-- **The pairing at a meridian point.** For `r > 0` and `0 < θ < π`, the pairing of two
vectors with frame coefficients `c`, `d` through the operator is `∑ᵢⱼ cᵢ Sᵢⱼ(r, θ) dⱼ`. -/
theorem inner_frameOperator_point {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (c d : Fin 3 → ℝ) :
    ⟪∑ i, c i • frame θ 0 i, frameOperator S (point r θ 0) (∑ j, d j • frame θ 0 j)⟫ =
      ∑ i, ∑ j, c i * S r θ i j * d j := by
  have hframe := frame_polarAngle_azimuthalAngle_point hr hθ 0
  rw [frameOperator, matrixInFrame_eq_sum_rankOne, hframe, norm_point hr,
    polarAngle_point hr (Ioo_subset_Icc_self hθ)]
  have hv (j : Fin 3) : ⟪frame θ 0 j, ∑ k, d k • frame θ 0 k⟫ = d j := by
    rw [(orthonormal_frame θ 0).inner_right_fintype]
  have hc (i : Fin 3) : ⟪∑ k, c k • frame θ 0 k, frame θ 0 i⟫ = c i := by
    rw [(orthonormal_frame θ 0).inner_left_fintype]
    simp
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
  simp only [hv]
  simp only [inner_sum, inner_smul_right, hc]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The pairing of two equivariant fields through the operator field of a frame matrix is
invariant under the rotations about the axis. -/
theorem isInvariantUnderAxisRotation_inner_frameOperator {u v : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v) :
    IsInvariantUnderAxisRotation fun x ↦ ⟪u x, frameOperator S x (v x)⟫ := by
  intro φ x
  by_cases hx : x ∈ symmetryAxis
  · have hfix : axisRotation φ x = x := by
      obtain ⟨h0, h1⟩ := (mem_symmetryAxis_iff x).mp hx
      ext i
      fin_cases i <;> simp [h0, h1]
    simp only [hfix]
  · have h := frameOperator_axialRotation S φ hx (axisRotation φ (v x))
    rw [coe_axialRotation] at h
    have hinv : (axialRotation φ).symm (axisRotation φ (v x)) = v x := by
      rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
    simp only [hu φ x, hv φ x, h, hinv, inner_axisRotation_axisRotation]

/-- **The ball integral in the meridian variables.** Let `u`, `v` be equivariant under the
rotations about the axis, with frame coefficients `c`, `d` on the meridian half-disc, and let
the pairing be integrable on the ball. Then

`∫_{B(0,R)} ⟪u, K v⟫ = 2π ∫₀ᴿ r² ∫₀^π (∑ᵢⱼ cᵢ(r, θ) Sᵢⱼ(r, θ) dⱼ(r, θ)) sin θ dθ dr`. -/
theorem integral_ball_inner_frameOperator_eq_frame {u v : ℝ^3 → ℝ^3} {R : ℝ} (hR : 0 ≤ R)
    (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v)
    (hint : IntegrableOn (fun x ↦ ⟪u x, frameOperator S x (v x)⟫) (ball 0 R))
    (c d : ℝ → ℝ → Fin 3 → ℝ)
    (hc : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, u (point r θ 0) = ∑ i, c r θ i • frame θ 0 i)
    (hd : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, v (point r θ 0) = ∑ i, d r θ i • frame θ 0 i) :
    ∫ x in ball (0 : ℝ^3) R, ⟪u x, frameOperator S x (v x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, ∑ j, c r θ i * S r θ i j * d r θ j) * sin θ :=
  setIntegral_ball_eq_intervalIntegral hR
    (isInvariantUnderAxisRotation_inner_frameOperator S hu hv) hint _ fun r hr ↦ by
      congr 1
      refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
      rw [hc r hr θ hθ, hd r hr θ hθ, inner_frameOperator_point S hr.1 hθ]

end PDE.CoordinateSystems.Spherical
