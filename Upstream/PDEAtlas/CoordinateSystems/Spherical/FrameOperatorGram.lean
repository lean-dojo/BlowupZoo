/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.FrameOperator

/-!
# The pairing of the images of two fields under operator fields given in the spherical frame

## Motivation

Two matrix fields on `ℝ³` are stored by their entries in the frame `(e_r, e_θ, e_φ)` as functions
of the radius and the polar angle. What is the integral over a ball of the pairing `⟪K u, K' v⟫`
of the images of two axisymmetric vector fields, in the two variables `(r, θ)`?

## The idea

At a meridian point off the axis the operator of a frame matrix `S` acts on frame coefficients
as the matrix: `K (∑ⱼ dⱼ eⱼ) = ∑ᵢ (∑ⱼ Sᵢⱼ dⱼ) eᵢ`. The frame is orthonormal, so the pairing of two
images is the sum over `i` of the products of the two rows. Off the axis both operators commute
with the rotations about the axis, and on the axis a rotation moves nothing, so the pairing of
the images of two equivariant fields is invariant. Its integral over a ball is then `2π` times
the integral over the meridian half-disc.

## Main results

All of them hold for all matrix functions `S`, `T` of `(r, θ)` (scope: all).

* `frameOperator_point_frame`: the action on frame coefficients at a meridian point.
* `inner_frameOperator_frameOperator_point`: the pairing of two images at a meridian point.
* `isInvariantUnderAxisRotation_inner_frameOperator_frameOperator`: the pairing of the images of
  two equivariant fields is invariant.
* `integral_ball_inner_frameOperator_frameOperator_eq_frame`:
  `∫_{B(0,R)} ⟪K u, K' v⟫ = 2π ∫₀ᴿ r² ∫₀^π (∑ᵢ (∑ⱼ Sᵢⱼ cⱼ) (∑ₖ Tᵢₖ dₖ)) sin θ dθ dr`.

## Relations

`frameOperator`, `frameOperator_axialRotation` are those of
`Upstream/PDEAtlas/CoordinateSystems/Spherical/FrameOperator.lean`; `inner_sum_frame` and
`setIntegral_ball_eq_intervalIntegral` are those of
`PDE.CoordinateSystems.Spherical.FrameIntegration`. These statements are the general forms of
`cartesianOperator_point_frame`, `inner_cartesianOperator_cartesianOperator_point` and
`integral_ball_inner_cartesianOperator_cartesianOperator_eq_frame` of the nonuniqueness proof
(`NavierStokes/Nonuniqueness/Ball/ModeIntegrals.lean`), which are the case `S = T` of one
coefficient structure; the link proved in Lean is the `example` for
`integral_ball_gram_combination_eq` in BlowupZoo's `Forcing/GramIntegral.lean`.
`inner_frameOperator_point` is `frameOperator_point_frame` paired with a
third vector. `Expansion.integral_ball_inner_operator_operator_eq_radial` of BlowupZoo
(namespace `NavierStokes.Nonuniqueness.Exact`) uses the last statement for the Gram matrix of
the fields `Q ψ`.

## What stays open

The integrability of the pairing is a hypothesis; it is proved for the operator of an expansion
(`Expansion.integrableOn_inner_operator_operator` of BlowupZoo), and the general statement for
bounded measurable operator fields is not written.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Section 4.5.1, p. 43.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open scoped RealInnerProductSpace Matrix

namespace PDE.CoordinateSystems.Spherical

open PDE.CoordinateSystems

variable (S T : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)

/-- **The action at a meridian point.** For `r > 0` and `0 < θ < π`, the operator of a frame
matrix sends the vector with frame coefficients `d` to the vector with frame coefficients
`S(r, θ) d`. -/
theorem frameOperator_point_frame {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π) (d : Fin 3 → ℝ) :
    frameOperator S (point r θ 0) (∑ j, d j • frame θ 0 j) =
      ∑ i, (∑ j, S r θ i j * d j) • frame θ 0 i := by
  have hframe := frame_polarAngle_azimuthalAngle_point hr hθ 0
  have hv (j : Fin 3) : ⟪frame θ 0 j, ∑ k, d k • frame θ 0 k⟫ = d j := by
    rw [(orthonormal_frame θ 0).inner_right_fintype]
  rw [frameOperator, matrixInFrame_eq_sum_rankOne, hframe, norm_point hr,
    polarAngle_point hr (Ioo_subset_Icc_self hθ)]
  simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply, hv, Finset.sum_smul,
    smul_smul]

/-- **The pairing of two images at a meridian point.** For `r > 0` and `0 < θ < π`, the pairing
of the images of two vectors with frame coefficients `c`, `d` under the operators of two frame
matrices is `∑ᵢ (∑ⱼ Sᵢⱼ cⱼ) (∑ₖ Tᵢₖ dₖ)`. -/
theorem inner_frameOperator_frameOperator_point {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 π)
    (c d : Fin 3 → ℝ) :
    ⟪frameOperator S (point r θ 0) (∑ j, c j • frame θ 0 j),
        frameOperator T (point r θ 0) (∑ k, d k • frame θ 0 k)⟫ =
      ∑ i, (∑ j, S r θ i j * c j) * (∑ k, T r θ i k * d k) := by
  rw [frameOperator_point_frame S hr hθ, frameOperator_point_frame T hr hθ, inner_sum_frame]

/-- The pairing of the images of two equivariant fields under the operator fields of two frame
matrices is invariant under the rotations about the axis. -/
theorem isInvariantUnderAxisRotation_inner_frameOperator_frameOperator {u v : ℝ^3 → ℝ^3}
    (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v) :
    IsInvariantUnderAxisRotation fun x ↦ ⟪frameOperator S x (u x), frameOperator T x (v x)⟫ := by
  intro φ x
  by_cases hx : x ∈ symmetryAxis
  · have hfix : axisRotation φ x = x := by
      obtain ⟨h0, h1⟩ := (mem_symmetryAxis_iff x).mp hx
      ext i
      fin_cases i <;> simp [h0, h1]
    simp only [hfix]
  · have hS (w : ℝ^3) := frameOperator_axialRotation S φ hx (axisRotation φ w)
    have hT (w : ℝ^3) := frameOperator_axialRotation T φ hx (axisRotation φ w)
    have hinv (w : ℝ^3) : (axialRotation φ).symm (axisRotation φ w) = w := by
      rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
    simp only [coe_axialRotation, hinv] at hS hT
    simp only [hu φ x, hv φ x, hS, hT, inner_axisRotation_axisRotation]

/-- **The ball integral of the pairing of two images in the meridian variables.** Let `u`, `v`
be equivariant under the rotations about the axis, with frame coefficients `c`, `d` on the
meridian half-disc, and let the pairing of their images be integrable on the ball. Then

`∫_{B(0,R)} ⟪K u, K' v⟫ = 2π ∫₀ᴿ r² ∫₀^π (∑ᵢ (∑ⱼ Sᵢⱼ cⱼ) (∑ₖ Tᵢₖ dₖ)) sin θ dθ dr`

for the operator fields `K`, `K'` of the frame matrices `S`, `T`. -/
theorem integral_ball_inner_frameOperator_frameOperator_eq_frame {u v : ℝ^3 → ℝ^3} {R : ℝ}
    (hR : 0 ≤ R) (hu : IsEquivariantUnderAxisRotation u) (hv : IsEquivariantUnderAxisRotation v)
    (hint : IntegrableOn (fun x ↦ ⟪frameOperator S x (u x), frameOperator T x (v x)⟫)
      (ball 0 R)) (c d : ℝ → ℝ → Fin 3 → ℝ)
    (hc : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, u (point r θ 0) = ∑ i, c r θ i • frame θ 0 i)
    (hd : ∀ r ∈ Ioo 0 R, ∀ θ ∈ Ioo 0 π, v (point r θ 0) = ∑ i, d r θ i • frame θ 0 i) :
    ∫ x in ball (0 : ℝ^3) R, ⟪frameOperator S x (u x), frameOperator T x (v x)⟫ =
      2 * π * ∫ r in (0 : ℝ)..R, r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∑ i, (∑ j, S r θ i j * c r θ j) * (∑ k, T r θ i k * d r θ k)) * sin θ :=
  setIntegral_ball_eq_intervalIntegral hR
    (isInvariantUnderAxisRotation_inner_frameOperator_frameOperator S T hu hv) hint _
    fun r hr ↦ by
      congr 1
      refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
      rw [hc r hr θ hθ, hd r hr θ hθ, inner_frameOperator_frameOperator_point S T hr.1 hθ]

end PDE.CoordinateSystems.Spherical
