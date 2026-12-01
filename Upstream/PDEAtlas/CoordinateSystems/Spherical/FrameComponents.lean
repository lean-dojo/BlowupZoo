/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.CoordinateSystems.Spherical.AxisymmetricField
public import PDE.CoordinateSystems.Spherical.CompactifiedQuadrant
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Frame components of axisymmetric fields: sections, linearity and pairings

## Motivation

A weak form pairs derivatives of one axisymmetric field with another field. Which lemmas turn
such a Cartesian pairing at a point off the axis into a sum over the radial, polar and azimuthal
components?

## The idea

At a point off the axis the spherical frame is an orthonormal basis. So the frame components of
a vector depend linearly on the vector, the inner product of two vectors is the dot product of
their components, and a linear map applied to a vector with components `a` has the components
`∑ᵢ aᵢ ⟪e_k, L eᵢ⟫`. For a field given by component functions `f r θ` the derivatives along the
coordinate lines are derivatives of the sections `s ↦ f s θ` and `t ↦ f r t`, which are as
regular as `f`.

## Main results

* `contDiffAt_radialSection`, `contDiffAt_polarSection` (all `f`, all orders): the sections of a
  function of `(r, θ)` are as regular as the function.
* `differentiableAt_deriv_of_contDiffAt`, `eventually_differentiableAt_of_contDiffAt` (all `C²`
  functions of one variable): the derivative is differentiable, and the function is
  differentiable near the point.
* `frameCoords_smul`, `frameCoords_sub` (all vectors): frame components are linear.
* `inner_eq_dotProduct_frameCoords` (all vectors, all points): Parseval's identity in frame
  components.
* `frameCoords_axisymmetricField_point`, `frameCoords_fderiv_axisymmetricField_point_self`
  (all axisymmetric fields, points off the axis): the components of the field and of its
  derivative along the position vector, `r ∂_r f`.
* `frameCoords_clm_frameVector` (all continuous linear maps): the components of `L v` from the
  frame matrix of `L` and the components of `v`.

## Relations

`contDiffAt_radialSection`, `contDiffAt_polarSection`, `differentiableAt_deriv_of_contDiffAt`,
`eventually_differentiableAt_of_contDiffAt` and `deriv_apply_of_differentiableAt` are private
lemmas of `PDE.CoordinateSystems.Spherical.AxisymmetricField`, repeated here with the same proofs
so that other modules can use them. `frameCoords_smul` and `frameCoords_sub` complete
`frameCoords_add`. `inner_eq_dotProduct_frameCoords` is `inner_eq_sum_frame`
(`CompactifiedQuadrant`) in the notation of `frameCoords`. The paper files
`NavierStokes.Nonuniqueness.Exact.Construction.AppendixD` and `WeakForms` use all of them.

## What stays open

When this module moves to PDEAtlas the five repeated lemmas should replace the private ones in
`AxisymmetricField`.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open scoped RealInnerProductSpace Topology
open Set

/-! ### Sections of a function of the radius and the polar angle -/

section Sections

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The radial section `s ↦ f s θ` of a function of `(r, θ)` is as regular at `r` as the
function is at `(r, θ)`. -/
theorem contDiffAt_radialSection {n : WithTop ℕ∞} {f : ℝ → ℝ → G} {r θ : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (r, θ)) : ContDiffAt ℝ n (fun s ↦ f s θ) r := by
  have h := hf.comp r (contDiffAt_id.prodMk contDiffAt_const)
  exact h

/-- The polar section `t ↦ f r t` of a function of `(r, θ)` is as regular at `θ` as the
function is at `(r, θ)`. -/
theorem contDiffAt_polarSection {n : WithTop ℕ∞} {f : ℝ → ℝ → G} {r θ : ℝ}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (r, θ)) : ContDiffAt ℝ n (fun t ↦ f r t) θ := by
  have h := hf.comp θ (contDiffAt_const.prodMk contDiffAt_id)
  exact h

/-- A function of one variable that is `C²` at `a` is differentiable at every point near
`a`. -/
theorem eventually_differentiableAt_of_contDiffAt {g : ℝ → G} {a : ℝ}
    (hg : ContDiffAt ℝ 2 g a) : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ g t :=
  (hg.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

/-- The derivative of a function of one variable that is `C²` at `a` is differentiable at
`a`. -/
theorem differentiableAt_deriv_of_contDiffAt {g : ℝ → G} {a : ℝ}
    (hg : ContDiffAt ℝ 2 g a) : DifferentiableAt ℝ (deriv g) a := by
  have h := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const (1 : ℝ))
  exact h

end Sections

variable {f : ℝ → ℝ → Fin 3 → ℝ} {r θ φ : ℝ}

/-- A component of the derivative of a differentiable curve of component vectors is the
derivative of that component. -/
theorem deriv_apply_of_differentiableAt {c : ℝ → Fin 3 → ℝ} {a : ℝ}
    (hc : DifferentiableAt ℝ c a) (k : Fin 3) : deriv c a k = deriv (fun s ↦ c s k) a := by
  rw [deriv_pi fun i ↦ differentiableAt_pi.mp hc i]

/-- Each component of the radial section of a `C¹` component function is differentiable. -/
theorem differentiableAt_radialSection_apply
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (r, θ)) (k : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ f s θ k) r :=
  differentiableAt_pi.mp ((contDiffAt_radialSection hf).differentiableAt (by norm_num)) k

/-- Each component of the polar section of a `C¹` component function is differentiable. -/
theorem differentiableAt_polarSection_apply
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (r, θ)) (k : Fin 3) :
    DifferentiableAt ℝ (fun t ↦ f r t k) θ :=
  differentiableAt_pi.mp ((contDiffAt_polarSection hf).differentiableAt (by norm_num)) k

/-! ### Linearity of the frame components and Parseval's identity -/

/-- Frame components commute with multiplication by a scalar. -/
theorem frameCoords_smul (x : ℝ^3) (c : ℝ) (v : ℝ^3) :
    frameCoords x (c • v) = c • frameCoords x v := by
  funext k
  simp only [frameCoords, Pi.smul_apply, smul_eq_mul, real_inner_smul_right]

/-- Frame components of a difference. -/
theorem frameCoords_sub (x v w : ℝ^3) :
    frameCoords x (v - w) = frameCoords x v - frameCoords x w := by
  funext k
  simp only [frameCoords, Pi.sub_apply, inner_sub_right]

/-- **Parseval's identity in frame components.** The inner product of two vectors is the dot
product of their components in the spherical frame at the angles of any point `x`. This is
`inner_eq_sum_frame` written with `frameCoords`. -/
theorem inner_eq_dotProduct_frameCoords (x v w : ℝ^3) :
    ⟪v, w⟫ = frameCoords x v ⬝ᵥ frameCoords x w := by
  simp only [dotProduct, frameCoords]
  exact inner_eq_sum_frame (polarAngle x) (azimuthalAngle x) v w

/-- The frame component `k` of `L v`, for a continuous linear map `L` and a vector `v` with
frame components `a`, is `∑ᵢ aᵢ ⟪e_k, L eᵢ⟫`. -/
theorem inner_frame_clm_frameVector (L : ℝ^3 →L[ℝ] ℝ^3) (θ φ : ℝ) (a : Fin 3 → ℝ) (k : Fin 3) :
    ⟪frame θ φ k, L (frameVector θ φ a)⟫ = ∑ i, a i * ⟪frame θ φ k, L (frame θ φ i)⟫ := by
  rw [frameVector, Fintype.linearCombination_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_right]

/-- The frame components of `L v` at a spherical point off the axis, from the frame matrix of
`L` and the components `a` of `v`. With `L` the derivative of a field `B` and `a` the components
of a field `A` this is the transport term `(A·∇)B`. -/
theorem frameCoords_clm_frameVector (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ)
    (L : ℝ^3 →L[ℝ] ℝ^3) (a : Fin 3 → ℝ) :
    frameCoords (point r θ φ) (L (frameVector θ φ a)) =
      fun k ↦ ∑ i, a i * ⟪frame θ φ k, L (frame θ φ i)⟫ := by
  rw [frameCoords_point hr hθ]
  funext k
  exact inner_frame_clm_frameVector L θ φ a k

/-! ### Components of an axisymmetric field and of its radial derivative -/

/-- At a spherical point off the axis the frame components of `axisymmetricField f` are
`f r θ`. -/
theorem frameCoords_axisymmetricField_point (f : ℝ → ℝ → Fin 3 → ℝ) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) :
    frameCoords (point r θ φ) (axisymmetricField f (point r θ φ)) = f r θ := by
  rw [axisymmetricField_point f hr hθ φ, frameCoords_point_frameVector hr hθ]

/-- The derivative of an axisymmetric field along the position vector has the frame components
`r ∂_r f_k`. This is `fderiv_axisymmetricField_point_self` in components. -/
theorem frameCoords_fderiv_axisymmetricField_point_self (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi)
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (r, θ)) :
    frameCoords (point r θ φ)
        (fderiv ℝ (axisymmetricField f) (point r θ φ) (point r θ φ)) =
      fun k ↦ r * deriv (fun s ↦ f s θ k) r := by
  have hrad := (contDiffAt_radialSection hf).differentiableAt (by norm_num)
  rw [fderiv_axisymmetricField_point_self hr hθ hf, frameCoords_point_frameVector hr hθ]
  funext k
  rw [Pi.smul_apply, smul_eq_mul, deriv_apply_of_differentiableAt hrad k]

end PDE.CoordinateSystems.Spherical
