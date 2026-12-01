/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableField
public import PDE.CoordinateSystems.Spherical.Axisymmetric
public import PDE.CoordinateSystems.Spherical.Calculus
public import PDE.CoordinateSystems.Spherical.Inverse
public import PDE.CoordinateSystems.Spherical.Symmetry

/-!
# A field known through tables at a point of given radius, and under the rotations

## Motivation

`IsTableField κ e₀ eπ F p` states the frame components of a field `F` at the radius `κ tan β`
for `β ∈ (0, π/2)`. A quadrature rule in the radius needs them at a radius `r > 0`, and it needs
to know that the pairing of two such fields is invariant under the rotations about the axis.
Which function of `r` is `r` times a frame component, and does `F` commute with the rotations?

## The idea

At the radius `r > 0` the angle is `β = arctan (r / κ)`, and `κ tan β = r`. So the frame
component `k` at the point of radius `r`, polar angle `θ` and any azimuth is
`cos² β / sin β · p_k(β, θ)`, which is singular at `r = 0` if the table does not vanish at
`β = 0`. Since `r cos² β / sin β = κ cos β`, the product of `r` and the component is
`κ cos β · p_k(β, θ)`, a function that is smooth in `r` on the whole line.

The frame components do not depend on the azimuth, and a rotation about the axis by `α` maps
the frame at the azimuth `φ` to the frame at `φ + α`. Two vectors with the same components in
one frame are equal, so off the axis `F` commutes with the rotations.

## Main results

* `mul_cos_sq_div_sin_arctan` (scope: all `κ > 0`, `r > 0`): `r cos² β / sin β = κ cos β` at
  `β = arctan (r / κ)`.
* `inner_frame_point_of_frame_eq`, `mul_inner_frame_point_of_frame_eq` (all fields `F`, all
  functions `T` and all scales `κ > 0` with the frame equation
  `sin β / cos² β · ⟪e_k, F (κ tan β, θ, φ)⟫ = T k β θ`; all `r > 0`, `0 < θ < π`, all
  azimuths): the frame components at the radius `r`, and `r` times them.
* `apply_axisRotation_of_inner_frame` (all fields whose frame components off the axis do not
  depend on the azimuth, all points off the axis) and `apply_axisRotation_of_frame_eq` (all
  fields with the frame equation at a scale `κ > 0`): the field commutes with the rotations
  about the axis.
* `IsTableField.inner_frame_point`, `IsTableField.mul_inner_frame_point`,
  `IsTableField.apply_axisRotation` (all fields known through tables at a scale `κ > 0`): the
  three statements for a field known through tables, each the case of the frame equation of
  the tables.
* `isTableField_zero` (all scales, parity patterns and degrees): the zero field is known
  through the zero tables.

## Relations

Uses `IsTableField` (`TableField.lean`, staged), PDEAtlas's `ext_frame`, `frame_add_azimuth`,
`axisRotation_point`, `point_norm_polarAngle_azimuthalAngle`, `polarAngle_mem_Ioo`,
`inner_axisRotation_axisRotation` and `TrigPoly2.parityAtθ_zero_table`. PDEAtlas's
`inner_frame_compactifiedFrameField` is the frame equation of the field
`compactifiedFrameField κ T`, and `eqOn_axisymmetricField` says that a field as in
`apply_axisRotation_of_inner_frame` is `axisymmetricField g` off the axis. In BlowupZoo,
`FiniteRank.mul_cos_sq_div_sin`
(`NavierStokes/Nonuniqueness/Exact/InverseResidual/BallRadialFunction.lean`) is the case of the
scale `22` of `mul_cos_sq_div_sin_arctan`, and `FiniteRank.inner_frame_tableField_point` (the
same file) is the case of `inner_frame_point_of_frame_eq` for the field `tableField 22 p` of a
table `p`, whose frame equation is `inner_frame_compactifiedFrameField`.
`axisymmetricField_axisRotation`
(`NavierStokes/Nonuniqueness/Profile/FiniteRank/IntermediateBallEnergy.lean`) and
`FiniteRank.tableField_axisRotation` (`BallRadial.lean`) are cases of
`apply_axisRotation_of_inner_frame`, by `axisymmetricField_point`. This module does not import
BlowupZoo; the links to `FiniteRank.inner_frame_tableField_point` and
`FiniteRank.tableField_axisRotation` are two examples at the end of
`NavierStokes/Nonuniqueness/Exact/OddBall/RadialFunction.lean`, whose radial function of a pair
of fields "table plus modes" uses the three statements about `IsTableField`.

## What stays open

Nothing is said about the axis and the origin: `IsTableField` states the components off the
axis only, and the field may be unbounded near the origin.
-/

@[expose] public noncomputable section

namespace PDE.CoordinateSystems.Spherical

open MeasureTheory Set Real PDE.Analysis PDE.Analysis.TrigPoly2
open scoped RealInnerProductSpace

/-- For `κ > 0`, `r > 0` and `β = arctan (r / κ)`: `r cos² β / sin β = κ cos β`, because
`sin β = (r / κ) cos β`. -/
theorem mul_cos_sq_div_sin_arctan {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    r * (cos (arctan (r / κ)) ^ 2 / sin (arctan (r / κ))) = κ * cos (arctan (r / κ)) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = arctan (r / κ) := ⟨_, rfl⟩
  have htan : tan β = r / κ := by rw [hβ, tan_arctan]
  have hc : cos β ≠ 0 := by
    rw [hβ]
    exact (cos_arctan_pos _).ne'
  have hs : sin β = r / κ * cos β := by
    rw [← htan, tan_eq_sin_div_cos, div_mul_cancel₀ _ hc]
  have hden : r / κ * cos β ≠ 0 := mul_ne_zero (div_ne_zero hr.ne' hκ.ne') hc
  have hκr : κ * (r / κ) = r := mul_div_cancel₀ r hκ.ne'
  rw [← hβ, hs, ← mul_div_assoc, div_eq_iff hden]
  linear_combination (-(cos β ^ 2)) * hκr

/-- **The frame components at a point of radius `r` of a field given by a frame equation.** Let
`κ > 0` and let `F` satisfy `sin β / cos² β · ⟪e_k, F (point (κ tan β) θ φ)⟫ = T k β θ` for
`β ∈ (0, π/2)`, `θ ∈ (0, π)` and every azimuth. Then for `r > 0`, `0 < θ < π` and every azimuth
`φ`, component `k` of `F` at `point r θ φ` is `cos² β / sin β · T k β θ` at
`β = arctan (r / κ)`, because `κ tan β = r`. -/
theorem inner_frame_point_of_frame_eq {κ : ℝ} (hκ : 0 < κ) {F : ℝ^3 → ℝ^3}
    {T : Fin 3 → ℝ → ℝ → ℝ}
    (hT : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) π, ∀ (φ : ℝ) (k : Fin 3),
      sin β / cos β ^ 2 * ⟪frame θ φ k, F (point (κ * tan β) θ φ)⟫ = T k β θ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) (k : Fin 3) :
    ⟪frame θ φ k, F (point r θ φ)⟫ =
      cos (arctan (r / κ)) ^ 2 / sin (arctan (r / κ)) * T k (arctan (r / κ)) θ := by
  have hβ : arctan (r / κ) ∈ Ioo (0 : ℝ) (π / 2) :=
    ⟨arctan_pos.mpr (div_pos hr hκ), arctan_lt_pi_div_two _⟩
  have hsin : sin (arctan (r / κ)) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hβ.1 (hβ.2.trans (by linarith [pi_pos]))).ne'
  have hcos : cos (arctan (r / κ)) ≠ 0 := (cos_arctan_pos _).ne'
  have h := hT _ hβ θ hθ φ k
  rw [tan_arctan, mul_div_cancel₀ _ hκ.ne'] at h
  rw [← h]
  field_simp

/-- **`r` times a frame component of a field given by a frame equation.** Under the hypotheses
of `inner_frame_point_of_frame_eq`, `r` times component `k` of `F` at `point r θ φ` is
`κ cos β · T k β θ` at `β = arctan (r / κ)`. The component itself is `cos² β / sin β · T k β θ`
and need not be bounded as `r → 0`. -/
theorem mul_inner_frame_point_of_frame_eq {κ : ℝ} (hκ : 0 < κ) {F : ℝ^3 → ℝ^3}
    {T : Fin 3 → ℝ → ℝ → ℝ}
    (hT : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) π, ∀ (φ : ℝ) (k : Fin 3),
      sin β / cos β ^ 2 * ⟪frame θ φ k, F (point (κ * tan β) θ φ)⟫ = T k β θ)
    {r : ℝ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) (k : Fin 3) :
    r * ⟪frame θ φ k, F (point r θ φ)⟫ =
      κ * cos (arctan (r / κ)) * T k (arctan (r / κ)) θ := by
  rw [inner_frame_point_of_frame_eq hκ hT hr hθ φ k, ← mul_assoc,
    mul_cos_sq_div_sin_arctan hκ hr]

/-- **A field whose frame components off the axis do not depend on the azimuth commutes with
the rotations about the axis.** If component `k` of `F` at `point r θ φ` is `g r θ k` for all
`r > 0`, `0 < θ < π` and every azimuth `φ`, then `F (R x) = R (F x)` for the rotation `R` by
any angle `α` and every `x` off the axis: `R` maps the frame at the azimuth `φ` to the frame
at `φ + α`, and two vectors with the same components in one frame are equal. -/
theorem apply_axisRotation_of_inner_frame {F : ℝ^3 → ℝ^3} {g : ℝ → ℝ → Fin 3 → ℝ}
    (hg : ∀ r θ : ℝ, 0 < r → θ ∈ Ioo (0 : ℝ) π → ∀ (φ : ℝ) (k : Fin 3),
      ⟪frame θ φ k, F (point r θ φ)⟫ = g r θ k)
    (α : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) : F (axisRotation α x) = axisRotation α (F x) := by
  have hx0 := ne_zero_of_notMem_symmetryAxis hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hθ := polarAngle_mem_Ioo hx
  have hpt := point_norm_polarAngle_azimuthalAngle hx0
  have hrot : axisRotation α x = point ‖x‖ (polarAngle x) (α + azimuthalAngle x) := by
    conv_lhs => rw [← point_norm_polarAngle_azimuthalAngle hx0]
    rw [← axisRotation_point ‖x‖ (polarAngle x) (azimuthalAngle x),
      ← axisRotation_point ‖x‖ (polarAngle x) (α + azimuthalAngle x), axisRotation_add]
  refine ext_frame (θ := polarAngle x) (φ := α + azimuthalAngle x) fun k ↦ ?_
  have h1 := hg ‖x‖ (polarAngle x) hr hθ (α + azimuthalAngle x) k
  have h2 := hg ‖x‖ (polarAngle x) hr hθ (azimuthalAngle x) k
  rw [hpt] at h2
  have h3 : ⟪frame (polarAngle x) (α + azimuthalAngle x) k, axisRotation α (F x)⟫ =
      ⟪frame (polarAngle x) (azimuthalAngle x) k, F x⟫ := by
    rw [add_comm α (azimuthalAngle x), frame_add_azimuth, axialRotation_apply,
      inner_axisRotation_axisRotation]
  rw [hrot, h1, h3, h2]

/-- **Off the axis a field given by a frame equation commutes with the rotations about the
axis**, for every scale `κ > 0`: by `inner_frame_point_of_frame_eq` its frame components do not
depend on the azimuth. -/
theorem apply_axisRotation_of_frame_eq {κ : ℝ} (hκ : 0 < κ) {F : ℝ^3 → ℝ^3}
    {T : Fin 3 → ℝ → ℝ → ℝ}
    (hT : ∀ β ∈ Ioo (0 : ℝ) (π / 2), ∀ θ ∈ Ioo (0 : ℝ) π, ∀ (φ : ℝ) (k : Fin 3),
      sin β / cos β ^ 2 * ⟪frame θ φ k, F (point (κ * tan β) θ φ)⟫ = T k β θ)
    (α : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) : F (axisRotation α x) = axisRotation α (F x) :=
  apply_axisRotation_of_inner_frame
    (g := fun r θ k ↦
      cos (arctan (r / κ)) ^ 2 / sin (arctan (r / κ)) * T k (arctan (r / κ)) θ)
    (fun _ _ hr hθ φ k ↦ inner_frame_point_of_frame_eq hκ hT hr hθ φ k) α hx

namespace IsTableField

variable {κ : ℝ} {e₀ eπ : Fin 3 → Bool} {F : ℝ^3 → ℝ^3} {Mβ Mθ : ℕ}
  {p : Fin 3 → TrigPoly2 Mβ Mθ ℝ}

/-- **The frame components of a field known through tables at a point of radius `r`.** For a
scale `κ > 0`, `r > 0`, `0 < θ < π` and every azimuth `φ`, component `k` of `F` at
`point r θ φ` is `cos² β / sin β` times the table `p k` at `β = arctan (r / κ)` and `θ`. It is
`inner_frame_point_of_frame_eq` with the frame equation of the tables. -/
theorem inner_frame_point (hF : IsTableField κ e₀ eπ F p) (hκ : 0 < κ) {r : ℝ} (hr : 0 < r)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) (k : Fin 3) :
    ⟪frame θ φ k, F (point r θ φ)⟫ =
      cos (arctan (r / κ)) ^ 2 / sin (arctan (r / κ)) * (p k).eval (arctan (r / κ)) θ :=
  inner_frame_point_of_frame_eq (T := fun k β θ ↦ (p k).eval β θ) hκ hF.frame_eq hr hθ φ k

/-- **`r` times a frame component of a field known through tables**, in a form that is smooth
in `r` on the whole line. For a scale `κ > 0`, `r > 0`, `0 < θ < π` and every azimuth `φ`, `r`
times component `k` of `F` at `point r θ φ` is `κ cos β · p_k(β, θ)` at `β = arctan (r / κ)`.
The component itself is `cos² β / sin β · p_k(β, θ)` and need not be bounded as `r → 0`. -/
theorem mul_inner_frame_point (hF : IsTableField κ e₀ eπ F p) (hκ : 0 < κ) {r : ℝ}
    (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) (φ : ℝ) (k : Fin 3) :
    r * ⟪frame θ φ k, F (point r θ φ)⟫ =
      κ * cos (arctan (r / κ)) * (p k).eval (arctan (r / κ)) θ :=
  mul_inner_frame_point_of_frame_eq (T := fun k β θ ↦ (p k).eval β θ) hκ hF.frame_eq hr hθ φ k

/-- **Off the axis a field known through tables commutes with the rotations about the axis**,
for every scale `κ > 0`: it is `apply_axisRotation_of_frame_eq` with the frame equation of the
tables. -/
theorem apply_axisRotation (hF : IsTableField κ e₀ eπ F p) (hκ : 0 < κ) (α : ℝ) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) : F (axisRotation α x) = axisRotation α (F x) :=
  apply_axisRotation_of_frame_eq (T := fun k β θ ↦ (p k).eval β θ) hκ hF.frame_eq α hx

end IsTableField

/-- **The zero field is known through the zero tables**, at every scale, with every pair of
parity patterns and at all degrees. A field without a table part is this case. -/
theorem isTableField_zero (κ : ℝ) (e₀ eπ : Fin 3 → Bool) (Mβ Mθ : ℕ) :
    IsTableField κ e₀ eπ (0 : ℝ^3 → ℝ^3) (0 : Fin 3 → TrigPoly2 Mβ Mθ ℝ) where
  memLp := MemLp.zero
  frame_eq _ _ _ _ _ _ := by simp
  parityθ₀ k := parityAtθ_zero_table 0 (e₀ k)
  parityθπ k := parityAtθ_zero_table (π / 2) (eπ k)

end PDE.CoordinateSystems.Spherical
