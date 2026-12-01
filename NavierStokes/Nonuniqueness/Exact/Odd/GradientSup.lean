/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ColumnSplit
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.TrigOperators
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradNorms

/-!
# The gradient of a stored odd field at every point from nine tables

## Motivation

(4.69) of arXiv:2509.25116v3 (p. 42) bounds the gradient of the eigenfunction at every point of
`ℝ³` but the origin. A certificate works in the compactified radius `β` and the polar angle `θ`.
Which nine tables in `(β, θ)` are the entries of the gradient of a stored odd field, and which
bound of them on the open rectangle `0 < β < π/2`, `0 < θ < π` bounds the gradient at every
point `x ≠ 0`, the symmetry axis included?

## The idea

A stored odd field is its first column plus a field of sines (`cartesianVelocity_eq_add`), and
both parts are differentiable away from the origin, so its derivative is the sum of the two
derivatives. Off the symmetry axis each part is the field of its tables. The tables of the first
column are cosines in `β` with the values of a constant axial field at `β = 0`, and level 8 has
the frame matrix of the derivative of such a field: `CompactifiedTrig.originGradient`. The tables
of the later columns are sines in `β`, the class of the profile layout, with the frame matrix
`CompactifiedTrig.gradient`. The sum of the two matrices of tables is `gradientTrig`. The sum of
the velocity tables of the two parts is in neither class, so no single one of the two matrices
applies to it.

At the point `x = s tan β · ω(θ, φ)` off the axis the entry `(i, j)` of `gradientTrig` at
`(β, θ)` is `⟪e_i, Dv(x) e_j⟫` in the spherical frame. A point of the axis other than the origin
is reached along its meridian, where the frame is continuous and the tables are continuous in
`θ`. The frame is orthonormal, so the sum of the squares of the nine entries is the square of
the Frobenius norm of `Dv(x)` in the standard basis. A bound of that sum on the open rectangle
passes to `θ = 0` and `θ = π` by continuity in `θ`, so it bounds the Frobenius norm at every
`x ≠ 0`.

## Main results

All for every stored odd field (scope: all); every statement but the definition needs a positive
scale.

* `gradientTrig`: the nine tables, of degree `(2M + 6, 2L + 1)`.
* `inner_frame_fderiv_cartesianVelocity_point`: the entries at `x = s tan β · ω(θ, φ)`,
  `0 < β < π/2`, `0 < θ < π`.
* `frame_fderiv_cartesianVelocity`: the entries at every `x ≠ 0`, with `β = arctan (|x| / s)`
  and the polar and azimuthal angles of `x`.
* `sum_norm_sq_fderiv_cartesianVelocity_eq_tables`:
  `∑_i |Dv(x) e_i|² = ∑_{i,j} G_ij(β, θ)²` at every `x ≠ 0`.
* `sqrt_sum_norm_sq_fderiv_le_of_tables`: for `S ≥ 0`, if `∑_{i,j} G_ij(β, θ)² ≤ S²` on the open
  rectangle, then `(∑_i |Dv(x) e_i|²)^(1/2) ≤ S` at every `x ≠ 0`.

## Relations

The split and the regularity of the two parts are `cartesianVelocity_eq_add`,
`laterVelocity_eventuallyEq`, `contDiffAt_laterVelocity` (`Exact/Odd/ColumnSplit.lean`), level
8's `FiniteRank.OddCoefficients.differentiable_cartesianVelocity` and
`contDiffAt_cartesianVelocity` of `Exact/Candidates/EigenpairRegularity.lean`. The two frame
matrices are
level 8's `FiniteRank.OddCoefficients.inner_frame_fderiv` (first column, with
`CompactifiedTrig.originGradient`) and `CompactifiedTrig.inner_frame_fderiv_field` (later columns,
with `CompactifiedTrig.gradient` and `laterVelocityTrig_supported`). The passage to the axis is
PDEAtlas's `frame_fderiv_eq_of_meridian`, as in level 8's
`FiniteRank.DecayingCoefficients.frame_fderiv_cartesianVelocity`, of which
`frame_fderiv_cartesianVelocity` is the twin for the stored odd layout. The change of basis is
level 8's `FiniteRank.sum_sq_apply_single_eq_sum_sq_inner_frame`; this import brings level 8's
`ExactProfile` into the imports of this module. `Exact/Odd/VelocitySup.lean` has the same
statements for the field itself. `ExactCert/EigenResidual/SupNorms.lean` applies
`sqrt_sum_norm_sq_fderiv_le_of_tables` to the November eigenfunction.

## What stays open

The bound of the nine tables on the open rectangle is a hypothesis here. The statement from
the nodes of a grid is `sqrt_sum_norm_sq_fderiv_le_of_quadrant_nodes` of
`Exact/Odd/GradientGrid.lean`, with the parities of the tables from `Exact/Odd/GradientParity.lean`.
The origin is excluded: the field is not claimed to be differentiable there.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
  Set Finset
open NavierStokes.Nonuniqueness.FiniteRank (sum_sq_apply_single_eq_sum_sq_inner_frame)
open scoped RealInnerProductSpace

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- **The gradient tables of a stored odd field.** Entry `(i, j)` is the table in `(β, θ)` of
`⟪e_i, (Dv) e_j⟫` in the spherical frame, in the order radial, polar, azimuthal: level 8's
`originGradient` of the tables of the first column, whose quotients by `sin β` are taken after
the combinations that vanish at `β = 0`, plus level 8's `gradient` of the tables of the later
columns, which are sines in `β`. -/
def gradientTrig (i j : Fin 3) : TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ :=
  (CompactifiedTrig.originGradient B.scale B.firstColumn.velocityTrig i j :
      TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ) +
    (CompactifiedTrig.gradient B.scale B.laterVelocityTrig i j :
      TrigPoly2 (2 * M + 6) (2 * L + 1) ℝ)

/-- **The gradient of a stored odd field off the axis.** For a field of positive scale `s`, at
the point of radius `s tan β`, `β ∈ (0, π/2)`, polar angle `θ ∈ (0, π)` and any azimuth `φ`, the
frame component `⟪e_i, Dv e_j⟫` of the derivative is the value of `gradientTrig i j` at
`(β, θ)`. The derivative is the sum of the derivatives of the first column and of the later
columns, which are differentiable at the point. -/
theorem inner_frame_fderiv_cartesianVelocity_point (hs : 0 < B.scale) {β θ : ℝ}
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (i j : Fin 3) :
    ⟪frame θ φ i, fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ)
      (frame θ φ j)⟫ = (B.gradientTrig i j).eval β θ := by
  have hx := point_notMem_symmetryAxis (mul_tan_pos hs hβ) hθ φ
  have hx0 := ne_zero_of_notMem_symmetryAxis hx
  have hd0 : DifferentiableAt ℝ B.firstColumn.cartesianVelocity
      (point (B.scale * Real.tan β) θ φ) :=
    B.firstColumn.differentiable_cartesianVelocity _
  have hd1 : DifferentiableAt ℝ B.laterVelocity (point (B.scale * Real.tan β) θ φ) :=
    (B.contDiffAt_laterVelocity hx0).differentiableAt (by norm_num)
  have hsum : fderiv ℝ B.cartesianVelocity (point (B.scale * Real.tan β) θ φ) =
      fderiv ℝ B.firstColumn.cartesianVelocity (point (B.scale * Real.tan β) θ φ) +
        fderiv ℝ B.laterVelocity (point (B.scale * Real.tan β) θ φ) :=
    (congrArg (fun f : ℝ^3 → ℝ^3 ↦ fderiv ℝ f (point (B.scale * Real.tan β) θ φ))
      B.cartesianVelocity_eq_add).trans (fderiv_fun_add hd0 hd1)
  have h0 := B.firstColumn.inner_frame_fderiv (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) hs hβ hθ φ
    (by omega) (by omega) i j
  simp only [firstColumn_scale] at h0
  have h1 := CompactifiedTrig.inner_frame_fderiv_field (Nβ := 2 * M + 6) (Nθ := 2 * L + 1) hs hβ
    hθ φ B.laterVelocityTrig_supported (by omega) (by omega) i j
  rw [← (B.laterVelocity_eventuallyEq hx).fderiv_eq] at h1
  rw [hsum, _root_.add_apply, inner_add_right, h0, h1, gradientTrig, eval_add]

/-- **The gradient of a stored odd field at every point but the origin.** For a field of
positive scale `s` and every `x ≠ 0`, the symmetry axis included, the frame component
`⟪e_i, Dv(x) e_j⟫`, in the spherical frame at the polar and azimuthal angles of `x`, is the
value of `gradientTrig i j` at `(arctan (|x| / s), θ(x))`. A point of the axis is the limit of
the points of its meridian, where the frame and the table are continuous. -/
theorem frame_fderiv_cartesianVelocity (hs : 0 < B.scale) {x : ℝ^3} (hx : x ≠ 0)
    (i j : Fin 3) :
    ⟪frame (polarAngle x) (azimuthalAngle x) i,
      fderiv ℝ B.cartesianVelocity x (frame (polarAngle x) (azimuthalAngle x) j)⟫ =
      (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hβ : Real.arctan (‖x‖ / B.scale) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos hn hs), Real.arctan_lt_pi_div_two _⟩
  have hr : B.scale * Real.tan (Real.arctan (‖x‖ / B.scale)) = ‖x‖ := by
    rw [Real.tan_arctan, mul_div_cancel₀ _ hs.ne']
  refine frame_fderiv_eq_of_meridian hx ((B.contDiffAt_cartesianVelocity hx).of_le (by simp))
    ((B.gradientTrig i j).continuous_eval_θ _).continuousAt i j fun t ht ↦ ?_
  have h := B.inner_frame_fderiv_cartesianVelocity_point hs hβ ht (azimuthalAngle x) i j
  rwa [hr] at h

/-- **The Frobenius norm of the gradient from the nine tables.** For a field of positive scale
`s` and every `x ≠ 0`, with `β = arctan (|x| / s)` and the polar angle `θ` of `x`:
`∑_i |Dv(x) e_i|² = ∑_{i,j} G_ij(β, θ)²`, where `e_i` is the standard basis and `G` is
`gradientTrig`. Both sides are the sum of the squares of the entries of `Dv(x)`, in the standard
basis and in the spherical frame. -/
theorem sum_norm_sq_fderiv_cartesianVelocity_eq_tables (hs : 0 < B.scale) {x : ℝ^3}
    (hx : x ≠ 0) :
    ∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) ^ 2 :=
  calc ∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2
      = ∑ b : Fin 3, ∑ a : Fin 3,
          fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single b 1) a ^ 2 :=
        sum_congr rfl fun b _ ↦ EuclideanSpace.real_norm_sq_eq _
    _ = ∑ a : Fin 3, ∑ b : Fin 3,
          fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single b 1) a ^ 2 := sum_comm
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ⟪frame (polarAngle x) (azimuthalAngle x) i,
          fderiv ℝ B.cartesianVelocity x (frame (polarAngle x) (azimuthalAngle x) j)⟫ ^ 2 :=
        sum_sq_apply_single_eq_sum_sq_inner_frame (fderiv ℝ B.cartesianVelocity x)
          (polarAngle x) (azimuthalAngle x)
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) ^ 2 :=
        sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
          rw [B.frame_fderiv_cartesianVelocity hs hx i j]

/-- **A bound of the gradient of a stored odd field at every point from its nine tables.** For a
field of positive scale and a number `S ≥ 0`: if `∑_{i,j} G_ij(β, θ)² ≤ S²` for the nine tables
`G = gradientTrig` at every `0 < β < π/2` and `0 < θ < π`, then the Frobenius norm
`(∑_i |Dv(x) e_i|²)^(1/2)` of the derivative is at most `S` at every `x ≠ 0`. The points of the
symmetry axis have the polar angle `0` or `π`; the bound holds there because the tables are
continuous in `θ`. -/
theorem sqrt_sum_norm_sq_fderiv_le_of_tables (hs : 0 < B.scale) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi,
      ∑ i : Fin 3, ∑ j : Fin 3, (B.gradientTrig i j).eval β θ ^ 2 ≤ S ^ 2)
    {x : ℝ^3} (hx : x ≠ 0) :
    √(∑ i : Fin 3, ‖fderiv ℝ B.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) ≤ S := by
  have hβ : Real.arctan (‖x‖ / B.scale) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr (div_pos (norm_pos_iff.mpr hx) hs), Real.arctan_lt_pi_div_two _⟩
  have hcont : Continuous fun θ : ℝ ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) θ ^ 2 :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((B.gradientTrig i j).continuous_eval_θ _).pow 2
  have hclosed : IsClosed {θ : ℝ | ∑ i : Fin 3, ∑ j : Fin 3,
      (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) θ ^ 2 ≤ S ^ 2} :=
    isClosed_le hcont continuous_const
  have hmem : polarAngle x ∈ closure (Ioo (0 : ℝ) Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hle : ∑ i : Fin 3, ∑ j : Fin 3,
      (B.gradientTrig i j).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) ^ 2 ≤ S ^ 2 :=
    hclosed.closure_subset_iff.2 (fun θ hθ ↦ h _ hβ θ hθ) hmem
  rw [B.sum_norm_sq_fderiv_cartesianVelocity_eq_tables hs hx]
  exact (Real.sqrt_le_left hS).2 hle

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
