/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.Calculus.SeparatedSquares
public import PDE.Analysis.Calculus.PolarExpansion
public import PDE.FDeriv.Calculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Polar derivatives and the Lipschitz bound on the squares of (8.68)

## Motivation

How do the bounds of the profile velocity outside the inner box, Supplementary material I (8.52),
follow from the polar form (8.51) of the numerical stream, and how does the Lipschitz bound (8.68)
use bounds on the two squares that the paper names? (step 4 of the outline, the bootstrap;
question `bb-steps`)

## The idea

Outside the inner box the numerical stream of Chen and Hou is `φ̄^N = r^{2+ᾱ} f̄(β)`,
`β = arctan(x₂/x₁)`, Supplementary material I (8.51). Its derivatives follow from
`∂ₓ = cos β ∂ᵣ - (sin β / r) ∂_β` and `∂_y = sin β ∂ᵣ + (cos β / r) ∂_β`: for `x₁ > 0`,
`∂₁(r^p h(β)) = r^{p-1} (p cos β h(β) - sin β h'(β))` and
`∂₂(r^p h(β)) = r^{p-1} (p sin β h(β) + cos β h'(β))`. Two such steps give the velocity and its
gradient in terms of `f̄`, `f̄'` and `f̄''`, which the triangle inequality bounds by the stored
bounds of these three functions.

The Lipschitz bound (8.68) at distance at least `ρ` joins two points outside the square
`[0, ρ/(2√2))²` by two coordinate segments outside it. If one point `x` lies in that square, the
paper bounds `|f(x)|` on `[0, ρ/(2√2)]²` and `|f(z)|/|z|` outside `[0, ρ/√2)²`: the other point
`z` lies there, since `|x - z| ≥ ρ` and `0 < xᵢ < ρ/(2√2)` force `zᵢ ≥ ρ/√2` for one `i`.

## Main results

* `differentiableAt_norm_rpow_mul_arctan`: `y ↦ |y|^p h(arctan(y₂/y₁))` is differentiable at
  every point with `y₁ > 0` at which `h` is differentiable at the angle (all `p`).
* `partialDeriv_zero_norm_rpow_mul_arctan`, `partialDeriv_one_norm_rpow_mul_arctan`: the two
  coordinate derivatives of `|y|^p h(β)` above (all `p`, all such points).
* `abs_sub_le_of_separated_squares`: `|f(x) - f(z)| ≤ max(√2 A, B/ρ + (3/2) V) |x - z|` for
  points of the open quadrant with `|x - z| ≥ ρ > 0`, with `|∂ᵢ f| ≤ A` outside the open square
  `(0, ρ/(2√2))²`, `|f| ≤ B` on `(0, ρ/(2√2)]²` and `|f(y)| ≤ V |y|` outside `(0, ρ/√2)²`.
* `norm_eq_sqrt_coord`: `|y| = √(y₁² + y₂²)` for `y ∈ ℝ^2`, used by both of the above and by
  `Stability/FarFieldPolar.lean`.

## Relations

`PDE.Analysis.isPolarChart_right` of PDEAtlas gives the derivatives of `r` and `β` along the
coordinate lines; the general expansion (C.15) of PDEAtlas (`PDE.Analysis.PolarExpansion`) is
stated for functions of two real variables and tables of coefficients, of which the two formulas
here are the case of one derivative, on `ℝ^2` and with the partial derivatives `∂[i]` of PDEAtlas.
`abs_sub_le_of_separated_squares` is `PDE.Analysis.abs_sub_le_of_separated` of PDEAtlas with the
regions of the paper; there the bound `B` is asked on the disc `|y| ≤ ρ/2`, which contains the
square `(0, ρ/(2√2)]²`, and the bound `V` beyond `|y| ≥ ρ/2`, which contains the points outside
`(0, ρ/√2)²`, so the version here asks less. Its proof uses
`PDE.Analysis.abs_sub_le_of_partialDeriv_le_offSquare`, `PDE.Analysis.abs_sub_div_norm_le` and
`PDE.Analysis.abs_add_abs_le_sqrt_two_mul_norm` of PDEAtlas.

`Stability/FarFieldPolar.lean` uses the polar derivatives to prove the bounds (8.52) of the
profile velocity, and `Stability/FarFieldGlue.lean` uses `abs_sub_le_of_separated_squares` for
the Lipschitz bound of the separated-pair certificate.

## What stays open

Nothing in this module is a hypothesis. Both results are candidates for PDEAtlas, next to
`PDE.Analysis.PolarExpansion` and `PDE.Analysis.abs_sub_le_of_separated`.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Supplementary material I, Section 8.6
  ((8.51)-(8.52)) and Section 8.8 ((8.68)).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Real

set_option linter.missingDocs true

section Polar

variable {p h' : ℝ} {h : ℝ → ℝ} {y : ℝ^2}

/-- The norm of a point of the plane in its coordinates, `|y| = √(y₁² + y₂²)`. -/
theorem norm_eq_sqrt_coord (y : ℝ^2) : ‖y‖ = √(y 0 ^ 2 + y 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- `y ↦ |y|^p h(arctan(y₂/y₁))` is differentiable at a point with `y₁ > 0` at which `h` is
differentiable at the angle. -/
theorem differentiableAt_norm_rpow_mul_arctan (hy : 0 < y 0)
    (hh : DifferentiableAt ℝ h (arctan (y 1 / y 0))) :
    DifferentiableAt ℝ (fun w : ℝ^2 ↦ ‖w‖ ^ p * h (arctan (w 1 / w 0))) y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have h0 : DifferentiableAt ℝ (fun w : ℝ^2 ↦ w 0) y :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have h1 : DifferentiableAt ℝ (fun w : ℝ^2 ↦ w 1) y :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hq : DifferentiableAt ℝ (fun w : ℝ^2 ↦ w 1 / w 0) y :=
    (h1.fun_mul (h0.inv hy.ne')).congr_of_eventuallyEq
      (.of_forall fun w ↦ by simp [div_eq_mul_inv])
  refine ((differentiableAt_id.norm ℝ hy0).rpow_const (Or.inl (norm_ne_zero_iff.2 hy0))).mul ?_
  exact hh.comp y hq.arctan

/-- **The first coordinate derivative in polar form**, `∂ₓ = cos β ∂ᵣ - (sin β / r) ∂_β`: at a
point with `y₁ > 0`, `∂₁(|y|^p h(β)) = |y|^{p-1} (p cos β h(β) - sin β h'(β))`,
`β = arctan(y₂/y₁)`. -/
theorem partialDeriv_zero_norm_rpow_mul_arctan (hy : 0 < y 0)
    (hh : HasDerivAt h h' (arctan (y 1 / y 0))) :
    (∂[0] fun w : ℝ^2 ↦ ‖w‖ ^ p * h (arctan (w 1 / w 0))) y =
      ‖y‖ ^ (p - 1) * (p * cos (arctan (y 1 / y 0)) * h (arctan (y 1 / y 0)) -
        sin (arctan (y 1 / y 0)) * h') := by
  rw [PDE.partialDeriv_eq_deriv_coordinateLine 0 y
    (differentiableAt_norm_rpow_mul_arctan hy hh.differentiableAt)]
  have hline : ((fun w : ℝ^2 ↦ ‖w‖ ^ p * h (arctan (w 1 / w 0))) ∘ PDE.coordinateLine 0 y) =
      fun s ↦ √(s ^ 2 + y 1 ^ 2) ^ p * h (arctan (y 1 / s)) := by
    funext s
    simp [Function.comp, norm_eq_sqrt_coord, PDE.coordinateLine]
  rw [hline]
  have hc := PDE.Analysis.isPolarChart_right
  have hρ := hc.hasDerivAt_ρ_x (y 0, y 1) hy
  have hθ := hc.hasDerivAt_θ_x (y 0, y 1) hy
  have hρ0 := hc.pos (y 0, y 1) hy
  simp only at hρ hθ hρ0
  have key : HasDerivAt (fun s ↦ √(s ^ 2 + y 1 ^ 2) ^ p * h (arctan (y 1 / s))) _ (y 0) :=
    (hρ.rpow_const (p := p) (Or.inl hρ0.ne')).mul (hh.comp (y 0) hθ)
  rw [key.deriv, norm_eq_sqrt_coord, Real.rpow_sub_one hρ0.ne']
  field_simp
  ring

/-- **The second coordinate derivative in polar form**, `∂_y = sin β ∂ᵣ + (cos β / r) ∂_β`: at a
point with `y₁ > 0`, `∂₂(|y|^p h(β)) = |y|^{p-1} (p sin β h(β) + cos β h'(β))`,
`β = arctan(y₂/y₁)`. -/
theorem partialDeriv_one_norm_rpow_mul_arctan (hy : 0 < y 0)
    (hh : HasDerivAt h h' (arctan (y 1 / y 0))) :
    (∂[1] fun w : ℝ^2 ↦ ‖w‖ ^ p * h (arctan (w 1 / w 0))) y =
      ‖y‖ ^ (p - 1) * (p * sin (arctan (y 1 / y 0)) * h (arctan (y 1 / y 0)) +
        cos (arctan (y 1 / y 0)) * h') := by
  rw [PDE.partialDeriv_eq_deriv_coordinateLine 1 y
    (differentiableAt_norm_rpow_mul_arctan hy hh.differentiableAt)]
  have hline : ((fun w : ℝ^2 ↦ ‖w‖ ^ p * h (arctan (w 1 / w 0))) ∘ PDE.coordinateLine 1 y) =
      fun s ↦ √(y 0 ^ 2 + s ^ 2) ^ p * h (arctan (s / y 0)) := by
    funext s
    simp [Function.comp, norm_eq_sqrt_coord, PDE.coordinateLine]
  rw [hline]
  have hc := PDE.Analysis.isPolarChart_right
  have hρ := hc.hasDerivAt_ρ_y (y 0, y 1) hy
  have hθ := hc.hasDerivAt_θ_y (y 0, y 1) hy
  have hρ0 := hc.pos (y 0, y 1) hy
  simp only at hρ hθ hρ0
  have key : HasDerivAt (fun s ↦ √(y 0 ^ 2 + s ^ 2) ^ p * h (arctan (s / y 0))) _ (y 1) :=
    (hρ.rpow_const (p := p) (Or.inl hρ0.ne')).mul (hh.comp (y 1) hθ)
  rw [key.deriv, norm_eq_sqrt_coord, Real.rpow_sub_one hρ0.ne']
  field_simp

end Polar

/-- **The Lipschitz bound at large distance on the squares of the paper**, Supplement I (8.68):
let `f` be differentiable at the points of the open quadrant outside the square `(0, ρ/(2√2))²`
with `|∂ᵢ f| ≤ A` there, let `|f| ≤ B` on `(0, ρ/(2√2)]²` and `|f(y)| ≤ V |y|` on the quadrant
outside `(0, ρ/√2)²`. Then `|f(x) - f(z)| ≤ max(√2 A, B/ρ + (3/2) V) |x - z|` for points of the
open quadrant with `|x - z| ≥ ρ > 0`. Proof: either both points lie outside the first square
(two coordinate legs), or one of them, `x`, lies in it; then `|x| ≤ ρ/2 ≤ |x - z|/2`
(`PDE.Analysis.abs_sub_div_norm_le`), and `z` lies outside the second square, since otherwise
`|xᵢ - zᵢ| < ρ/√2` for both `i` and `|x - z| < ρ`. -/
theorem abs_sub_le_of_separated_squares {f : ℝ^2 → ℝ} {ρ A B V : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / (2 * √2) ≤ y 0 ∨ ρ / (2 * √2) ≤ y 1) →
      DifferentiableAt ℝ f y)
    (hA : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / (2 * √2) ≤ y 0 ∨ ρ / (2 * √2) ≤ y 1) →
      ∀ i : Fin 2, |(∂[i] f) y| ≤ A)
    (hB : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → y 0 ≤ ρ / (2 * √2) → y 1 ≤ ρ / (2 * √2) → |f y| ≤ B)
    (hV : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / √2 ≤ y 0 ∨ ρ / √2 ≤ y 1) → |f y| ≤ V * ‖y‖)
    {x z : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hxz : ρ ≤ ‖x - z‖) :
    |f x - f z| ≤ max (√2 * A) (B / ρ + 3 / 2 * V) * ‖x - z‖ := by
  have hroot : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hcut : ρ / (2 * √2) ≤ ρ := div_le_self hρ.le (by linarith)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans
    (hA !₂[ρ, ρ] (by simpa) (by simpa) (Or.inl (by simpa using hcut)) 0)
  have hcost : √(A ^ 2 + A ^ 2) = √2 * A := by
    rw [show A ^ 2 + A ^ 2 = 2 * A ^ 2 by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hA0]
  simpa only [hcost] using PDE.Analysis.abs_sub_le_of_separated_squares_coord
    (A := fun _ ↦ A) hρ hf hA hB hV hx0 hx1 hz0 hz1 hxz

end Boussinesq.BoundaryBlowup
