/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.IncrementBounds
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The increments of the velocity remainder near the origin

## Motivation

Near the origin the Hölder weights `ψ₂, ψ₃` behave like `|x|^{-5/2}`. Does the gradient of the
remainder of the expansion of `u - u_2D` satisfy a two-point bound that is strong enough for
these weights? (step 2 of the Euler outline, the elliptic estimates; question `bb-euler`)

## The idea

The velocity remainder `R = u - ∇^⊥ψ - s (x₀, -x₁) - (0, (C_l m/2) x₁²)` of
`exists_rescaledVelocity_sub_planarStreamVelocity_expansion` has `∇R = O(E |x|²)`. Its gradient
need not be differentiable (the error potential is only `C^{2,1/2}`), and no second derivative of
it is used, but its increments near the origin gain the radial factor: for `32 |x - z| ≤ |x|`,

`|∇R(x) - ∇R(z)| ≤ C E |x|^{3/2} |x - z|^{1/2}`

(`exists_rescaledVelocity_sub_planarStreamVelocity_increment`), given the Hessian increments
`|D²ψ(x) - D²ψ(z)| ≤ M₃ |x|^{1/2} |x - z|^{1/2}` of the planar stream. The Hessian of the
potential of an `X₁` source has increments `O(M |x|^{3/2} |x - z|^{1/2})`
(`exists_abs_hessian_quadrantPotential_sub_le`, from Part I, Lemma 6.12); the geometric terms are
`O(C_l)` times the Taylor remainders of the near stream, whose linear parts cancel as in the
expansion itself.

This is the two-point estimate that the Hölder weights `ψ₂, ψ₃ ∼ |x|^{-5/2}` of the comparisons
near the origin need, Part I, Section 6.4.9.

## Main results

* `exists_rescaledVelocity_sub_planarStreamVelocity_increment`: there are `ν > 0` and `C` such
  that, under the hypotheses of the expansion and the Hessian increments of `ψ`, for **all**
  supported rescaled streams with `C_l (1 + S) < ν` and all `x`, `z` in the open upper half-plane
  with `|x| < 1/4` and `32 |x - z| ≤ |x|`, the entries `∂ₖ(u - ∇^⊥ψ)₀` and
  `∂ₖ(u - ∇^⊥ψ)₁ - δₖ₁ C_l m x₁` have increments at most `C E |x|^{3/2} |x - z|^{1/2}`, with
  `E = M_D + C_l (M₂ + M₃ + M_D)` and `m = φ_xy(0)`. The strain mode has a constant gradient and
  drops out; the quadratic term is subtracted.

## Relations

The two-point algebra (`abs_increment_strain_le`, `abs_increment_diag_le`,
`abs_increment_quartic_le`), the Hessian increments of an `X₁` potential
(`exists_abs_hessian_quadrantPotential_sub_le`) and of the profile `κ`
(`abs_hessian_correctionProfile_sub_le`), and the bounds of `r^{-1/2}` near the origin are in
`IncrementBounds.lean`. The Taylor bounds of the near stream (`nearStream_taylor`) are in
`RescaledVelocityExpansion.lean` and the Hessian expansion `exists_hessian_expansion` in
`HessianExpansion.lean`.

`Stability/FiniteRankVelocity.lean` and `Stability/FiniteRankVelocityStrain.lean` use the
theorem. It is the two-point companion of
`exists_rescaledVelocity_sub_planarStreamVelocity_expansion`.

## What stays open

Nothing in this module. The threshold `ν` and the constant `C` are not computed. The Taylor
bounds and the Hessian increments of `ψ` and the bound `‖Ω - f‖_{X₁} ≤ M_D` are hypotheses. The
bound is for pairs with `32 |x - z| ≤ |x| < 1/4` only.
-/

@[expose] public noncomputable section

open Set Filter Metric IncompressibleFlow Boussinesq Boussinesq.BoundaryBlowup GreenFunction
open scoped Topology

open PDE (partialDeriv_const_smul partialDeriv_neg partialDeriv_sub)

open PDE (partialDeriv_coord partialDeriv_mul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- The gradients of the components `-∂ᵧψ` and `∂ₓψ` of the planar velocity `∇^⊥ψ`. -/
private theorem partialDeriv_planarStreamVelocity (ψ : ℝ^2 → ℝ) :
    (∀ (k : Fin 2) (y : ℝ^2), (∂[k] fun y ↦ planarStreamVelocity ψ y 0) y =
      -(∂[k] (∂[(1 : Fin 2)] ψ)) y) ∧
    ∀ (k : Fin 2) (y : ℝ^2), (∂[k] fun y ↦ planarStreamVelocity ψ y 1) y =
      (∂[k] (∂[(0 : Fin 2)] ψ)) y := by
  refine ⟨fun k y ↦ ?_, fun k y ↦ ?_⟩
  · have e : (fun y ↦ planarStreamVelocity ψ y 0) = fun y ↦ -(∂[(1 : Fin 2)] ψ) y := by
      funext y; simp
    rw [e]
    exact partialDeriv_neg (f := ∂[(1 : Fin 2)] ψ)
  · have e : (fun y ↦ planarStreamVelocity ψ y 1) = ∂[(0 : Fin 2)] ψ := by
      funext y; simp
    rw [e]

/-- The Hessian increments of `P - ψ` and of `P = nearStream c φ` for a pair `32 |x - z| ≤ |x|`:
those of the potential of `Ω - f` and of the correction `Ψ₂`, plus those of `ψ` for `P`. -/
private theorem nearStream_hessian_increment {c E CI MD M₃ W : ℝ} {f φ ψ : ℝ^2 → ℝ}
    {x z : ℝ^2} (hCI : 0 ≤ CI) (hE0 : 0 ≤ E) (hMDE : MD ≤ E)
    (hc2m : c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| ≤ 67 * E) (hx : ‖x‖ < 1)
    (hz : ‖z‖ < 1) (hz2 : ‖z‖ ≤ 2 * ‖x‖) (hrt : ‖x‖ * ‖x - z‖ ≤ W)
    (hWdef : W = ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hHx : ∀ i j : Fin 2, (∂[j] (∂[i] (nearStream c φ))) x - (∂[j] (∂[i] ψ)) x =
      (∂[j] (∂[i] (quadrantPotential (fun z ↦ mainSource c f φ z - f z)))) x +
        (∂[j] (∂[i] (streamCorrection c φ))) x)
    (hHz : ∀ i j : Fin 2, (∂[j] (∂[i] (nearStream c φ))) z - (∂[j] (∂[i] ψ)) z =
      (∂[j] (∂[i] (quadrantPotential (fun z ↦ mainSource c f φ z - f z)))) z +
        (∂[j] (∂[i] (streamCorrection c φ))) z)
    (hI : ∀ i j : Fin 2, |(∂[j] (∂[i] (quadrantPotential fun z ↦ mainSource c f φ z - f z))) x -
      (∂[j] (∂[i] (quadrantPotential fun z ↦ mainSource c f φ z - f z))) z| ≤
        CI * MD * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hH3 : ∀ i j : Fin 2, |(∂[j] (∂[i] ψ)) x - (∂[j] (∂[i] ψ)) z| ≤
      M₃ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) :
    (∀ i j : Fin 2, |((∂[j] (∂[i] (nearStream c φ))) x - (∂[j] (∂[i] ψ)) x) -
      ((∂[j] (∂[i] (nearStream c φ))) z - (∂[j] (∂[i] ψ)) z)| ≤ (CI + 201) * E * W) ∧
    ∀ i j : Fin 2, |(∂[j] (∂[i] (nearStream c φ))) x - (∂[j] (∂[i] (nearStream c φ))) z| ≤
      M₃ * (‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) + (CI + 201) * E * W := by
  set P := nearStream c φ
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0
  set r := ‖x‖
  set t := ‖x - z‖
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have hΨ₂h : ∀ (i j : Fin 2) (y : ℝ^2), (∂[j] (∂[i] (streamCorrection c φ))) y =
      -(3 / 4 * c ^ 2 * m) * (∂[j] (∂[i] correctionProfile)) y := fun i j y ↦ by
    have h1 : ∂[i] (streamCorrection c φ) =
        fun y ↦ -(3 / 4 * c ^ 2 * m) * (∂[i] correctionProfile) y := by
      funext y; exact partialDeriv_const_smul _ (f := correctionProfile)
    rw [h1]; exact partialDeriv_const_smul _ (f := ∂[i] correctionProfile)
  have hHinc : ∀ i j : Fin 2, |((∂[j] (∂[i] P)) x - (∂[j] (∂[i] ψ)) x) -
      ((∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z)| ≤ (CI + 201) * E * W := by
    intro i j
    rw [hHx i j, hHz i j, hΨ₂h i j x, hΨ₂h i j z]
    have h1 := hI i j
    have h2 := abs_hessian_correctionProfile_sub_le hx hz hz2 i j
    have ha : |-(3 / 4 * c ^ 2 * m)| ≤ 3 / 4 * (c ^ 2 * |m|) := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4),
        abs_of_nonneg (sq_nonneg c)]
      exact le_of_eq (by ring)
    set a := -(3 / 4 * c ^ 2 * m)
    have e : (∂[j] (∂[i] (quadrantPotential fun z ↦ mainSource c f φ z - f z))) x +
          a * (∂[j] (∂[i] correctionProfile)) x -
        ((∂[j] (∂[i] (quadrantPotential fun z ↦ mainSource c f φ z - f z))) z +
          a * (∂[j] (∂[i] correctionProfile)) z) =
        ((∂[j] (∂[i] (quadrantPotential fun z ↦ mainSource c f φ z - f z))) x -
          (∂[j] (∂[i] (quadrantPotential fun z ↦ mainSource c f φ z - f z))) z) +
        a * ((∂[j] (∂[i] correctionProfile)) x - (∂[j] (∂[i] correctionProfile)) z) := by ring
    rw [e]
    have b1 : CI * MD * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) ≤ CI * E * W := by
      rw [hWdef, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMDE hCI) (by positivity)) (by positivity)
    have b2 : |a * ((∂[j] (∂[i] correctionProfile)) x - (∂[j] (∂[i] correctionProfile)) z)| ≤
        201 * E * W := by
      rw [abs_mul]
      have h3 : |a| * |(∂[j] (∂[i] correctionProfile)) x - (∂[j] (∂[i] correctionProfile)) z| ≤
          3 / 4 * (c ^ 2 * |m|) * (3 * r * t) := mul_le_mul ha h2 (abs_nonneg _) (by positivity)
      have h4 : (c ^ 2 * |m|) * (r * t) ≤ (67 * E) * W :=
        mul_le_mul hc2m hrt (by positivity) (by positivity)
      have e1 : 3 / 4 * (c ^ 2 * |m|) * (3 * r * t) = 9 / 4 * ((c ^ 2 * |m|) * (r * t)) := by ring
      have e2 : 201 * E * W = 3 * ((67 * E) * W) := by ring
      have : 0 ≤ (67 * E) * W := by positivity
      linarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ CI * E * W + 201 * E * W := add_le_add (h1.trans b1) b2
      _ = (CI + 201) * E * W := by ring
  refine ⟨hHinc, fun i j ↦ ?_⟩
  have h1 := hH3 i j
  have h2 := hHinc i j
  have e : (∂[j] (∂[i] P)) x - (∂[j] (∂[i] P)) z =
      ((∂[j] (∂[i] ψ)) x - (∂[j] (∂[i] ψ)) z) +
        (((∂[j] (∂[i] P)) x - (∂[j] (∂[i] ψ)) x) - ((∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ h2)
  rw [← mul_assoc]; exact h1

/-- The increments of the Taylor remainders `∂ₓP - m x₁` and `P - m x₀x₁` of a `C²` function
`P` with the Taylor data of the near stream, at points `x`, `z` of `B(0, 2r)`, `2r ≤ 1`. -/
private theorem abs_taylorRemainder_sub_le {P : ℝ^2 → ℝ} {m N N' r : ℝ} (hP2 : ContDiff ℝ 2 P)
    (hN0 : 0 ≤ N) (hN'0 : 0 ≤ N') (hr : 2 * r ≤ 1)
    (hA : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ i j : Fin 2,
      |(∂[j] (∂[i] P)) y - m * (if i = j then 0 else 1)| ≤ N * ‖y‖)
    (hB : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
      |(∂[k] P) y - m * (if k = 0 then y 1 else y 0)| ≤ N' * ‖y‖ ^ 2)
    {x z : ℝ^2} (hx1 : 0 < x 1) (hz1 : 0 < z 1) (hx : ‖x‖ < 2 * r) (hz2 : ‖z‖ < 2 * r) :
    |((∂[(0 : Fin 2)] P) x - m * x 1) - ((∂[(0 : Fin 2)] P) z - m * z 1)| ≤
        4 * N * r * ‖x - z‖ ∧
      |(P x - m * (x 0 * x 1)) - (P z - m * (z 0 * z 1))| ≤ 8 * N' * r ^ 2 * ‖x - z‖ := by
  have hd1P : ∀ (i : Fin 2) (y : ℝ^2), DifferentiableAt ℝ (∂[i] P) y := fun i y ↦
    ((hP2.partialDeriv i (k := 1) (by norm_num)).differentiable (by norm_num)) y
  constructor
  · have hd : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 * r →
        DifferentiableAt ℝ (fun y ↦ (∂[(0 : Fin 2)] P) y - m * y 1) y := fun y _ _ ↦
      (hd1P 0 y).sub ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt.const_mul m)
    refine PDE.Analysis.abs_sub_le_mul_norm_sub_of_partialDeriv_le hd (fun y hy1 hy ↦ ?_)
      hx1 hx hz1 hz2
    have hy' : ‖y‖ < 1 := by linarith
    have hA := hA y hy1 hy'
    have hp : ∀ j : Fin 2, (∂[j] fun y ↦ (∂[(0 : Fin 2)] P) y - m * y 1) y =
        (∂[j] (∂[(0 : Fin 2)] P)) y - m * (if (0 : Fin 2) = j then 0 else 1) := fun j ↦ by
      rw [partialDeriv_sub (f := ∂[(0 : Fin 2)] P) (g := fun y ↦ m * y 1) (hd1P 0 y)
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt.const_mul m),
        show (∂[j] fun y : ℝ^2 ↦ m * y 1) y = m * (∂[j] fun y : ℝ^2 ↦ y 1) y from
          partialDeriv_const_smul m (f := fun y : ℝ^2 ↦ y 1), partialDeriv_coord]
      fin_cases j <;> simp
    rw [hp 0, hp 1]
    have h0 := hA 0 0
    have h1 := hA 0 1
    have : N * ‖y‖ ≤ N * (2 * r) := mul_le_mul_of_nonneg_left hy.le hN0
    have e : 4 * N * r = 2 * (N * (2 * r)) := by ring
    linarith
  · have hdq : ∀ y : ℝ^2, DifferentiableAt ℝ (fun w : ℝ^2 ↦ m * (w 0 * w 1)) y := fun y ↦
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).differentiableAt.mul
        (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt).const_mul m
    have hd : ∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 2 * r →
        DifferentiableAt ℝ (fun y ↦ P y - m * (y 0 * y 1)) y := fun y _ _ ↦
      (hP2.differentiable (by norm_num) y).sub (hdq y)
    have h := PDE.Analysis.abs_sub_le_mul_norm_sub_of_partialDeriv_le hd (K := 8 * N' * r ^ 2)
      (fun y hy1 hy ↦ ?_) hx1 hx hz1 hz2
    · exact h
    have hy' : ‖y‖ < 1 := by linarith
    have hB := hB y hy1 hy'
    have hp : ∀ j : Fin 2, (∂[j] fun y ↦ P y - m * (y 0 * y 1)) y =
        (∂[j] P) y - m * (if j = 0 then y 1 else y 0) := fun j ↦ by
      rw [partialDeriv_sub (f := P) (g := fun w : ℝ^2 ↦ m * (w 0 * w 1))
        (hP2.differentiable (by norm_num) y) (hdq y),
        show (∂[j] fun w : ℝ^2 ↦ m * (w 0 * w 1)) y = m * (∂[j] fun w : ℝ^2 ↦ w 0 * w 1) y from
          partialDeriv_const_smul m (f := fun w : ℝ^2 ↦ w 0 * w 1),
        partialDeriv_mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 0).differentiableAt
          (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y 1).differentiableAt,
        partialDeriv_coord, partialDeriv_coord]
      fin_cases j <;> simp
    rw [hp 0, hp 1]
    have h0 := hB 0
    have h1 := hB 1
    have hy2 : ‖y‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy.le 2
    have : N' * ‖y‖ ^ 2 ≤ N' * (2 * r) ^ 2 := mul_le_mul_of_nonneg_left hy2 hN'0
    have e : 8 * N' * r ^ 2 = 2 * (N' * (2 * r) ^ 2) := by ring
    linarith

/-- The Taylor data of `P` at a point `z` with `|z| < 2r`, in the forms of the increment algebra. -/
private theorem taylor_data_near_le {P : ℝ^2 → ℝ} {m N N' r : ℝ} {z : ℝ^2} (hN0 : 0 ≤ N)
    (hN'0 : 0 ≤ N') (hz2 : ‖z‖ < 2 * r)
    (hAz : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) z - m * (if i = j then 0 else 1)| ≤ N * ‖z‖)
    (hBz : ∀ k : Fin 2, |(∂[k] P) z - m * (if k = 0 then z 1 else z 0)| ≤ N' * ‖z‖ ^ 2)
    (hPz : |P z - m * (z 0 * z 1)| ≤ 2 * N' * ‖z‖ ^ 3) :
    |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P)) z - m| ≤ N * (2 * r) ∧
      |(∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P)) z - m| ≤ N * (2 * r) ∧
      |(∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P)) z| ≤ N * (2 * r) ∧
      |(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P)) z| ≤ N * (2 * r) ∧
      |(∂[(0 : Fin 2)] P) z - m * z 1| ≤ N' * (2 * r) ^ 2 ∧
      |P z - m * (z 0 * z 1)| ≤ 2 * N' * (2 * r) ^ 3 := by
  have hz := mul_le_mul_of_nonneg_left hz2.le hN0
  refine ⟨?_, ?_, ?_, ?_, ?_, hPz.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz2.le 3) (by positivity))⟩
  · have h := hAz 1 0
    simp only [one_ne_zero, ite_false, mul_one] at h
    exact h.trans hz
  · have h := hAz 0 1
    simp only [zero_ne_one, ite_false, mul_one] at h
    exact h.trans hz
  · have h := hAz 0 0
    simp only [ite_true, mul_zero, sub_zero] at h
    exact h.trans hz
  · have h := hAz 1 1
    simp only [ite_true, mul_zero, sub_zero] at h
    exact h.trans hz
  · have h := hBz 0
    simp only [ite_true] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz2.le 2) hN'0)

/-- The two values of `k` in `exists_rescaledVelocity_sub_planarStreamVelocity_increment`, from
the Hessian and Taylor increments of `P = nearStream c φ` and the Taylor data of `P` at `z`. -/
private theorem rescaledVelocity_increment_cases {c m E KH KN KN' C₀ M₃ N N' W sr : ℝ}
    {φ ψ P : ℝ^2 → ℝ} {x z : ℝ^2} (hP : P = nearStream c φ) (hc : 0 < c) (hc512 : c < 1 / 512)
    (hφ2 : ContDiff ℝ 2 φ) (hx1 : 0 < x 1) (hz1 : 0 < z 1) (hx : ‖x‖ < 1 / 4) (hr0 : 0 < ‖x‖)
    (hz2 : ‖z‖ < 2 * ‖x‖) (hWdef : W = ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hrt : ‖x‖ * ‖x - z‖ ≤ W) (hr2t : ‖x‖ ^ 2 * ‖x - z‖ ≤ W) (hrh : ‖x‖ * sr = W)
    (hsr0 : 0 ≤ sr) (hC₀ : C₀ = 2 * KH + 1 + 24 * KN + 4128 * KN' + 70000) (hKH0 : 0 ≤ KH)
    (hKN0 : 0 ≤ KN) (hKN'0 : 0 ≤ KN') (hE0 : 0 ≤ E) (hM₃ : 0 ≤ M₃) (hcM₃ : c * M₃ ≤ E)
    (hN0 : 0 ≤ N) (hN'0 : 0 ≤ N') (hcN : c * N ≤ KN * E) (hcN' : c * N' ≤ KN' * E)
    (hc2m : c ^ 2 * |m| ≤ 67 * E)
    (hHinc : ∀ i j : Fin 2, |((∂[j] (∂[i] P)) x - (∂[j] (∂[i] ψ)) x) -
      ((∂[j] (∂[i] P)) z - (∂[j] (∂[i] ψ)) z)| ≤ KH * E * W)
    (hAinc : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) x - (∂[j] (∂[i] P)) z| ≤ M₃ * sr + KH * E * W)
    (hγinc : |((∂[(0 : Fin 2)] P) x - m * x 1) - ((∂[(0 : Fin 2)] P) z - m * z 1)| ≤
      4 * N * ‖x‖ * ‖x - z‖)
    (hπinc : |(P x - m * (x 0 * x 1)) - (P z - m * (z 0 * z 1))| ≤ 8 * N' * ‖x‖ ^ 2 * ‖x - z‖)
    (hAz : ∀ i j : Fin 2, |(∂[j] (∂[i] P)) z - m * (if i = j then 0 else 1)| ≤ N * ‖z‖)
    (hBz : ∀ k : Fin 2, |(∂[k] P) z - m * (if k = 0 then z 1 else z 0)| ≤ N' * ‖z‖ ^ 2)
    (hPz : |P z - m * (z 0 * z 1)| ≤ 2 * N' * ‖z‖ ^ 3) (k : Fin 2) :
    |((∂[k] fun y ↦ rescaledVelocity c φ y 0) x - (∂[k] fun y ↦ planarStreamVelocity ψ y 0) x) -
        ((∂[k] fun y ↦ rescaledVelocity c φ y 0) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y 0) z)| ≤
        C₀ * E * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
      |((∂[k] fun y ↦ rescaledVelocity c φ y 1) x - (∂[k] fun y ↦ planarStreamVelocity ψ y 1) x -
          (if k = 0 then 0 else c * m * x 1)) -
        ((∂[k] fun y ↦ rescaledVelocity c φ y 1) z -
          (∂[k] fun y ↦ planarStreamVelocity ψ y 1) z - (if k = 0 then 0 else c * m * z 1))| ≤
        C₀ * E * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  subst hP
  set P := nearStream c φ
  set r := ‖x‖
  set t := ‖x - z‖
  have hc8 : c ≤ 1 / 8 := by linarith
  have hc1 : c ≤ 1 := by linarith
  have ht0 : 0 ≤ t := norm_nonneg _
  have hx' : ‖x‖ < 1 := by linarith
  have hz' : ‖z‖ < 1 := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hW0 : 0 ≤ W := by rw [hWdef]; positivity
  have hz0r : |z 0| ≤ 2 * r := (by simpa using PiLp.norm_apply_le z 0 : |z 0| ≤ ‖z‖).trans hz2.le
  have hz1r : |z 1| ≤ 2 * r := (by simpa using PiLp.norm_apply_le z 1 : |z 1| ≤ ‖z‖).trans hz2.le
  have hx1t : |x 1 - z 1| ≤ t := by simpa using PiLp.norm_apply_le (x - z) 1
  obtain ⟨hrx, hwx0, hwx2, hwx1, -, hw3x⟩ := inverseFactor_near hc hc8 hx'
  obtain ⟨hrz, hwz0, hwz2, -, -, -⟩ := inverseFactor_near hc hc8 hz'
  obtain ⟨hwinc, heinc⟩ := inverseFactor_sub_near hc hc8 (by linarith : 2 * r ≤ 1) hx1
    (by linarith : ‖x‖ < 2 * r) hz1 hz2
  have heinc' : |(inverseFactor c x - 1 - c / 2 * x 1) - (inverseFactor c z - 1 - c / 2 * z 1)| ≤
      8 * c ^ 2 * r * t := heinc.trans (le_of_eq (by ring))
  have hxR := norm_lt_cutoffRadius_four hc hc512 (by linarith : ‖x‖ < 1 / 2)
  have hzR := norm_lt_cutoffRadius_four hc hc512 (by linarith : ‖z‖ < 1 / 2)
  obtain ⟨hp0, hp1⟩ := partialDeriv_planarStreamVelocity ψ
  obtain ⟨hAz10, hAz01, hAz00, hAz11, hGz, hπz⟩ := taylor_data_near_le hN0 hN'0 hz2 hAz hBz hPz
  have hxz01 : |x 0 * x 1 - z 0 * z 1| ≤ 3 * r * t := by
    have h := abs_quarticHessian_sub_le 0 0 hz2.le
    simpa [quarticHessian] using h
  have hz01 : |z 0 * z 1| ≤ (2 * r) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hz0r hz1r (abs_nonneg _) (by positivity)
  have hfin : ∀ K₁ : ℝ, K₁ ≤ C₀ → K₁ * E * W ≤ C₀ * E * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) :=
    fun K₁ hK ↦ by
      rw [show C₀ * E * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = C₀ * E * W by rw [hWdef]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hE0) hW0
  -- the two values of `k`
  have case0 : |((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x -
          (∂[(0 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 0) x) -
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) z -
          (∂[(0 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 0) z)| ≤
        C₀ * E * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) ∧
      |((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x -
          (∂[(0 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 1) x -
          (if (0 : Fin 2) = 0 then 0 else c * m * x 1)) -
        ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) z -
          (∂[(0 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 1) z -
          (if (0 : Fin 2) = 0 then 0 else c * m * z 1))| ≤
        C₀ * E * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    constructor
    · rw [partialDeriv_rescaledVelocity_zero hc hφ2 hxR 0,
        partialDeriv_rescaledVelocity_zero hc hφ2 hzR 0, hp0 0 x, hp0 0 z,
        partialDeriv_inverseFactor hrx 0, partialDeriv_inverseFactor hrz 0]
      simp only [zero_ne_one, ite_false, mul_zero, add_zero]
      have key : ∀ (A Aψ G Pv w y1 : ℝ),
          -(A * w) + c / 2 * (G * w ^ 3) - -Aψ =
            (-1) * ((A - Aψ) + (A - m) * (w - 1) + m * (w - 1 - c / 2 * y1)) +
              c / 2 * ((G - m * y1) * w ^ 3) + c / 2 * m * (y1 * (w ^ 3 - 1)) :=
        fun A Aψ G Pv w y1 ↦ by ring
      rw [key ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P)) x) ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x)
          ((∂[(0 : Fin 2)] P) x) 0 (inverseFactor c x) (x 1),
        key ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P)) z) ((∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) z)
          ((∂[(0 : Fin 2)] P) z) 0 (inverseFactor c z) (z 1)]
      refine (abs_increment_strain_le (σ := -1) (by norm_num) (hHinc 1 0) (hAinc 1 0) hAz10
        hwx1 hwinc heinc' hγinc hGz hwx0 hwx2 hwz0 hwz2 hw3x hx1t hz1r hc.le hc1 hr0.le hr1 ht0
        hrh hrt hr2t (by positivity) hKH0 hE0 hN0 hN'0 hM₃ hcM₃ hcN hcN' hc2m).trans
        (hfin _ ?_)
      rw [hC₀]; linarith
    · rw [partialDeriv_rescaledVelocity_one hc hφ2 hxR 0,
        partialDeriv_rescaledVelocity_one hc hφ2 hzR 0, hp1 0 x, hp1 0 z,
        partialDeriv_inverseFactor hrx 0, partialDeriv_inverseFactor hrz 0]
      simp only [zero_ne_one, ite_false, ite_true, mul_zero, add_zero, sub_zero]
      have key : ∀ (A Aψ w : ℝ), A * w - Aψ = 1 * ((A - Aψ) + A * (w - 1)) :=
        fun A Aψ w ↦ by ring
      rw [key ((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P)) x) ((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x)
          (inverseFactor c x),
        key ((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P)) z) ((∂[(0 : Fin 2)] (∂[(0 : Fin 2)] ψ)) z)
          (inverseFactor c z)]
      refine (abs_increment_diag_le (σ := 1) (by norm_num) (hHinc 0 0) (hAinc 0 0) hAz00 hwx1 hwinc
        hc.le hc1 hr0.le hr1 ht0 hrh hrt (by positivity) hKH0 hE0 hN0 hM₃ hcM₃ hcN).trans
        (hfin _ ?_)
      rw [hC₀]; linarith
  have case1 : |((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 0) x) -
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) z -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 0) z)| ≤
        C₀ * E * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) ∧
      |((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 1) x -
          (if (1 : Fin 2) = 0 then 0 else c * m * x 1)) -
        ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) z -
          (∂[(1 : Fin 2)] fun y ↦ planarStreamVelocity ψ y 1) z -
          (if (1 : Fin 2) = 0 then 0 else c * m * z 1))| ≤
        C₀ * E * r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by
    constructor
    · rw [partialDeriv_rescaledVelocity_zero hc hφ2 hxR 1,
        partialDeriv_rescaledVelocity_zero hc hφ2 hzR 1, hp0 1 x, hp0 1 z,
        partialDeriv_inverseFactor hrx 1, partialDeriv_inverseFactor hrz 1]
      simp only [ite_true]
      have key : ∀ (A Aψ B Pv w : ℝ),
          -(A * w + B * (c / 2 * w ^ 3)) + c / 2 * (B * w ^ 3 + Pv * (3 * w ^ 2 *
            (c / 2 * w ^ 3))) - -Aψ =
            (-1) * ((A - Aψ) + A * (w - 1)) + 3 * c ^ 2 / 4 * (Pv * w ^ 5) :=
        fun A Aψ B Pv w ↦ by ring
      rw [key ((∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P)) x) ((∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x)
          ((∂[(1 : Fin 2)] P) x) (P x) (inverseFactor c x),
        key ((∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P)) z) ((∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) z)
          ((∂[(1 : Fin 2)] P) z) (P z) (inverseFactor c z)]
      have hd := abs_increment_diag_le (σ := -1) (by norm_num) (hHinc 1 1) (hAinc 1 1) hAz11
        hwx1 hwinc hc.le hc1 hr0.le hr1 ht0 hrh hrt (by positivity) hKH0 hE0 hN0 hM₃ hcM₃ hcN
      have hq := abs_increment_quartic_le (Vx := P x) (Vz := P z) (m := m) (x0 := x 0)
        (x1 := x 1) (z0 := z 0) (z1 := z 1) (πx := P x - m * (x 0 * x 1))
        (πz := P z - m * (z 0 * z 1)) (by ring) (by ring) hπinc hπz hxz01 hz01 hwx0 hwx2 hwz0
        hwz2 hwinc hc.le hc1 hr0.le hr1 ht0 hrt hr2t hE0 hN'0 hcN' hc2m
      set A₁ := (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P)) x
      set A₂ := (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P)) z
      set B₁ := (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x
      set B₂ := (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) z
      have e : (-1 * (A₁ - B₁ + A₁ * (inverseFactor c x - 1)) +
            3 * c ^ 2 / 4 * (P x * inverseFactor c x ^ 5)) -
          (-1 * (A₂ - B₂ + A₂ * (inverseFactor c z - 1)) +
            3 * c ^ 2 / 4 * (P z * inverseFactor c z ^ 5)) =
          (-1 * (A₁ - B₁ + A₁ * (inverseFactor c x - 1)) -
            -1 * (A₂ - B₂ + A₂ * (inverseFactor c z - 1))) +
          (3 * c ^ 2 / 4 * (P x * inverseFactor c x ^ 5) -
            3 * c ^ 2 / 4 * (P z * inverseFactor c z ^ 5)) := by ring
      rw [e]
      refine ((abs_add_le _ _).trans (add_le_add hd hq)).trans ?_
      rw [← add_mul, ← add_mul]
      refine hfin _ ?_
      rw [hC₀]; linarith
    · rw [partialDeriv_rescaledVelocity_one hc hφ2 hxR 1,
        partialDeriv_rescaledVelocity_one hc hφ2 hzR 1, hp1 1 x, hp1 1 z,
        partialDeriv_inverseFactor hrx 1, partialDeriv_inverseFactor hrz 1]
      simp only [one_ne_zero, ite_false, ite_true]
      have key : ∀ (A Aψ G w y1 : ℝ),
          A * w + G * (c / 2 * w ^ 3) - Aψ - c * m * y1 =
            1 * ((A - Aψ) + (A - m) * (w - 1) + m * (w - 1 - c / 2 * y1)) +
              c / 2 * ((G - m * y1) * w ^ 3) + c / 2 * m * (y1 * (w ^ 3 - 1)) :=
        fun A Aψ G w y1 ↦ by ring
      rw [key ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P)) x) ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x)
          ((∂[(0 : Fin 2)] P) x) (inverseFactor c x) (x 1),
        key ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] P)) z) ((∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ψ)) z)
          ((∂[(0 : Fin 2)] P) z) (inverseFactor c z) (z 1)]
      refine (abs_increment_strain_le (σ := 1) (by norm_num) (hHinc 0 1) (hAinc 0 1) hAz01
        hwx1 hwinc heinc' hγinc hGz hwx0 hwx2 hwz0 hwz2 hw3x hx1t hz1r hc.le hc1 hr0.le hr1 ht0
        hrh hrt hr2t (by positivity) hKH0 hE0 hN0 hN'0 hM₃ hcM₃ hcN hcN' hc2m).trans
        (hfin _ ?_)
      rw [hC₀]; linarith
  fin_cases k
  · exact case0
  · exact case1

/-- **The increments of the velocity remainder near the origin**, Part I, Section 6.4.9: there
are `ν > 0` and `C` such that under the hypotheses of
`exists_rescaledVelocity_sub_planarStreamVelocity_expansion` and the Hessian increments
`|D²ψ(x) - D²ψ(z)| ≤ M₃ |x|^{1/2} |x - z|^{1/2}` of the planar stream for
`32 |x - z| ≤ |x| < 1`, at points `x`, `z` of the open upper half-plane with `|x| < 1/4` and
`32 |x - z| ≤ |x|` the entries `∂ₖ(u - ∇^⊥ψ)₀` and `∂ₖ(u - ∇^⊥ψ)₁ - δₖ₁ C_l m x₁` (the gradient of
`u - ∇^⊥ψ - (0, (C_l m/2) x₁²)`) have increments at most `C E |x|^{3/2} |x - z|^{1/2}`,
`E = M_D + C_l (M₂ + M₃ + M_D)`, `m = φ_xy(0)`: the strain mode has a constant gradient and drops
out, while the quadratic term must be subtracted.

It matters because the weights `ψ₂, ψ₃` are of size `|x|^{-5/2}` at the origin, so a Hölder
bound without the factor `|x|^{3/2}` would not be enough there. Proof: the Hessian increment of
`P - ψ` is that of the potential of `Ω - f` plus that of `Ψ₂`; the other terms are increments of
products with `r^{-1/2}`, bounded with the Taylor data of the near stream at `x` and at `z`. -/
theorem exists_rescaledVelocity_sub_planarStreamVelocity_increment :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ ⦃c S M MD M₂ M₃ : ℝ⦄ ⦃f φ ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S f φ → c * (1 + S) < ν → 0 ≤ M →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
      (∀ y : ℝ^2, 0 < y 1 → |f y| ≤ M * ‖y‖) →
      IsSource (fun z ↦ mainSource c f φ z - f z) MD →
      IsHalfPlaneStream f ψ → 0 ≤ M₂ → 0 ≤ M₃ →
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2, |(∂[l] (∂[k] ψ)) y| ≤ M₂) →
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k l : Fin 2,
        |(∂[l] (∂[k] ψ)) y - (if k = l then 0 else mixedDerivAtOrigin ψ)| ≤ 2 * M₃ * ‖y‖) →
      (∀ y : ℝ^2, 0 < y 1 → ‖y‖ < 1 → ∀ k : Fin 2,
        |(∂[k] ψ) y - mixedDerivAtOrigin ψ * (if k = 0 then y 1 else y 0)| ≤
          4 * M₃ * ‖y‖ ^ 2) →
      (∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ k l : Fin 2,
        |(∂[l] (∂[k] ψ)) x - (∂[l] (∂[k] ψ)) z| ≤
          M₃ * ‖x‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ)) →
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ < 1 / 4 → 32 * ‖x - z‖ ≤ ‖x‖ → ∀ k : Fin 2,
        |((∂[k] fun y ↦ rescaledVelocity c φ y 0) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y 0) x) -
            ((∂[k] fun y ↦ rescaledVelocity c φ y 0) z -
              (∂[k] fun y ↦ planarStreamVelocity ψ y 0) z)| ≤
          C * (MD + c * (M₂ + M₃ + MD)) * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        |((∂[k] fun y ↦ rescaledVelocity c φ y 1) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y 1) x -
              (if k = 0 then 0 else c * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * x 1)) -
            ((∂[k] fun y ↦ rescaledVelocity c φ y 1) z -
              (∂[k] fun y ↦ planarStreamVelocity ψ y 1) z -
              (if k = 0 then 0 else c * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 * z 1))| ≤
          C * (MD + c * (M₂ + M₃ + MD)) * ‖x‖ ^ (3 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨νW, CW, hνW, -, hCW, hW⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨CΦ, hCΦ, hΦT⟩ := exists_abs_partialDeriv_quadrantPotential_sub_le
  obtain ⟨CH, hCH, hH⟩ := exists_hessian_expansion
  obtain ⟨CI, hCI, hI⟩ := exists_abs_hessian_quadrantPotential_sub_le
  set KH : ℝ := CI + 201 with hKH
  set KN : ℝ := 69 + CH with hKN
  set KN' : ℝ := 71 + CΦ with hKN'
  set C₀ : ℝ := 2 * KH + 1 + 24 * KN + 4128 * KN' + 70000 with hC₀
  have hKH0 : 0 ≤ KH := by positivity
  have hKN0 : 0 ≤ KN := by positivity
  have hKN'0 : 0 ≤ KN' := by positivity
  refine ⟨min νW (1 / 512), C₀, lt_min hνW (by norm_num), by positivity,
    fun c S M MD M₂ M₃ f φ ψ hS hcS hM0 hw2 hlin hD hψ hM₂ hM₃ h2 hT2 hT1 hH3 x z hx1 hz1 hx hxz
      k ↦ ?_⟩
  obtain ⟨-, hmb, hT⟩ := nearStream_taylor hCW hCΦ hCH hW hΦT hH hS hcS hM0 hw2 hlin hD hψ hM₃
    h2 hT2 hT1
  have hc := hS.scale_pos
  have hc512 : c < 1 / 512 := by
    have h1 : c * 1 ≤ c * (1 + S) := mul_le_mul_of_nonneg_left (by linarith [hS.one_le]) hc.le
    linarith [hcS.trans_le (min_le_right _ _)]
  have hc1 : c ≤ 1 := by linarith
  have hφ2 := hS.stream.contDiff
  have hMD := hD.nonneg
  set P := nearStream c φ with hPdef
  set m := (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 with hm
  set E := MD + c * (M₂ + M₃ + MD) with hE
  set r := ‖x‖ with hr
  set t := ‖x - z‖ with ht
  set W := r ^ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) with hWdef
  have hr0 : 0 < r := norm_pos_iff.2 (fun h0 ↦ by rw [h0] at hx1; simp at hx1)
  have ht0 : 0 ≤ t := norm_nonneg _
  have htr : t ≤ r := by linarith
  have hzr : ‖z‖ ≤ r + t := by
    have := norm_le_norm_add_norm_sub' z x
    rw [norm_sub_rev] at this
    linarith
  have hz2 : ‖z‖ < 2 * r := by linarith
  have hx' : ‖x‖ < 1 := by linarith
  have hz' : ‖z‖ < 1 := by linarith
  have hrt : r * t ≤ W := mul_le_rpow_mul_rpow_of_le hr0.le ht0 htr
  have hr2t : r ^ 2 * t ≤ W := by
    have : r ^ 2 ≤ r := by nlinarith
    exact (mul_le_mul_of_nonneg_right this ht0).trans hrt
  have hrh : r * (r ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) = W := by
    rw [hWdef, ← mul_assoc, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hr0,
      Real.rpow_one]
  have hE0 : 0 ≤ E := by positivity
  have hsq0 : 0 ≤ r ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by positivity
  have eE : E = MD + c * M₂ + c * M₃ + c * MD := by rw [hE]; ring
  have hcM₂ : 0 ≤ c * M₂ := mul_nonneg hc.le hM₂
  have hcMD : 0 ≤ c * MD := mul_nonneg hc.le hMD
  have hcM₃' : 0 ≤ c * M₃ := mul_nonneg hc.le hM₃
  have hcM₃ : c * M₃ ≤ E := by linarith
  have hMDE : MD ≤ E := by linarith
  have hcm : c * |m| ≤ 67 * E := by
    have h1 : c * |m| ≤ c * (M₂ + 66 * MD) := mul_le_mul_of_nonneg_left hmb hc.le
    have h2 : c * (66 * MD) ≤ 66 * MD := mul_le_of_le_one_left (by positivity) hc1
    have e : c * (M₂ + 66 * MD) = c * M₂ + c * (66 * MD) := by ring
    linarith
  have hc2m : c ^ 2 * |m| ≤ 67 * E := by
    have : c ^ 2 * |m| ≤ c * |m| := by
      rw [sq, mul_assoc]; exact mul_le_of_le_one_left (by positivity) hc1
    linarith
  set N := 2 * M₃ + CH * MD + c ^ 2 * |m| with hN
  set N' := 4 * M₃ + CΦ * MD + c ^ 2 * |m| with hN'
  have hN0 : 0 ≤ N := by positivity
  have hN'0 : 0 ≤ N' := by positivity
  have hc3m : c * (c ^ 2 * |m|) ≤ 67 * E :=
    (mul_le_of_le_one_left (by positivity) hc1).trans hc2m
  have hcN : c * N ≤ KN * E := by
    have h1 : c * (CH * MD) ≤ CH * E :=
      (mul_le_of_le_one_left (by positivity) hc1).trans (mul_le_mul_of_nonneg_left hMDE hCH)
    have e : c * N = 2 * (c * M₃) + c * (CH * MD) + c * (c ^ 2 * |m|) := by rw [hN]; ring
    have e' : KN * E = 69 * E + CH * E := by rw [hKN]; ring
    rw [e, e']; linarith
  have hcN' : c * N' ≤ KN' * E := by
    have h1 : c * (CΦ * MD) ≤ CΦ * E :=
      (mul_le_of_le_one_left (by positivity) hc1).trans (mul_le_mul_of_nonneg_left hMDE hCΦ)
    have e : c * N' = 4 * (c * M₃) + c * (CΦ * MD) + c * (c ^ 2 * |m|) := by rw [hN']; ring
    have e' : KN' * E = 71 * E + CΦ * E := by rw [hKN']; ring
    rw [e, e']; linarith
  -- the Taylor data of the near stream at `x` and `z`
  obtain ⟨hHx, -⟩ := hT x hx1 hx'
  obtain ⟨hHz, -, hAz, hBz, hPz⟩ := hT z hz1 hz'
  obtain ⟨hHinc, hAinc⟩ := nearStream_hessian_increment hCI hE0 hMDE hc2m hx' hz' hz2.le hrt
    hWdef hHx hHz (fun i j ↦ hI hD x z hx1 hz1 hx'.le hxz i j) (hH3 x z hx1 hz1 hx' hxz)
  obtain ⟨hγinc, hπinc⟩ := abs_taylorRemainder_sub_le (contDiff_nearStream hc hφ2) hN0 hN'0
    (by linarith) (fun y h1 h2 ↦ (hT y h1 h2).2.2.1) (fun y h1 h2 ↦ (hT y h1 h2).2.2.2.1) hx1 hz1
    (by linarith) hz2
  exact rescaledVelocity_increment_cases hPdef hc hc512 hφ2 hx1 hz1 hx hr0 hz2 hWdef hrt hr2t
    hrh hsq0 hC₀ hKH0 hKN0 hKN'0 hE0 hM₃ hcM₃ hN0 hN'0 hcN hcN' hc2m hHinc hAinc hγinc hπinc
    hAz hBz hPz k

end Euler.BoundaryBlowup
