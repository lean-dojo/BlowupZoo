/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.DifferenceQuotient
public import NavierStokes.Nonuniqueness.Exact.Regularity.Induction
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PDE.Analysis.ENNReal.Basic
import PDE.Analysis.MeasureTheory.Lp.EuclideanFields
import PDE.Analysis.MeasureTheory.Lp.Products
import PDE.Analysis.MeasureTheory.Lp.WeightedL2
import PDE.Analysis.MeasureTheory.LpNorm
import PDE.FDeriv.PartialDeriv.Transforms
import PDE.Parabolic.Heat.WholeSpace.GaussianFlowDerivative
import PDE.Spaces.Sobolev.Approximation.Density.SmoothFields
import PDE.Spaces.Sobolev.Calculus.Slicing.TopOrderAssembly
import PDE.Spaces.Sobolev.Inequalities.Ladyzhenskaya.WholeSpace
import PDE.Spaces.Sobolev.Inequalities.Sobolev.FirstOrder.ThreeDimensionalProduct
import PDE.Spaces.Sobolev.Inequalities.Sobolev.Sharp.ThreeDimensional
import Upstream.PDEAtlas.Analysis.MeasureTheory.Integral
import Upstream.PDEAtlas.Analysis.MeasureTheory.LpNorm
import Upstream.PDEAtlas.Analysis.Scalar.Inequalities.Young
import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.DifferenceQuotient.ForwardDifference

/-!
# The base case: `U_near ∈ H²` from the bound of the right side of (2.14)

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 12:

> We next estimate the right-hand side uniformly in `h`. […] Inserting these bounds into (2.14)
> and absorbing the gradient term, we obtain
> `sup_{0<h<1} ‖D_h∇u‖²_{L²} ≤ C_{b,F} (1 + ‖u‖⁶_{H¹})`, `ℓ = 1, 2, 3`.
> Since `D_h∇u → ∂_ℓ∇u` in distributions as `h ↓ 0`, weak compactness in `L²` implies
> `∂_ℓ∇u ∈ L²` for each `ℓ`. Thus `u = U_near ∈ H²(ℝ³)`, completing the base case of the
> induction.

Here `u = U_near`, `b = U_far`, `W = u + b`, `V = D_h u`, `B_h = D_h b`.

## Motivation

The induction on `k` for `U_near ∈ Hᵏ` starts at `k = 2`, because the nonlinear estimate (2.13)
needs `H²(ℝ³) ⊂ L^∞`. Why is `U_near` in `H²`, and how large are its second derivatives?

## The idea

The identity (2.14) reads `‖∇V‖² + ¼ ‖V‖² = R`. Each of the four terms of `R` is bounded as on
p. 12, with `‖V‖_{L²} ≤ ‖∂_ℓ u‖_{L²}` and the bounds of `b` and `B_h` that do not depend on
`h`. The only term that is not of lower order is the near–near interaction
`⟨(V·∇)u, V⟩ ≤ ‖∇u‖ ‖V‖²_{L⁴}`. The three-dimensional Gagliardo–Nirenberg inequality
`‖V‖²_{L⁴} ≲ ‖V‖^{1/2}_{L²} ‖∇V‖^{3/2}_{L²}` and `‖V‖_{L²} ≤ ‖u‖_{H¹}` bound it by a multiple
of `‖u‖^{3/2} ‖∇V‖^{3/2}`, and Young's inequality by `½ ‖∇V‖² + C ‖u‖⁶`. The term `½ ‖∇V‖²` is
absorbed on the left.

## Main results

* `exists_lpNorm_partialDeriv_forwardDifference_farField_le` (scope: all `Ū` with the profile
  clauses of Assumption 1; one constant for all directions and all `h ≠ 0`): `∇B_h` is bounded
  in `L²` and in `L³`.
* `abs_half_sum_integral_shift_gradient_mul_le`,
  `exists_abs_sum_integral_forwardDifference_forcing_mul_le`,
  `exists_abs_sum_integral_shift_mul_partialDeriv_forwardDifference_mul_le`,
  `exists_abs_sum_integral_convection_le` (scope: all `u ∈ H¹(ℝ³)³`, all directions, all
  `h ≠ 0`; the constants depend on `U_far` only): the bounds of the four terms on the right of
  (2.14). No equation is used.
* `abs_integral_near_near_le` (all `u ∈ H¹(ℝ³)³`, all pairs of components, all `h`): Hölder's
  inequality for the near–near interaction `⟨(V·∇)u, V⟩`.
* `sum_abs_integral_near_near_le` (all `u ∈ H¹(ℝ³)³`, all directions, all `h ≠ 0`): the
  near–near interaction, "the only delicate term", is at most `½ ‖∇V‖² + (2187/32) ‖u‖⁶`.
* `exists_abs_integral_convection_sub_near_near_le` (all `u ∈ H¹(ℝ³)³`, all pairs of
  components): the other three parts of the fourth term.
* `exists_rhs_2_14_le` (all `u ∈ H¹(ℝ³)³`, all directions, all `h ≠ 0`; the constant depends
  on `U_far` only): the right side of (2.14) is at most
  `½ ‖∇V‖² + C (1 + ‖u‖⁶_{H¹})`.
* `exists_sum_integral_sq_gradient_differenceQuotient_le` (all `Ū` with the profile clauses of
  Assumption 1; one constant for all divergence-free `u ∈ H¹` with `U_far + u` a weak profile,
  all directions, all `h ≠ 0`): the printed bound
  `‖D_h∇u‖²_{L²} ≤ C_{b,F} (1 + ‖u‖⁶_{H¹})`.
* `exists_wkpSpace_two_nearField` (all such `u`): every component of `U_near` is in `H²(ℝ³)`.

## Readings

The bounds hold for every `h ≠ 0`; the paper takes `0 < h < 1`. Every pairing is a sum over
components. The first term and the near–near term are stated in the printed form. The second
term, the third term and the far part of the fourth are stated in powers of `‖u‖_{H¹}`, as
multiples of `‖u‖` and of `‖u‖ + ‖u‖²`; all of them are bounded by a multiple of `1 + ‖u‖⁶`.
In the proof of the third term each pair of components is bounded as printed, by
`(‖u‖_{L⁶} ‖∇B_h‖_{L³} + ‖b‖_{L^∞} ‖∇B_h‖_{L²}) ‖V‖_{L²}`.

The near–near term follows the printed chain
`‖∇u‖ ‖V‖²_{L⁴} ≲ ‖∇u‖ ‖V‖^{1/2} ‖∇V‖^{3/2} ≲ ‖u‖^{3/2} ‖∇V‖^{3/2} ≤ ½ ‖∇V‖² + C ‖u‖⁶`
("By Hölder, the three-dimensional Gagliardo–Nirenberg inequality, and the difference-quotient
bound for `V`") step by step, without real powers. The Gagliardo–Nirenberg inequality is used
in its eighth power, `27 ‖V_k‖⁸_{L⁴} ≤ ‖V_k‖²_{L²} ‖∇V_k‖⁶_{L²}` for each component. Young's
inequality with the exponents `4` and `4/3` is used in the form
`z⁴ ≤ a b³ ⟹ z ≤ a/4 + 3b/4`.

## Relations

Uses `energy_differenceQuotient_eq`, `exists_abs_farField_le`,
`SobolevSpace.GraphSpace.DifferenceQuotient.lpNorm_forwardDifference_le`,
`SobolevSpace.Inequalities.toReal_eLpNorm_four_pow_eight_le_H1`,
`SobolevSpace.Inequalities.eLpNorm_six_le_ofReal_mul_norm`,
`MeasureTheory.abs_integral_mul_mul_le_lpNorm`,
`PDE.Analysis.le_of_pow_four_le_mul_pow_three`,
`Stationary.integral_sq_representative_differenceQuotient_le` and
`exists_L2_weakDerivative_of_bounded_differenceQuotients_with_norm`. `exists_smooth_profile`
uses `exists_wkpSpace_two_nearField` as the base case of the induction
`exists_wkpSpace_nearField`.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Approximation
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped Topology InnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert ENNReal

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} (hP : ApproximateSolution.Profile Ubar A) {u : H}
  (hu : Stationary.divergenceCLM u = 0)
  (hweak : WeakProfileEquation (farField Ubar + Stationary.representative u))

/-! ### Real inequalities for the bound of (2.14) -/

/-- `x² ≤ 1 + x⁶`. -/
private theorem sq_le_one_add_pow_six (x : ℝ) : x ^ 2 ≤ 1 + x ^ 6 := by
  nlinarith [mul_nonneg (add_nonneg (sq_nonneg x) zero_le_one) (sq_nonneg (x ^ 2 - 1)),
    sq_nonneg (x ^ 2)]

/-- `x ≤ 1 + x⁶`. -/
private theorem le_one_add_pow_six (x : ℝ) : x ≤ 1 + x ^ 6 := by
  nlinarith [sq_le_one_add_pow_six x, sq_nonneg (x - 1), sq_nonneg (x ^ 3)]

/-- `M c N + (S N) c' N ≤ (M c + S c') (N + N²)` for nonnegative numbers. -/
private theorem far_shift_arith {M c c' S N : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (hS : 0 ≤ S) (hN : 0 ≤ N) :
    M * (c * N) + S * N * c' * N ≤ (M * c + S * c') * (N + N ^ 2) := by
  nlinarith [mul_nonneg (mul_nonneg hM hc) (sq_nonneg N), mul_nonneg (mul_nonneg hS hc') hN]

/-- `M N² + M d N + M N² ≤ M (2 + d) (N + N²)` for nonnegative numbers. -/
private theorem far_convection_arith {M d N : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hN : 0 ≤ N) :
    M * (N * N) + M * (d * N) + M * (N * N) ≤ M * (2 + d) * (N + N ^ 2) := by
  nlinarith [mul_nonneg hM hN, mul_nonneg (mul_nonneg hM hd) (sq_nonneg N)]

/-- The near–near interaction, in numbers. Let `x ≥ 0`, and let `n₀, n₁, n₂` (the `L⁴` norms
of the components of `V`) satisfy the Gagliardo–Nirenberg inequality `27 nₖ⁸ ≤ Aₖ Gₖ³` with
`Aₖ ≤ x²` and `Gₖ ≥ 0`, `G₀ + G₁ + G₂ = E`. Then `x (n₀ + n₁ + n₂)² ≤ E/2 + (2187/32) x⁶`. The
steps:
`(Σ nₖ)² ≤ 3 Σ nₖ²`, `(Σ nₖ²)⁴ ≤ 27 Σ nₖ⁸ ≤ x² E³`, and Young's inequality for
`z = 3 x Σ nₖ²`, which has `z⁴ ≤ 81 x⁶ E³`. -/
private theorem near_near_arith {x E : ℝ} {n A G : Fin 3 → ℝ} (hx : 0 ≤ x)
    (hG : ∀ k, 0 ≤ G k) (hA : ∀ k, A k ≤ x ^ 2) (hE : ∑ k, G k = E)
    (h : ∀ k, 27 * n k ^ 8 ≤ A k * G k ^ 3) :
    x * (∑ k, n k) ^ 2 ≤ 1 / 2 * E + 2187 / 32 * x ^ 6 := by
  rw [Fin.sum_univ_three] at hE ⊢
  have hE0 : 0 ≤ E := hE ▸ add_nonneg (add_nonneg (hG 0) (hG 1)) (hG 2)
  have hk : ∀ k, 27 * (n k ^ 2) ^ 4 ≤ x ^ 2 * G k ^ 3 := fun k ↦ by
    calc 27 * (n k ^ 2) ^ 4 = 27 * n k ^ 8 := by ring
      _ ≤ A k * G k ^ 3 := h k
      _ ≤ x ^ 2 * G k ^ 3 := mul_le_mul_of_nonneg_right (hA k) (pow_nonneg (hG k) 3)
  have hcube : G 0 ^ 3 + G 1 ^ 3 + G 2 ^ 3 ≤ E ^ 3 := by
    rw [← hE]
    nlinarith [mul_nonneg (sq_nonneg (G 0)) (hG 1), mul_nonneg (sq_nonneg (G 0)) (hG 2),
      mul_nonneg (sq_nonneg (G 1)) (hG 0), mul_nonneg (sq_nonneg (G 1)) (hG 2),
      mul_nonneg (sq_nonneg (G 2)) (hG 0), mul_nonneg (sq_nonneg (G 2)) (hG 1),
      mul_nonneg (mul_nonneg (hG 0) (hG 1)) (hG 2)]
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    positivity
  have hsq : (n 0 + n 1 + n 2) ^ 2 ≤ 3 * Q := by
    rw [hQ]
    nlinarith [sq_nonneg (n 0 - n 1), sq_nonneg (n 0 - n 2), sq_nonneg (n 1 - n 2)]
  have h1 : Q ^ 2 ≤ 3 * ((n 0 ^ 2) ^ 2 + (n 1 ^ 2) ^ 2 + (n 2 ^ 2) ^ 2) := by
    rw [hQ]
    nlinarith [sq_nonneg (n 0 ^ 2 - n 1 ^ 2), sq_nonneg (n 0 ^ 2 - n 2 ^ 2),
      sq_nonneg (n 1 ^ 2 - n 2 ^ 2)]
  have h2 : ((n 0 ^ 2) ^ 2 + (n 1 ^ 2) ^ 2 + (n 2 ^ 2) ^ 2) ^ 2 ≤
      3 * ((n 0 ^ 2) ^ 4 + (n 1 ^ 2) ^ 4 + (n 2 ^ 2) ^ 4) := by
    nlinarith [sq_nonneg ((n 0 ^ 2) ^ 2 - (n 1 ^ 2) ^ 2),
      sq_nonneg ((n 0 ^ 2) ^ 2 - (n 2 ^ 2) ^ 2), sq_nonneg ((n 1 ^ 2) ^ 2 - (n 2 ^ 2) ^ 2)]
  have hQ4 : Q ^ 4 ≤ x ^ 2 * E ^ 3 := by
    calc Q ^ 4 = (Q ^ 2) ^ 2 := by ring
      _ ≤ (3 * ((n 0 ^ 2) ^ 2 + (n 1 ^ 2) ^ 2 + (n 2 ^ 2) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg Q) h1 2
      _ = 9 * ((n 0 ^ 2) ^ 2 + (n 1 ^ 2) ^ 2 + (n 2 ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ 27 * (n 0 ^ 2) ^ 4 + 27 * (n 1 ^ 2) ^ 4 + 27 * (n 2 ^ 2) ^ 4 := by linarith
      _ ≤ x ^ 2 * G 0 ^ 3 + x ^ 2 * G 1 ^ 3 + x ^ 2 * G 2 ^ 3 :=
          add_le_add (add_le_add (hk 0) (hk 1)) (hk 2)
      _ = x ^ 2 * (G 0 ^ 3 + G 1 ^ 3 + G 2 ^ 3) := by ring
      _ ≤ x ^ 2 * E ^ 3 := mul_le_mul_of_nonneg_left hcube (sq_nonneg x)
  have hz : (3 * x * Q) ^ 4 ≤ 2187 / 8 * x ^ 6 * (2 / 3 * E) ^ 3 := by
    have e1 : (3 * x * Q) ^ 4 = 81 * x ^ 4 * Q ^ 4 := by ring
    have e2 : 2187 / 8 * x ^ 6 * (2 / 3 * E) ^ 3 = 81 * x ^ 4 * (x ^ 2 * E ^ 3) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hQ4 (by positivity)
  have hy := PDE.Analysis.le_of_pow_four_le_mul_pow_three (by positivity)
    (mul_nonneg (by norm_num) hE0) hz
  calc x * (n 0 + n 1 + n 2) ^ 2 ≤ x * (3 * Q) := mul_le_mul_of_nonneg_left hsq hx
    _ = 3 * x * Q := by ring
    _ ≤ 2187 / 8 * x ^ 6 / 4 + 3 * (2 / 3 * E) / 4 := hy
    _ = 1 / 2 * E + 2187 / 32 * x ^ 6 := by ring

/-- The arithmetic of the bound of the right side of (2.14), with `N = ‖u‖_{H¹}` and
`E = ‖∇V‖²`. If `|T₁| ≤ ½ N²`, `|T₂| ≤ C₂ N`, `|T₃| ≤ C₃ (N + N²)` and
`|T₄| ≤ C₄ (N + N²) + E/2 + (2187/32) N⁶` with nonnegative `C₂`, `C₃`, `C₄`, then
`T₁ + T₂ - T₃ - T₄ ≤ E/2 + (½ + C₂ + 2 C₃ + 2 C₄ + 2187/32) (1 + N⁶)`. -/
private theorem rhs_2_14_arith {N E T₁ T₂ T₃ T₄ C₂ C₃ C₄ : ℝ} (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) (h₁ : |T₁| ≤ 1 / 2 * N ^ 2) (h₂ : |T₂| ≤ C₂ * N)
    (h₃ : |T₃| ≤ C₃ * (N + N ^ 2))
    (h₄ : |T₄| ≤ C₄ * (N + N ^ 2) + (1 / 2 * E + 2187 / 32 * N ^ 6)) :
    T₁ + T₂ - T₃ - T₄ ≤
      1 / 2 * E + (1 / 2 + C₂ + 2 * C₃ + 2 * C₄ + 2187 / 32) * (1 + N ^ 6) := by
  have hP1 : N ≤ 1 + N ^ 6 := le_one_add_pow_six N
  have hP2 : N ^ 2 ≤ 1 + N ^ 6 := sq_le_one_add_pow_six N
  have e₁ := (abs_le.mp h₁).2
  have e₂ := (abs_le.mp h₂).2
  have e₃ := (abs_le.mp h₃).1
  have e₄ := (abs_le.mp h₄).1
  linarith [mul_le_mul_of_nonneg_left hP1 hC₂, mul_le_mul_of_nonneg_left hP1 hC₃,
    mul_le_mul_of_nonneg_left hP2 hC₃, mul_le_mul_of_nonneg_left hP1 hC₄,
    mul_le_mul_of_nonneg_left hP2 hC₄]

/-- If `E + X/4 = R`, `X ≥ 0` and `R ≤ E/2 + B`, then `E ≤ 2B`. -/
private theorem le_two_mul_of_add_eq_of_le {E X R B : ℝ} (hX : 0 ≤ X) (h : E + 1 / 4 * X = R)
    (hR : R ≤ 1 / 2 * E + B) : E ≤ 2 * B := by
  linarith

/-- A sum over `Fin 3` of terms bounded in absolute value by `c` is bounded by `3 c`. -/
private theorem abs_sum_le_three {a : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, |a i| ≤ c) :
    |∑ i, a i| ≤ 3 * c := by
  calc |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, c := Finset.sum_le_sum fun i _ ↦ h i
    _ = 3 * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- A double sum over `Fin 3` of terms bounded in absolute value by `c` is bounded by `9 c`. -/
private theorem abs_sum_sum_le_nine {a : Fin 3 → Fin 3 → ℝ} {c : ℝ} (h : ∀ i j, |a i j| ≤ c) :
    |∑ i, ∑ j, a i j| ≤ 9 * c := by
  have h1 : ∀ i, |∑ j, a i j| ≤ 3 * c := fun i ↦ abs_sum_le_three (h i)
  exact (abs_sum_le_three h1).trans_eq (by ring)

/-- A double sum over `Fin 3`: if `|aᵢⱼ| ≤ c + bᵢⱼ` for all `i`, `j`, then
`|Σᵢⱼ aᵢⱼ| ≤ 9 c + Σᵢⱼ bᵢⱼ`. -/
private theorem abs_sum_sum_le_nine_add {a b : Fin 3 → Fin 3 → ℝ} {c : ℝ}
    (h : ∀ i j, |a i j| ≤ c + b i j) : |∑ i, ∑ j, a i j| ≤ 9 * c + ∑ i, ∑ j, b i j := by
  have h1 : |∑ i, ∑ j, a i j| ≤ ∑ i, ∑ j, |a i j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have h2 : ∑ i, ∑ j, |a i j| ≤ ∑ i, ∑ j, (c + b i j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
  have h3 : ∑ i : Fin 3, ∑ j : Fin 3, (c + b i j) = 9 * c + ∑ i, ∑ j, b i j := by
    simp only [Fin.sum_univ_three]
    ring
  exact h1.trans (h2.trans_eq h3)

/-! ### Integrals of three factors -/

/-- A bounded factor in an integral of three factors: if `|f| ≤ M` at every point, then
`|∫ f g v| ≤ M ‖g‖_{L²} ‖v‖_{L²}`, and the integrand is integrable. -/
private theorem abs_integral_mul_mul_le_of_bound {f g v : ℝ^3 → ℝ} {M : ℝ}
    (hfm : AEStronglyMeasurable f volume) (hf : ∀ y, |f y| ≤ M) (hg : MemLp g 2 volume)
    (hv : MemLp v 2 volume) :
    Integrable (fun y ↦ f y * g y * v y) volume ∧
      |∫ y, f y * g y * v y| ≤ M * (lpNorm g 2 volume * lpNorm v 2 volume) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have hpt : ∀ᵐ y ∂(volume : Measure (ℝ^3)), ‖f y * g y‖ ≤ M * ‖g y‖ := .of_forall fun y ↦ by
    rw [norm_mul, Real.norm_eq_abs (f y)]
    exact mul_le_mul_of_nonneg_right (hf y) (norm_nonneg _)
  have hfg : AEStronglyMeasurable (fun y ↦ f y * g y) volume := hfm.mul hg.aestronglyMeasurable
  have m : MemLp (fun y ↦ f y * g y) 2 volume := hg.of_le_mul hfg hpt
  have h1 : lpNorm (fun y ↦ f y * g y) 2 volume ≤ M * lpNorm g 2 volume := by
    have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfg hpt 2
    have h' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at h'
    exact h'
  refine ⟨m.integrable_mul hv, (abs_integral_mul_le_lpNorm_two_mul_lpNorm_two m hv).trans ?_⟩
  calc lpNorm (fun y ↦ f y * g y) 2 volume * lpNorm v 2 volume
      ≤ M * lpNorm g 2 volume * lpNorm v 2 volume := mul_le_mul_of_nonneg_right h1 lpNorm_nonneg
    _ = M * (lpNorm g 2 volume * lpNorm v 2 volume) := mul_assoc _ _ _

/-! ### The norms of `u` and of `V = D_h u` against `‖u‖_{H¹}` -/

/-- Each entry of the weak gradient of `u` has norm at most `‖u‖_{H¹}`. -/
private theorem norm_gradientCLM_apply_le (u : H) (i j : Fin 3) :
    ‖Stationary.gradientCLM u i j‖ ≤ ‖u‖ :=
  ((PiLp.norm_apply_le (Stationary.gradientCLM u i) j).trans
    (PiLp.norm_apply_le (Stationary.gradientCLM u) i)).trans (Stationary.norm_gradientCLM_le u)

/-- The `L²` norm of the chosen representative of `∂ⱼuᵢ` is the norm of the entry of the weak
gradient. -/
private theorem lpNorm_gradientRepresentative_eq (u : H) (i j : Fin 3) :
    lpNorm (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume =
      ‖Stationary.gradientCLM u i j‖ := by
  have m : MemLp (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume :=
    Stationary.memLp_gradientRepresentative u i j
  have h1 : ‖Stationary.gradientCLM u i j‖ ^ 2 =
      ∫ y, Stationary.gradientRepresentative u y i j ^ 2 := by
    have h2 := Lp.norm_sq_eq_integral_sq (Stationary.gradientCLM u i j)
    simp only [domainMeasure, Measure.restrict_univ] at h2
    exact h2
  have e : lpNorm (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume ^ 2 =
      ‖Stationary.gradientCLM u i j‖ ^ 2 := m.integral_sq_eq_lpNorm_sq.symm.trans h1.symm
  exact le_antisymm ((pow_le_pow_iff_left₀ lpNorm_nonneg (norm_nonneg _) two_ne_zero).mp e.le)
    ((pow_le_pow_iff_left₀ (norm_nonneg _) lpNorm_nonneg two_ne_zero).mp e.ge)

/-- `‖∂ⱼuᵢ‖_{L²} ≤ ‖u‖_{H¹}`, for the chosen representative of the weak derivative. -/
private theorem lpNorm_gradientRepresentative_le (u : H) (i j : Fin 3) :
    lpNorm (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume ≤ ‖u‖ :=
  (lpNorm_gradientRepresentative_eq u i j).le.trans (norm_gradientCLM_apply_le u i j)

/-- "`‖V‖_{L²} ≤ ‖∂_ℓ u‖_{L²}`" (p. 11), for each component of `V = D_h u`. -/
private theorem lpNorm_representative_differenceQuotient_le_gradient (u : H) (l : Fin 3)
    {h : ℝ} (hh : h ≠ 0) (i : Fin 3) :
    lpNorm (fun y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y i) 2
      volume ≤ ‖Stationary.gradientCLM u i l‖ := by
  have m : MemLp (fun y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y i)
      2 volume :=
    (Stationary.memLp_representative (Stationary.differenceQuotient l h u)).eval_piLp i
  have h3 : lpNorm (fun y ↦
      Stationary.representative (Stationary.differenceQuotient l h u) y i) 2 volume ^ 2 ≤
      ‖Stationary.gradientCLM u i l‖ ^ 2 :=
    m.integral_sq_eq_lpNorm_sq.symm.trans_le
      (Stationary.integral_sq_representative_differenceQuotient_le l hh u i)
  exact (pow_le_pow_iff_left₀ lpNorm_nonneg (norm_nonneg _) two_ne_zero).mp h3

/-- "`‖V‖_{L²} ≤ ‖∂_ℓ u‖_{L²} ≤ ‖∇u‖_{L²}`" (p. 11): each component of `V = D_h u` has `L²`
norm at most `‖u‖_{H¹}`. -/
private theorem lpNorm_representative_differenceQuotient_le (u : H) (l : Fin 3) {h : ℝ}
    (hh : h ≠ 0) (i : Fin 3) :
    lpNorm (fun y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y i) 2
      volume ≤ ‖u‖ :=
  (lpNorm_representative_differenceQuotient_le_gradient u l hh i).trans
    (norm_gradientCLM_apply_le u i l)

/-- `Σᵢ ‖∂_ℓ uᵢ‖²_{L²} ≤ ‖∇u‖²_{L²}`. -/
private theorem sum_norm_gradientCLM_sq_le (u : H) (l : Fin 3) :
    ∑ i, ‖Stationary.gradientCLM u i l‖ ^ 2 ≤ ‖Stationary.gradientCLM u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.single_le_sum (f := fun j ↦ ‖Stationary.gradientCLM u i j‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)

/-- "Using `H¹ ↪ L⁶`" (p. 12), with one constant: every component of every `u ∈ H¹(ℝ³)³` is
in `L⁶`, with norm at most `S ‖u‖_{H¹}`. It is the function form of
`SobolevSpace.Inequalities.eLpNorm_six_le_ofReal_mul_norm`, the bound with the constant of Aubin
and Talenti, for the components of a field. -/
private theorem exists_lpNorm_six_representative_le :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (u : H) (j : Fin 3),
      MemLp (fun y ↦ Stationary.representative u y j) 6 volume ∧
        lpNorm (fun y ↦ Stationary.representative u y j) 6 volume ≤ S * ‖u‖ := by
  have hS : (0 : ℝ) ≤ 2 ^ (2 / 3 : ℝ) / (√3 * Real.pi ^ (2 / 3 : ℝ)) := by positivity
  refine ⟨_, hS, fun u j ↦ ?_⟩
  have hm := SobolevSpace.Inequalities.memLp_six_H1 (u j)
  simp only [domainMeasure, Measure.restrict_univ, ENNReal.ofReal_ofNat] at hm
  have h1 := SobolevSpace.Inequalities.eLpNorm_six_le_ofReal_mul_norm (u j)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (mul_nonneg hS (norm_nonneg _))] at h2
  exact ⟨hm, h2.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u j) hS)⟩

/-- The Gagliardo–Nirenberg inequality of the printed chain (p. 12; its second step without
the factor `‖∇u‖_{L²}`), `‖V‖²_{L⁴} ≲ ‖V‖^{1/2}_{L²} ‖∇V‖^{3/2}_{L²}`, for a component of
`V = D_h u` and in the eighth power: `27 ‖V_k‖⁸_{L⁴} ≤ ‖V_k‖²_{L²} (‖∇V_k‖²_{L²})³`. PDEAtlas
has it as the gradient form of Ladyzhenskaya's inequality
(`SobolevSpace.Inequalities.toReal_eLpNorm_four_pow_eight_le_H1`). -/
private theorem lpNorm_four_pow_eight_differenceQuotient_le (u : H) (l : Fin 3) (h : ℝ)
    (k : Fin 3) :
    27 * lpNorm (fun y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k) 4
        volume ^ 8 ≤
      (∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y k ^ 2) *
        (∑ l', ∫ y, Stationary.gradientRepresentative
          (Stationary.differenceQuotient l h u) y k l' ^ 2) ^ 3 := by
  have h1 := SobolevSpace.Inequalities.toReal_eLpNorm_four_pow_eight_le_H1
    (Stationary.differenceQuotient l h u k)
  have hX : ‖wkpBaseCoordinateCLM (Stationary.differenceQuotient l h u k)‖ ^ 2 =
      ∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y k ^ 2 := by
    have h2 := Lp.norm_sq_eq_integral_sq
      (Stationary.massCLM (Stationary.differenceQuotient l h u) k)
    simp only [domainMeasure, Measure.restrict_univ] at h2
    exact h2
  have hT : (∑ l', ‖wkpCoordinateCLM (singleDerivIndex 3 l')
        (Stationary.differenceQuotient l h u k)‖ ^ 2) =
      ∑ l', ∫ y, Stationary.gradientRepresentative
        (Stationary.differenceQuotient l h u) y k l' ^ 2 := by
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have h2 := Lp.norm_sq_eq_integral_sq
      (Stationary.gradientCLM (Stationary.differenceQuotient l h u) k l')
    simp only [domainMeasure, Measure.restrict_univ] at h2
    exact h2
  rw [hX, hT] at h1
  exact h1

/-! ### The far field and its difference quotient -/

include hP in
/-- "`∇b ∈ H²`" (p. 11), in the form used: if the derivatives of `b = U_far` of every positive
order are in `Lᵖ`, then each `∂ⱼbᵢ` is in `Lᵖ` and is the base representative of a member of
`W^{1,p}(ℝ³)`. -/
private theorem exists_wkpSpace_partialDeriv_farField {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hmem : ∀ m, 1 ≤ m → MemLp (iteratedFDeriv ℝ m (farField Ubar)) p volume) (i j : Fin 3) :
    ∃ G : W^{1,p}(ℝ^3),
      baseRepresentative G =ᵐ[volume] (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) ∧
        MemLp (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) p volume := by
  have hb := contDiff_farField hP.contDiffOn
  have hbi : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ farField Ubar z i) :=
    Stationary.contDiff_component hb i
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) :=
    PDE.contDiff_top_partialDeriv hbi
  have hm : ∀ m : ℕ, MemLp (iteratedFDeriv ℝ m
      (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y)) p volume := fun m ↦
    (hmem (m + 1) (Nat.le_add_left 1 m)).of_le
      ((hd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).aestronglyMeasurable)
      (.of_forall fun x ↦
        (HeatEquation.WholeSpace.norm_iteratedFDeriv_partialDeriv_le hbi j m x).trans
          (PDE.norm_iteratedFDeriv_component_le hb i (m + 1) x))
  exact ⟨wkpOfContDiff _ hd fun m _ ↦ hm m, baseRepresentative_wkpOfContDiff _ _ _,
    (hm 0).of_le hd.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ norm_iteratedFDeriv_zero.ge)⟩

include hP in
/-- The bound of `∇B_h` in `Lᵖ`, uniform in `h`, for an exponent `p` for which the derivatives
of `b` of positive order are in `Lᵖ`: `‖∂ⱼ(D_h bᵢ)‖_{Lᵖ} ≤ ‖∂_ℓ∂ⱼbᵢ‖_{Lᵖ}`, since
`∂ⱼ(D_h bᵢ) = D_h(∂ⱼbᵢ)`. -/
private theorem exists_lpNorm_partialDeriv_forwardDifference_farField_le_of_memLp {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hmem : ∀ m, 1 ≤ m → MemLp (iteratedFDeriv ℝ m (farField Ubar)) p volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (l : Fin 3) (h : ℝ), h ≠ 0 → ∀ i j : Fin 3,
      MemLp (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) p volume ∧
        lpNorm (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) p volume ≤
          M := by
  choose G hG hGm using fun i j ↦ exists_wkpSpace_partialDeriv_farField hP hmem i j
  refine ⟨∑ i, ∑ j, ∑ l, ‖wkpCoordinateCLM (singleDerivIndex 3 l) (G i j)‖,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      norm_nonneg _, fun l h hh i j ↦ ?_⟩
  have hdiff : Differentiable ℝ (fun z ↦ farField Ubar z i) :=
    ((Stationary.contDiff_component (contDiff_farField hP.contDiffOn) i).of_le
      (by simp)).differentiable one_ne_zero
  have e : (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) =
      forwardDifference l h (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) :=
    funext fun y ↦ partialDeriv_forwardDifference hdiff j l h y
  rw [e]
  refine ⟨memLp_forwardDifference (hGm i j) l h, ?_⟩
  exact (lpNorm_forwardDifference_le hp (G i j) (hG i j) l hh).trans
    ((Finset.single_le_sum
      (f := fun l' ↦ ‖wkpCoordinateCLM (singleDerivIndex 3 l') (G i j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)).trans
      ((Finset.single_le_sum
        (f := fun j' ↦ ∑ l', ‖wkpCoordinateCLM (singleDerivIndex 3 l') (G i j')‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun i' ↦ ∑ j', ∑ l', ‖wkpCoordinateCLM (singleDerivIndex 3 l') (G i' j')‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ i))))

include hP in
/-- **"`‖B_h‖_{L^∞} + ‖∇B_h‖_{L² ∩ L³} ≤ C_b`, where `C_b` is independent of `h`"** (p. 11), the
part with the gradient: one constant bounds the `L²` norm and the `L³` norm of every
`∂ⱼ(D_h bᵢ)`, for every direction and every `h ≠ 0`, and these functions are in `L²` and in
`L³`. The part with `‖B_h‖_{L^∞}` is `exists_abs_farField_le`. -/
theorem exists_lpNorm_partialDeriv_forwardDifference_farField_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : Fin 3) (h : ℝ), h ≠ 0 → ∀ i j : Fin 3,
      (MemLp (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) 2 volume ∧
        lpNorm (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) 2 volume ≤
          C) ∧
      (MemLp (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) 3 volume ∧
        lpNorm (fun y ↦ ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y) 3 volume ≤
          C) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_lpNorm_partialDeriv_forwardDifference_farField_le_of_memLp hP
    (p := 2) (by simp) (farField_integrability hP.contDiffOn hP.divergenceFree
      hP.A_homogeneous hP.A_contDiffAt hP.farField).2.2.1
  obtain ⟨c₃, hc₃0, hc₃⟩ := exists_lpNorm_partialDeriv_forwardDifference_farField_le_of_memLp hP
    (p := 3) (by simp) fun m hm ↦
      (hasSymbolDecay_farField hP.contDiffOn hP.divergenceFree hP.A_homogeneous
        hP.A_contDiffAt hP.farField).memLp_iteratedFDeriv (contDiff_farField hP.contDiffOn) m (by
          have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
          simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
          push_cast
          linarith)
  exact ⟨c₂ + c₃, add_nonneg hc₂0 hc₃0, fun l h hh i j ↦
    ⟨⟨(hc₂ l h hh i j).1, (hc₂ l h hh i j).2.trans (le_add_of_nonneg_right hc₃0)⟩,
      ⟨(hc₃ l h hh i j).1, (hc₃ l h hh i j).2.trans (le_add_of_nonneg_left hc₂0)⟩⟩⟩

/-! ### The four terms of the right side of (2.14) -/

/-- **The first term of (2.14)** (p. 12), "bounded by `½ ‖∇u‖²_{L²}`":
`|½ ⟨τ_h ∂_ℓ u, V⟩| ≤ ½ ‖∇u‖²_{L²}`. Each component is bounded by the Cauchy–Schwarz
inequality, `‖τ_h ∂_ℓ uᵢ‖_{L²} = ‖∂_ℓ uᵢ‖_{L²}` and `‖Vᵢ‖_{L²} ≤ ‖∂_ℓ uᵢ‖_{L²}`, and
`Σᵢ ‖∂_ℓ uᵢ‖² ≤ ‖∇u‖²`. -/
theorem abs_half_sum_integral_shift_gradient_mul_le (u : H) (l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    |(1 / 2 : ℝ) * ∑ i, ∫ y,
        Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
          Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤
      1 / 2 * ‖Stationary.gradientCLM u‖ ^ 2 := by
  have hi : ∀ i, |∫ y, Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
      Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤
      ‖Stationary.gradientCLM u i l‖ ^ 2 := fun i ↦ by
    have mg : MemLp (fun y ↦ Stationary.gradientRepresentative u y i l) 2 volume :=
      Stationary.memLp_gradientRepresentative u i l
    have mτ : MemLp (fun y ↦
        Stationary.gradientRepresentative u (y + coordinateStep l h) i l) 2 volume :=
      mg.comp_measurePreserving (measurePreserving_add_right volume (coordinateStep l h))
    have mv : MemLp (fun y ↦
        Stationary.representative (Stationary.differenceQuotient l h u) y i) 2 volume :=
      (Stationary.memLp_representative (Stationary.differenceQuotient l h u)).eval_piLp i
    have e : lpNorm (fun y ↦
        Stationary.gradientRepresentative u (y + coordinateStep l h) i l) 2 volume =
        lpNorm (fun y ↦ Stationary.gradientRepresentative u y i l) 2 volume :=
      lpNorm_comp_add_right mg.aestronglyMeasurable (coordinateStep l h) 2
    refine (abs_integral_mul_le_lpNorm_two_mul_lpNorm_two mτ mv).trans ?_
    rw [e, lpNorm_gradientRepresentative_eq, sq]
    exact mul_le_mul_of_nonneg_left
      (lpNorm_representative_differenceQuotient_le_gradient u l hh i) (norm_nonneg _)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ hi i)).trans (sum_norm_gradientCLM_sq_le u l)) (by norm_num)

include hP in
/-- **The second term of (2.14)** (p. 12), "bounded by `‖∂_ℓ F‖_{L²} ‖∇u‖_{L²}`": there is a
constant `C`, which depends on the forcing `F` of `U_far` only, with
`|⟨D_h F, V⟩| ≤ C ‖u‖_{H¹}` for every direction and every `h ≠ 0`. Each component is bounded by
the Cauchy–Schwarz inequality, `‖D_h Fᵢ‖_{L²} ≤ ‖∂_ℓ Fᵢ‖_{L²}` and `‖Vᵢ‖_{L²} ≤ ‖u‖_{H¹}`. -/
theorem exists_abs_sum_integral_forwardDifference_forcing_mul_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (l : Fin 3) (h : ℝ), h ≠ 0 →
      |∑ i, ∫ y, forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
        Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤ C * ‖u‖ := by
  choose FV hFV using fun i ↦ exists_wkpSpace_forcing_farField hP 1 i
  obtain ⟨cF, hcF⟩ : ∃ c : ℝ,
    c = ∑ i, ∑ l, ‖wkpCoordinateCLM (singleDerivIndex 3 l) (FV i)‖ := ⟨_, rfl⟩
  have hcF0 : 0 ≤ cF :=
    hcF ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦ norm_nonneg _
  refine ⟨3 * cF, mul_nonneg (by norm_num) hcF0, fun u l h hh ↦ ?_⟩
  have hi : ∀ i, |∫ y, forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
      Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤ cF * ‖u‖ :=
    fun i ↦ by
      have hF2 : MemLp (fun y ↦ forcing (farField Ubar) y i) 2 volume :=
        memLp_two_of_baseRepresentative_ae_eq (FV i) (hFV i)
      have hDF2 : MemLp (forwardDifference l h (fun z ↦ forcing (farField Ubar) z i)) 2
          volume := memLp_forwardDifference hF2 l h
      have mv : MemLp (fun y ↦
          Stationary.representative (Stationary.differenceQuotient l h u) y i) 2 volume :=
        (Stationary.memLp_representative (Stationary.differenceQuotient l h u)).eval_piLp i
      have e1 : lpNorm (forwardDifference l h (fun z ↦ forcing (farField Ubar) z i)) 2
          volume ≤ cF := by
        rw [hcF]
        exact (lpNorm_forwardDifference_le (by simp) (FV i) (hFV i) l hh).trans
          ((Finset.single_le_sum
            (f := fun l' ↦ ‖wkpCoordinateCLM (singleDerivIndex 3 l') (FV i)‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)).trans
            (Finset.single_le_sum
              (f := fun i' ↦ ∑ l', ‖wkpCoordinateCLM (singleDerivIndex 3 l') (FV i')‖)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)))
      exact (abs_integral_mul_le_lpNorm_two_mul_lpNorm_two hDF2 mv).trans
        (mul_le_mul e1 (lpNorm_representative_differenceQuotient_le u l hh i) lpNorm_nonneg
          hcF0)
  exact (abs_sum_le_three hi).trans_eq (by ring)

include hP in
/-- **The third term of (2.14)** (p. 12): "`|⟨(τ_h W·∇)B_h, V⟩| ≤ (‖u‖_{L⁶} ‖∇B_h‖_{L³} +
‖b‖_{L^∞} ‖∇B_h‖_{L²}) ‖V‖_{L²}`". There is a constant `C`, which depends on `U_far` only, with
`|⟨(τ_h W·∇)B_h, V⟩| ≤ C (‖u‖_{H¹} + ‖u‖²_{H¹})` for every direction and every `h ≠ 0`.
Both parts are bounded as printed: the near part `⟨(τ_h u·∇)B_h, V⟩` by Hölder's inequality
with the exponents `(6, 3, 2)`, Sobolev's inequality `‖u‖_{L⁶} ≤ S ‖u‖_{H¹}` and the bound of
`∇B_h` in `L³`, the far part with the bounds of `b` and of `∇B_h` in `L²`. -/
theorem exists_abs_sum_integral_shift_mul_partialDeriv_forwardDifference_mul_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (l : Fin 3) (h : ℝ), h ≠ 0 →
      |∑ i, ∑ j, ∫ y,
        (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
          ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤
        C * (‖u‖ + ‖u‖ ^ 2) := by
  obtain ⟨M, hM0, hb0, -, -⟩ := exists_abs_farField_le hP
  obtain ⟨c, hc0, hc⟩ := exists_lpNorm_partialDeriv_forwardDifference_farField_le hP
  have := PDE.Analysis.holderTriple_six_three_two
  obtain ⟨S, hS0, hS⟩ := exists_lpNorm_six_representative_le
  refine ⟨9 * (M * c + S * c),
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hM0 hc0) (mul_nonneg hS0 hc0)),
    fun u l h hh ↦ ?_⟩
  have hij : ∀ i j, |∫ y,
      (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
        ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
        Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤
      (M * c + S * c) * (‖u‖ + ‖u‖ ^ 2) := fun i j ↦ by
    have mv : MemLp (fun y ↦
        Stationary.representative (Stationary.differenceQuotient l h u) y i) 2 volume :=
      (Stationary.memLp_representative (Stationary.differenceQuotient l h u)).eval_piLp i
    have mu6 : MemLp (fun y ↦ Stationary.representative u y j) 6 volume := (hS u j).1
    have mτu : MemLp (fun y ↦ Stationary.representative u (y + coordinateStep l h) j) 6
        volume :=
      mu6.comp_measurePreserving (measurePreserving_add_right volume (coordinateStep l h))
    have eτ : lpNorm (fun y ↦ Stationary.representative u (y + coordinateStep l h) j) 6
        volume = lpNorm (fun y ↦ Stationary.representative u y j) 6 volume :=
      lpNorm_comp_add_right mu6.aestronglyMeasurable (coordinateStep l h) 6
    have cb : Continuous fun y : ℝ^3 ↦ farField Ubar (y + coordinateStep l h) j :=
      (Stationary.contDiff_component (contDiff_farField hP.contDiffOn) j).continuous.comp
        (continuous_id.add continuous_const)
    obtain ⟨i1, b1⟩ := abs_integral_mul_mul_le_of_bound cb.aestronglyMeasurable
      (fun y ↦ hb0 j (y + coordinateStep l h)) (hc l h hh i j).1.1 mv
    obtain ⟨i2, b2⟩ := abs_integral_mul_mul_le_lpNorm mτu (hc l h hh i j).2.1 mv
    have hsplit : (∫ y,
        (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
          ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) =
        (∫ y, farField Ubar (y + coordinateStep l h) j *
          ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        ∫ y, Stationary.representative u (y + coordinateStep l h) j *
          ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Pi.add_apply, PiLp.add_apply]
      ring
    rw [hsplit]
    have hv2 := lpNorm_representative_differenceQuotient_le u l hh i
    have e1 := b1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hc l h hh i j).1.2 hv2 lpNorm_nonneg hc0) hM0)
    have e2 := b2.trans (mul_le_mul
      (mul_le_mul (eτ.le.trans (hS u j).2) (hc l h hh i j).2.2
        lpNorm_nonneg (mul_nonneg hS0 (norm_nonneg u)))
      hv2 lpNorm_nonneg (mul_nonneg (mul_nonneg hS0 (norm_nonneg u)) hc0))
    exact ((abs_add_le _ _).trans (add_le_add e1 e2)).trans
      (far_shift_arith hM0 hc0 hc0 hS0 (norm_nonneg u))
  exact (abs_sum_sum_le_nine hij).trans_eq (by ring)

/-- **The near–near interaction, Hölder's inequality** (p. 12):
"`|⟨(V·∇)u, V⟩| ≤ ‖∇u‖_{L²} ‖V‖²_{L⁴}`", for one pair of components and with the exponents
`(4, 4, 2)`: `|∫ Vⱼ Vᵢ ∂ⱼuᵢ| ≤ ‖∂ⱼuᵢ‖_{L²} ‖Vⱼ‖_{L⁴} ‖Vᵢ‖_{L⁴}`. -/
theorem abs_integral_near_near_le (u : H) (l : Fin 3) (h : ℝ) (i j : Fin 3) :
    |∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
        Stationary.representative (Stationary.differenceQuotient l h u) y i *
        Stationary.gradientRepresentative u y i j| ≤
      ‖Stationary.gradientCLM u i j‖ * (lpNorm (fun y ↦
          Stationary.representative (Stationary.differenceQuotient l h u) y j) 4 volume *
        lpNorm (fun y ↦
          Stationary.representative (Stationary.differenceQuotient l h u) y i) 4 volume) := by
  have m4 : ∀ k, MemLp (fun y ↦
      Stationary.representative (Stationary.differenceQuotient l h u) y k) 4 volume := fun k ↦
    SobolevSpace.Inequalities.memLp_four_H1 (Stationary.differenceQuotient l h u k)
  have mg : MemLp (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume :=
    Stationary.memLp_gradientRepresentative u i j
  have h1 := (abs_integral_mul_mul_le_lpNorm (m4 j) (m4 i) mg).2
  rw [lpNorm_gradientRepresentative_eq u i j] at h1
  exact h1.trans_eq (mul_comm _ _)

/-- **The near–near interaction** (p. 12), "the only delicate term":
"`|⟨(V·∇)u, V⟩| ≤ ‖∇u‖_{L²} ‖V‖²_{L⁴} ≲ ‖∇u‖_{L²} ‖V‖^{1/2}_{L²} ‖∇V‖^{3/2}_{L²}`", then
`‖V‖_{L²} ≤ ‖u‖_{H¹}` and Young's inequality. For every `u ∈ H¹(ℝ³)³`, every direction and
every `h ≠ 0`, summed over the nine pairs of components,

`Σᵢⱼ |∫ Vⱼ Vᵢ ∂ⱼuᵢ| ≤ ½ ‖∇V‖²_{L²} + (2187/32) ‖u‖⁶_{H¹}`.

The steps are those of the paper, "By Hölder, the three-dimensional Gagliardo–Nirenberg
inequality, and the difference-quotient bound for `V`": Hölder's inequality
(`abs_integral_near_near_le`); the Gagliardo–Nirenberg inequality, in its eighth power
`27 ‖V_k‖⁸_{L⁴} ≤ ‖V_k‖²_{L²} ‖∇V_k‖⁶_{L²}`, with `‖V_k‖_{L²} ≤ ‖u‖_{H¹}`; and Young's
inequality with the exponents `4` and `4/3`, in the form `z⁴ ≤ a b³ ⟹ z ≤ a/4 + 3b/4`. No
real power is used. -/
theorem sum_abs_integral_near_near_le (u : H) (l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    ∑ i, ∑ j, |∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
        Stationary.representative (Stationary.differenceQuotient l h u) y i *
        Stationary.gradientRepresentative u y i j| ≤
      1 / 2 * (∑ i', ∑ j', ∫ y, Stationary.gradientRepresentative
        (Stationary.differenceQuotient l h u) y i' j' ^ 2) + 2187 / 32 * ‖u‖ ^ 6 := by
  have h1 : ∑ i, ∑ j,
      |∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
        Stationary.representative (Stationary.differenceQuotient l h u) y i *
        Stationary.gradientRepresentative u y i j| ≤
      ‖u‖ * (∑ k, lpNorm (fun y ↦
        Stationary.representative (Stationary.differenceQuotient l h u) y k) 4 volume) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (abs_integral_near_near_le u l h i j).trans
        (mul_le_mul_of_nonneg_right (norm_gradientCLM_apply_le u i j)
          (mul_nonneg lpNorm_nonneg lpNorm_nonneg))).trans_eq ?_
    simp only [Fin.sum_univ_three]
    ring
  exact h1.trans (near_near_arith
    (A := fun k ↦ ∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y k ^ 2)
    (G := fun k ↦ ∑ l', ∫ y, Stationary.gradientRepresentative
      (Stationary.differenceQuotient l h u) y k l' ^ 2)
    (norm_nonneg u)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ (Stationary.integral_sq_representative_differenceQuotient_le l hh u k).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_gradientCLM_apply_le u k l) 2))
    rfl fun k ↦ lpNorm_four_pow_eight_differenceQuotient_le u l h k)

include hP in
/-- **The far terms of `⟨((V + B_h)·∇)W, V⟩`** (p. 12): "the terms `⟨(V·∇)b, V⟩` and
`⟨(B_h·∇)W, V⟩` are controlled by `‖∇b‖_{L^∞} ‖V‖²_{L²} + ‖B_h‖_{L^∞} (‖∇u‖_{L²} +
‖∇b‖_{L²}) ‖V‖_{L²}`". For one pair of components, the integral of
`(Vⱼ + B_{h,j}) (∂ⱼbᵢ + ∂ⱼuᵢ) Vᵢ` minus the near–near integral of `Vⱼ Vᵢ ∂ⱼuᵢ` is bounded by
`C (‖u‖_{H¹} + ‖u‖²_{H¹})`, with a constant that depends on `U_far` only, for every direction
and every `h ≠ 0`. -/
theorem exists_abs_integral_convection_sub_near_near_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (l : Fin 3) (h : ℝ), h ≠ 0 → ∀ i j : Fin 3,
      |(∫ y, (Stationary.representative (Stationary.differenceQuotient l h u) y j +
              forwardDifference l h (fun z ↦ farField Ubar z j) y) *
            (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
            Stationary.representative (Stationary.differenceQuotient l h u) y i) -
          ∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
            Stationary.representative (Stationary.differenceQuotient l h u) y i *
            Stationary.gradientRepresentative u y i j| ≤ C * (‖u‖ + ‖u‖ ^ 2) := by
  obtain ⟨M, hM0, -, hb1, hB⟩ := exists_abs_farField_le hP
  have hGm : ∀ i j : Fin 3,
      MemLp (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) 2 volume := fun i j ↦ by
    obtain ⟨_, -, hm⟩ := exists_wkpSpace_partialDeriv_farField hP (p := 2)
      (farField_integrability hP.contDiffOn hP.divergenceFree hP.A_homogeneous
        hP.A_contDiffAt hP.farField).2.2.1 i j
    exact hm
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ∑ i, ∑ j,
    lpNorm (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) 2 volume := ⟨_, rfl⟩
  have hd0 : 0 ≤ d :=
    hd ▸ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ lpNorm_nonneg
  have hdle : ∀ i j, lpNorm (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) 2 volume ≤ d :=
    fun i j ↦ by
      rw [hd]
      exact (Finset.single_le_sum
        (f := fun j' ↦ lpNorm (fun y ↦ ∂[j'] (fun z ↦ farField Ubar z i) y) 2 volume)
        (fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ j)).trans
        (Finset.single_le_sum
          (f := fun i' ↦ ∑ j', lpNorm (fun y ↦ ∂[j'] (fun z ↦ farField Ubar z i') y) 2 volume)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg) (Finset.mem_univ i))
  refine ⟨M * (2 + d), mul_nonneg hM0 (by linarith), fun u l h hh i j ↦ ?_⟩
  have hbc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ farField Ubar z k) := fun k ↦
    Stationary.contDiff_component (contDiff_farField hP.contDiffOn) k
  have mv : ∀ k, MemLp (fun y ↦
      Stationary.representative (Stationary.differenceQuotient l h u) y k) 2 volume := fun k ↦
    (Stationary.memLp_representative (Stationary.differenceQuotient l h u)).eval_piLp k
  have m4 : ∀ k, MemLp (fun y ↦
      Stationary.representative (Stationary.differenceQuotient l h u) y k) 4 volume := fun k ↦
    SobolevSpace.Inequalities.memLp_four_H1 (Stationary.differenceQuotient l h u k)
  have mg : MemLp (fun y ↦ Stationary.gradientRepresentative u y i j) 2 volume :=
    Stationary.memLp_gradientRepresentative u i j
  have cd : Continuous fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y :=
    (PDE.contDiff_top_partialDeriv (hbc i)).continuous
  have cB : Continuous (forwardDifference l h (fun z ↦ farField Ubar z j)) :=
    continuous_forwardDifference (hbc j).continuous l h
  obtain ⟨i1, b1⟩ := abs_integral_mul_mul_le_of_bound cd.aestronglyMeasurable (hb1 i j)
    (mv j) (mv i)
  obtain ⟨i2, b2⟩ := abs_integral_mul_mul_le_of_bound cB.aestronglyMeasurable (hB l h hh j)
    (hGm i j) (mv i)
  obtain ⟨i3, b3⟩ := abs_integral_mul_mul_le_of_bound cB.aestronglyMeasurable (hB l h hh j)
    mg (mv i)
  obtain ⟨i4, -⟩ := abs_integral_mul_mul_le_lpNorm (m4 j) (m4 i) mg
  have hsplit : (∫ y, (Stationary.representative (Stationary.differenceQuotient l h u) y j +
          forwardDifference l h (fun z ↦ farField Ubar z j) y) *
        (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
        Stationary.representative (Stationary.differenceQuotient l h u) y i) =
      (∫ y, ∂[j] (fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y j *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        (∫ y, forwardDifference l h (fun z ↦ farField Ubar z j) y *
          ∂[j] (fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        (∫ y, forwardDifference l h (fun z ↦ farField Ubar z j) y *
          Stationary.gradientRepresentative u y i j *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        ∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
          Stationary.representative (Stationary.differenceQuotient l h u) y i *
          Stationary.gradientRepresentative u y i j := by
    refine (PDE.Analysis.integrable_and_integral_eq_add_four i1 i2 i3 i4 fun y ↦ ?_).2
    ring
  rw [hsplit, add_sub_cancel_right]
  have hvi := lpNorm_representative_differenceQuotient_le u l hh i
  have hvj := lpNorm_representative_differenceQuotient_le u l hh j
  have e1 := b1.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hvj hvi lpNorm_nonneg (norm_nonneg u)) hM0)
  have e2 := b2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hdle i j) hvi lpNorm_nonneg hd0) hM0)
  have e3 := b3.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (lpNorm_gradientRepresentative_le u i j) hvi lpNorm_nonneg (norm_nonneg u))
    hM0)
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)).trans
    (far_convection_arith hM0 hd0 (norm_nonneg u))

include hP in
/-- **The fourth term of (2.14)** (p. 12): there is a constant `C`, which depends on `U_far`
only, such that for every `u ∈ H¹(ℝ³)³`, every direction and every `h ≠ 0`,

`|⟨((V + B_h)·∇)W, V⟩| ≤ C (‖u‖_{H¹} + ‖u‖²_{H¹}) + ½ ‖∇V‖²_{L²} + (2187/32) ‖u‖⁶_{H¹}`.

The first part bounds the far terms (`exists_abs_integral_convection_sub_near_near_le`) and
the rest the near–near interaction (`sum_abs_integral_near_near_le`), for the nine pairs of
components. -/
theorem exists_abs_sum_integral_convection_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (l : Fin 3) (h : ℝ), h ≠ 0 →
      |∑ i, ∑ j, ∫ y,
        (Stationary.representative (Stationary.differenceQuotient l h u) y j +
            forwardDifference l h (fun z ↦ farField Ubar z j) y) *
          (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
          Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤
        C * (‖u‖ + ‖u‖ ^ 2) +
          (1 / 2 * (∑ i', ∑ j', ∫ y, Stationary.gradientRepresentative
            (Stationary.differenceQuotient l h u) y i' j' ^ 2) + 2187 / 32 * ‖u‖ ^ 6) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_convection_sub_near_near_le hP
  refine ⟨9 * C, mul_nonneg (by norm_num) hC0, fun u l h hh ↦ ?_⟩
  have hij : ∀ i j, |∫ y,
      (Stationary.representative (Stationary.differenceQuotient l h u) y j +
          forwardDifference l h (fun z ↦ farField Ubar z j) y) *
        (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
        Stationary.representative (Stationary.differenceQuotient l h u) y i| ≤
      C * (‖u‖ + ‖u‖ ^ 2) +
        |∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
          Stationary.representative (Stationary.differenceQuotient l h u) y i *
          Stationary.gradientRepresentative u y i j| := fun i j ↦ by
    have h1 := hC u l h hh i j
    have h3 := abs_add_le
      ((∫ y, (Stationary.representative (Stationary.differenceQuotient l h u) y j +
            forwardDifference l h (fun z ↦ farField Ubar z j) y) *
          (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) -
        ∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
          Stationary.representative (Stationary.differenceQuotient l h u) y i *
          Stationary.gradientRepresentative u y i j)
      (∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y j *
        Stationary.representative (Stationary.differenceQuotient l h u) y i *
        Stationary.gradientRepresentative u y i j)
    rw [sub_add_cancel] at h3
    exact h3.trans (add_le_add h1 le_rfl)
  exact (abs_sum_sum_le_nine_add hij).trans
    ((add_le_add le_rfl (sum_abs_integral_near_near_le u l hh)).trans_eq (by ring))

/-! ### The bound of the right side of (2.14) and of the difference quotients -/

include hP in
/-- **The right side of (2.14) is bounded** (p. 12): "We next estimate the right-hand side
uniformly in `h`." There is a constant `C`, which depends on `U_far` and its forcing `F` only,
such that for every `u ∈ H¹`, every direction `ℓ` and every `h ≠ 0`, with `V = D_h u`,

`½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ - ⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩ ≤
  ½ ‖∇V‖²_{L²} + C (1 + ‖u‖⁶_{H¹})`.

No equation is used. The four terms are bounded by
`abs_half_sum_integral_shift_gradient_mul_le`,
`exists_abs_sum_integral_forwardDifference_forcing_mul_le`,
`exists_abs_sum_integral_shift_mul_partialDeriv_forwardDifference_mul_le` and
`exists_abs_sum_integral_convection_le`; the last one contains the term `½ ‖∇V‖²` of the
near–near interaction. Readings: the bound holds for every `h ≠ 0`, the paper takes
`0 < h < 1`; the powers `‖u‖`, `‖u‖²` of the lower-order terms are bounded by `1 + ‖u‖⁶`. -/
theorem exists_rhs_2_14_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H) (l : Fin 3) (h : ℝ), h ≠ 0 →
      (1 / 2 : ℝ) * (∑ i, ∫ y,
          Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
            Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        (∑ i, ∫ y, forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
            Stationary.representative (Stationary.differenceQuotient l h u) y i) -
        (∑ i, ∑ j, ∫ y,
          (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
            ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
            Stationary.representative (Stationary.differenceQuotient l h u) y i) -
        ∑ i, ∑ j, ∫ y,
          (Stationary.representative (Stationary.differenceQuotient l h u) y j +
              forwardDifference l h (fun z ↦ farField Ubar z j) y) *
            (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
            Stationary.representative (Stationary.differenceQuotient l h u) y i ≤
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∫ y, Stationary.gradientRepresentative
          (Stationary.differenceQuotient l h u) y i j ^ 2) +
        C * (1 + ‖u‖ ^ 6) := by
  obtain ⟨C₂, hC₂0, h2⟩ := exists_abs_sum_integral_forwardDifference_forcing_mul_le hP
  obtain ⟨C₃, hC₃0, h3⟩ :=
    exists_abs_sum_integral_shift_mul_partialDeriv_forwardDifference_mul_le hP
  obtain ⟨C₄, hC₄0, h4⟩ := exists_abs_sum_integral_convection_le hP
  refine ⟨1 / 2 + C₂ + 2 * C₃ + 2 * C₄ + 2187 / 32, by linarith, fun u l h hh ↦ ?_⟩
  exact rhs_2_14_arith hC₂0 hC₃0 hC₄0
    ((abs_half_sum_integral_shift_gradient_mul_le u l hh).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (Stationary.norm_gradientCLM_le u) 2) (by norm_num)))
    (h2 u l h hh) (h3 u l h hh) (h4 u l h hh)

include hP in
/-- **The uniform bound of the difference quotients** (p. 12): "Inserting these bounds into
(2.14) and absorbing the gradient term, we obtain `sup_{0<h<1} ‖D_h∇u‖²_{L²} ≤
C_{b,F} (1 + ‖u‖⁶_{H¹})`, `ℓ = 1, 2, 3`." There is a constant `C`, which depends on `U_far`
and its forcing only, such that for every divergence-free `u ∈ H¹` with `U_far + u` a weak
solution of the profile equation, every direction and every `h ≠ 0`,

`‖∇(D_h u)‖²_{L²} ≤ C (1 + ‖u‖⁶_{H¹})`.

The identity `energy_differenceQuotient_eq` reads `‖∇V‖² + ¼ ‖V‖² = R`, and `exists_rhs_2_14_le`
gives `R ≤ ½ ‖∇V‖² + C (1 + ‖u‖⁶)`; the term `¼ ‖V‖²` is dropped. The bound holds for every
`h ≠ 0`; the paper takes `0 < h < 1`. -/
theorem exists_sum_integral_sq_gradient_differenceQuotient_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H, Stationary.divergenceCLM u = 0 →
      WeakProfileEquation (farField Ubar + Stationary.representative u) →
      ∀ (l : Fin 3) (h : ℝ), h ≠ 0 →
        ∑ i, ∑ j, ∫ y, Stationary.gradientRepresentative
          (Stationary.differenceQuotient l h u) y i j ^ 2 ≤ C * (1 + ‖u‖ ^ 6) := by
  obtain ⟨C, hC0, hC⟩ := exists_rhs_2_14_le hP
  refine ⟨2 * C, mul_nonneg (by norm_num) hC0, fun u hu hweak l h hh ↦ ?_⟩
  have hX : 0 ≤ ∑ i, ∫ y,
      Stationary.representative (Stationary.differenceQuotient l h u) y i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun y ↦ sq_nonneg _
  exact (le_two_mul_of_add_eq_of_le hX (energy_differenceQuotient_eq hP hu hweak l hh)
      (hC u l h hh)).trans_eq
    (by ring)

include hP hu hweak in
/-- **The base case of the induction: `U_near ∈ H²(ℝ³)`** (p. 12): "Since `D_h∇u → ∂_ℓ∇u` in
distributions as `h ↓ 0`, weak compactness in `L²` implies `∂_ℓ∇u ∈ L²` for each `ℓ`. Thus
`u = U_near ∈ H²(ℝ³)`, completing the base case of the induction." Every component of
`U_near` is in the class of a member of `H²(ℝ³)`. The printed bound
`exists_sum_integral_sq_gradient_differenceQuotient_le` bounds the `L²` difference quotients
of each `∂ⱼU_near,ᵢ`, which gives the weak derivatives `∂_ℓ∂ⱼU_near,ᵢ ∈ L²`
(`exists_L2_weakDerivative_of_bounded_differenceQuotients_with_norm`). -/
theorem exists_wkpSpace_two_nearField (i : Fin 3) :
    ∃ V : W^{2,2}(ℝ^3), baseRepresentative V =ᵐ[volume] baseRepresentative (u i) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_sum_integral_sq_gradient_differenceQuotient_le hP
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = √(C₀ * (1 + ‖u‖ ^ 6)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hCdef ▸ Real.sqrt_nonneg _
  have hC : ∀ (l : Fin 3) (h : ℝ), h ≠ 0 → ∑ i, ∑ j, ∫ y, Stationary.gradientRepresentative
      (Stationary.differenceQuotient l h u) y i j ^ 2 ≤ C ^ 2 := fun l h hh ↦ by
    rw [hCdef, Real.sq_sqrt (by positivity)]
    exact hC₀ u hu hweak l h hh
  suffices htop : ∀ α' : List (Fin 3), α'.length = 1 + 1 → ∃ v : DerivLp 3 2 univ,
      ‖v‖ ≤ C ∧ HasWeakDerivativeOn univ α' (baseRepresentative (u i)) v by
    obtain ⟨V, hV, -⟩ := exists_succ_order_of_top_derivatives (u i) hC0 htop
    have hV' : baseRepresentative V =ᵐ[volume] baseRepresentative (u i) := by
      simpa only [domainMeasure, Measure.restrict_univ] using hV
    exact ⟨V, hV'⟩
  intro α' hα'
  have hne : α' ≠ [] := fun h ↦ by simp [h] at hα'
  have hsplit : α'.dropLast ++ [α'.getLast hne] = α' := List.dropLast_append_getLast hne
  have hlen : α'.dropLast.length = 1 := by rw [List.length_dropLast, hα']
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hlen
  have hc : HasWeakDerivativeOn univ [j] (baseRepresentative (u i))
      (Stationary.gradientCLM u i j) :=
    Stationary.hasWeakDerivativeOn_gradientRepresentative u i j
  -- A sequence of steps that tends to zero.
  let hs : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hsne : ∀ m, hs m ≠ 0 := fun m ↦ by positivity
  have hs0 : Tendsto hs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hbound : ∀ m, ‖differenceQuotientLp 2 (α'.getLast hne) (hs m)
      (Stationary.gradientCLM u i j)‖ ≤ C := fun m ↦ by
    have h1 := hC (α'.getLast hne) (hs m) (hsne m)
    have h2 := Lp.norm_sq_eq_integral_sq (Stationary.gradientCLM
      (Stationary.differenceQuotient (α'.getLast hne) (hs m) u) i j)
    simp only [domainMeasure, Measure.restrict_univ] at h2
    rw [← Stationary.gradientCLM_differenceQuotient]
    refine (sq_le_sq₀ (norm_nonneg _) hC0).mp ?_
    rw [h2]
    exact ((Finset.single_le_sum (f := fun j' ↦ ∫ y, Stationary.gradientRepresentative
        (Stationary.differenceQuotient (α'.getLast hne) (hs m) u) y i j' ^ 2)
      (fun _ _ ↦ integral_nonneg fun y ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ j', ∫ y, Stationary.gradientRepresentative
          (Stationary.differenceQuotient (α'.getLast hne) (hs m) u) y i' j' ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun y ↦ sq_nonneg _)
        (Finset.mem_univ i))).trans h1
  obtain ⟨g, hgC, hg⟩ := exists_L2_weakDerivative_of_bounded_differenceQuotients_with_norm
    (α'.getLast hne) hs hs0 hsne (Stationary.gradientCLM u i j) C hbound
  refine ⟨g, hgC, ?_⟩
  rw [← hsplit, hj]
  exact hc.append_single (α'.getLast hne) hg

end NavierStokes.Nonuniqueness.Exact
