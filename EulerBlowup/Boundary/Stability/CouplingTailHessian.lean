/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualFarCriteria

/-!
# A corrected Hessian times a decaying factor in the norms `Xᵢ`

## Motivation

The tails of the coupling comparison contain products of a second derivative of the stream of
`ω₁`, which is bounded but does not decay, with a derivative of the truncation tail of the
temperature profile, which decays. Is such a product small in the norms of the energy when the
truncation radius `ν` is large? (step 4 of the Euler outline, a part of the comparison of
Part I, Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

The tails of the coupling comparison contain products `E g` of an entry `E` of the corrected
Hessian `∂ₗ∂ₖΨ - m (1 - δₖₗ)` of the stream of `ω₁`, bounded and weighted Hölder away from the
origin by (6.62a) but not decaying, with a derivative `g` of a truncation tail of the profile,
which vanishes on `|x| < ν` and decays like `⟨x⟩^{-2/3}`, with gradient `⟨x⟩^{-5/3}`. Such a
product is small in every norm `Xᵢ` when `ν` is large (`isComponentBounded_hessian_mul_tail`).
The smallness comes from `g` alone:

* The sup norms. On the support `|E g| ≤ A G ⟨x⟩^{-2/3}`, which is at most `A G ν^{eᵢ - 2/3}`
  times the decay `⟨x⟩^{-eᵢ}` that the growing weight of `Xᵢ` needs,
  `e = (1/7, α_{g,n}, α_{g,n})`. For the components `i ≠ 2` the weights are singular at the
  axis, and a bound `|E g| ≤ B x₀^{1/2}` on the support is a hypothesis; the modified weights of
  `ξ` (`i = 2`) are not singular at the axis beyond `|x| = ν/2`.
* The Hölder seminorm. The two-point bound of `ψᵢ E g` is `O(A G ν^{-1/3})`. For close pairs
  with a point `b` in the support, unweighting (6.62a) gives
  `|E(a) - E(b)| ≤ 35 A |a|^{1/6} |a - b|^{1/2}`, which the decay `|ψᵢ g| ≲ |x|^{-1/2}` absorbs,
  and `ψᵢ g` is `1/2`-Hölder with constant `O(G ν^{-1})`. Separated pairs use the sup bound
  `|ψᵢ E g| ≤ 6 A G ν^{-1/3}`.

## Main results

* `isComponentBounded_hessian_mul_tail`: for `ν ≥ 2`, if `|E| ≤ A` and
  `|ψ₁E(x) - ψ₁E(z)| ≤ A |x - z|^{1/2}` on the quadrant for `|x|, |z| ≥ 1`, if `g` has the point
  bounds `(G ⟨x⟩^{-2/3}, G ⟨x⟩^{-5/3})` on the open upper half-plane and vanishes near every
  point of `|x| < ν`, and if `|E g| ≤ B x₀^{1/2}` on `|x| ≥ ν` for a component `i ≠ 2`, then
  `E g` is bounded in `Xᵢ` by `48 (A G ν^{eᵢ - 2/3} + B) + 500 Gᵢ A G ν^{-1/3}`, with
  `Gᵢ = holderGapBound i` (all functions `E`, `g` and all components `i`; the constants are
  explicit).

## Relations

The norm `Xᵢ` is `IsComponentBounded` (`InnerComparisons.lean`). The proof applies the criterion
`isComponentBounded_far_of_holder` (`ResidualFarCriteria.lean`), with the homogeneous bounds
`rpow_bounds_of_pointBounds` (`ResidualTail.lean`) of `g`, the Hölder criterion
`abs_mul_holderWeight_sub_le_of_rpow_bounds` and the bounds `holderWeight_bounds` of the weights
(`ComponentBounds.lean`), and `rpow_le_holderWeight_zero` (`ResidualFarCriteria.lean`). The point
bounds are `PDE.HasPointBounds` of PDEAtlas.

`CouplingTail.lean` uses the theorem, in the proof of
`exists_isComponentBounded_couplingTail_of_bounds`: there `E` is an entry of the corrected
Hessian of `TailStreamBounds` and `g` is a first derivative of `temperatureTail`, in the four
Hessian terms of the `η` and `ξ` components of `couplingTail`. No other module uses it.

## What stays open

The bounds of `E`, the point bounds of `g` and the axis bound `|E g| ≤ B x₀^{1/2}` are
hypotheses of the criterion. `CouplingTail.lean` proves them for the corrected Hessian of the
stream of `ω₁` and the derivatives of the temperature tail. No constant is left open.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.62), Section 6.4.9.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq Boussinesq.BoundaryBlowup
open scoped Topology

set_option linter.missingDocs true

namespace Euler.BoundaryBlowup

/-! ### A corrected Hessian times a tail derivative -/

/-- The weights away from the origin: `ψᵢ ≤ 6 |x|^{1/6}`, `ψ₁ ≥ |x|^{-1/6}/5` and
`‖Dψ₁‖ ≤ 6` for `|x| ≥ 1`. -/
private theorem holderWeight_far_bounds (i : Fin 3) {x : ℝ^2} (hx : 1 ≤ ‖x‖) :
    holderWeight i x ≤ 6 * ‖x‖ ^ (1 / 6 : ℝ) ∧
      ‖x‖ ^ (-(1 / 6) : ℝ) / 5 ≤ holderWeight 0 x ∧
      DifferentiableAt ℝ (holderWeight 0) x ∧ ‖fderiv ℝ (holderWeight 0) x‖ ≤ 6 := by
  have hne : x ≠ 0 := fun h ↦ by rw [h, norm_zero] at hx; linarith
  obtain ⟨-, hψ, -⟩ := holderWeight_bounds i hne
  obtain ⟨hd, -, hD⟩ := holderWeight_bounds 0 hne
  have h1 : ‖x‖ ^ (-(5 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have h2 : 1 ≤ ‖x‖ ^ (1 / 6 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h3 : ‖x‖ ^ (-(7 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have h4 : ‖x‖ ^ (-(5 / 6) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  refine ⟨by linarith, rpow_le_holderWeight_zero x, hd, by linarith⟩

/-- Unweighting the two-point bound (6.62a): for points `a`, `b` of the quadrant with `|b| ≥ 2`
and `|a - b| < 1`, `|E(a) - E(b)| ≤ 35 A |a|^{1/6} |a - b|^{1/2}`, since `ψ₁` is bounded below by
`|a|^{-1/6}/5` and Lipschitz with constant `6` on the segment. -/
private theorem abs_sub_le_of_holderWeight_bound {E : ℝ^2 → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hE : ∀ x ∈ quadrant, 1 ≤ ‖x‖ → |E x| ≤ A)
    (hEh : ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      |holderWeight 0 x * E x - holderWeight 0 z * E z| ≤ A * ‖x - z‖ ^ (1 / 2 : ℝ))
    {a b : ℝ^2} (ha : a ∈ quadrant) (hb : b ∈ quadrant) (hb2 : 2 ≤ ‖b‖) (hab : ‖a - b‖ < 1) :
    |E a - E b| ≤ 35 * A * ‖a‖ ^ (1 / 6 : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by
  have hb1 : 1 ≤ ‖b‖ := by linarith
  have hba : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
    have := norm_sub_norm_le b a; rw [norm_sub_rev] at this; linarith
  have ha1 : 1 ≤ ‖a‖ := by linarith
  -- the variation of `ψ₁` on the segment
  have hseg : ∀ w ∈ segment ℝ b a, 1 ≤ ‖w‖ := by
    intro w hw
    obtain ⟨s', t', hs', ht', hst, rfl⟩ := hw
    have e : s' • b + t' • a - b = t' • (a - b) := by
      rw [show s' = 1 - t' by linarith, sub_smul, one_smul, smul_sub]; abel
    have hn : ‖s' • b + t' • a - b‖ ≤ ‖a - b‖ := by
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht']
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have := norm_sub_norm_le b (s' • b + t' • a)
    rw [norm_sub_rev] at this
    linarith
  have hmv := (convex_segment b a).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (holderWeight_far_bounds 0 (hseg w hw)).2.2.1)
    (fun w hw ↦ (holderWeight_far_bounds 0 (hseg w hw)).2.2.2)
    (left_mem_segment ℝ b a) (right_mem_segment ℝ b a)
  rw [Real.norm_eq_abs] at hmv
  have hsq : ‖a - b‖ ≤ ‖a - b‖ ^ (1 / 2 : ℝ) := by
    have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
    calc ‖a - b‖ = ‖a - b‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖a - b‖ ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' h0 hab.le (by norm_num) (by norm_num)
  have hψd : |holderWeight 0 a - holderWeight 0 b| ≤ 6 * ‖a - b‖ ^ (1 / 2 : ℝ) := by
    calc |holderWeight 0 a - holderWeight 0 b| ≤ 6 * ‖a - b‖ := hmv
      _ ≤ 6 * ‖a - b‖ ^ (1 / 2 : ℝ) := by gcongr
  -- the unweighted increment of `E`
  have hψ0a : ‖a‖ ^ (-(1 / 6) : ℝ) / 5 ≤ holderWeight 0 a := (holderWeight_far_bounds 0 ha1).2.1
  have hra : 0 < ‖a‖ := by linarith
  have hψpos : 0 < holderWeight 0 a := lt_of_lt_of_le (by positivity) hψ0a
  have hEb := hE b hb hb1
  have hinc : holderWeight 0 a * |E a - E b| ≤ 7 * A * ‖a - b‖ ^ (1 / 2 : ℝ) := by
    have e : holderWeight 0 a * (E a - E b) =
        (holderWeight 0 a * E a - holderWeight 0 b * E b) +
          E b * (holderWeight 0 b - holderWeight 0 a) := by ring
    have h1 := hEh a ha b hb ha1 hb1
    have h2 : |E b * (holderWeight 0 b - holderWeight 0 a)| ≤
        A * (6 * ‖a - b‖ ^ (1 / 2 : ℝ)) := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul hEb hψd (abs_nonneg _) hA
    calc holderWeight 0 a * |E a - E b| = |holderWeight 0 a * (E a - E b)| := by
          rw [abs_mul, abs_of_pos hψpos]
      _ ≤ A * ‖a - b‖ ^ (1 / 2 : ℝ) + A * (6 * ‖a - b‖ ^ (1 / 2 : ℝ)) := by
          rw [e]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = 7 * A * ‖a - b‖ ^ (1 / 2 : ℝ) := by ring
  have hinv : (holderWeight 0 a)⁻¹ ≤ 5 * ‖a‖ ^ (1 / 6 : ℝ) := by
    rw [inv_le_comm₀ hψpos (by positivity)]
    calc (5 * ‖a‖ ^ (1 / 6 : ℝ))⁻¹ = ‖a‖ ^ (-(1 / 6) : ℝ) / 5 := by
          rw [Real.rpow_neg hra.le]; field_simp
      _ ≤ holderWeight 0 a := hψ0a
  calc |E a - E b| = (holderWeight 0 a)⁻¹ * (holderWeight 0 a * |E a - E b|) := by
        field_simp
    _ ≤ (5 * ‖a‖ ^ (1 / 6 : ℝ)) * (7 * A * ‖a - b‖ ^ (1 / 2 : ℝ)) :=
        mul_le_mul hinv hinc (by positivity) (by positivity)
    _ = 35 * A * ‖a‖ ^ (1 / 6 : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by ring

/-- **A corrected Hessian times a tail derivative in `Xᵢ`**: for `ν ≥ 2`, a factor `E` with
`|E| ≤ A` and the weighted two-point bound `|ψ₁E(x) - ψ₁E(z)| ≤ A |x - z|^{1/2}` on the quadrant
away from `|x| < 1` (the form (6.62a) of a corrected Hessian), times a factor `g` with the point
bounds `(G ⟨x⟩^{-2/3}, G ⟨x⟩^{-5/3})` vanishing near `|x| < ν`, with the axis bound
`|E g| ≤ B x₀^{1/2}` where the weights need it (on `|x| ≥ ν`, for the components `i ≠ 2`), is
bounded in `Xᵢ` by `48 (A G ν^{eᵢ - 2/3} + B) + 500 Gᵢ A G ν^{-1/3}`,
`e = (1/7, α_{g,n}, α_{g,n})`. This is the estimate of the Hessian terms in the `η` and `ξ`
components of the coupling tails, where `E` does not decay and the smallness comes from `g`.
Proof: the criterion `isComponentBounded_far_of_holder`. The sup bound is
`|E g| ≤ A G ⟨x⟩^{-2/3}` on `|x| ≥ ν`. The two-point bound of `ψᵢ E g` is `O(A G ν^{-1/3})`: for
close pairs with a point `b` in the support, `|E(a) - E(b)| ≤ 35 A |a|^{1/6} |a - b|^{1/2}` by
unweighting (6.62a), and `ψᵢ g` decays like `|x|^{-1/2}` and is `1/2`-Hölder with constant
`O(G ν^{-1})`; separated pairs use the sup bound of `ψᵢ E g`. -/
theorem isComponentBounded_hessian_mul_tail {ν : ℝ} (hν : 2 ≤ ν) (i : Fin 3)
    {E g : ℝ^2 → ℝ} {A G B : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hE : ∀ x ∈ quadrant, 1 ≤ ‖x‖ → |E x| ≤ A)
    (hEh : ∀ x ∈ quadrant, ∀ z ∈ quadrant, 1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
      |holderWeight 0 x * E x - holderWeight 0 z * E z| ≤ A * ‖x - z‖ ^ (1 / 2 : ℝ))
    (hg : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (G * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
      (G * (1 + ‖x‖) ^ (-(5 / 3) : ℝ)))
    (hg0 : ∀ x : ℝ^2, ‖x‖ < ν → g =ᶠ[𝓝 x] fun _ ↦ 0)
    (hAx : ∀ x ∈ quadrant, ν ≤ ‖x‖ → (i ≠ 2 ∨ ‖x‖ < ν / 2) →
      |E x * g x| ≤ B * x 0 ^ (1 / 2 : ℝ)) :
    IsComponentBounded ν i (fun y ↦ E y * g y)
      (48 * (A * G * ν ^ (envelopeExponent i - 2 / 3) + B) +
        holderGapBound i * (500 * A * G * ν ^ (-(1 / 3) : ℝ))) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 ≤ ν := by linarith
  have he : envelopeExponent i ≤ 2 / 3 := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  have he0 : 0 ≤ envelopeExponent i := by
    fin_cases i <;> norm_num [envelopeExponent, growExponent]
  have hgz : ∀ x : ℝ^2, ‖x‖ < ν → g x = 0 := fun x hx ↦ (hg0 x hx).self_of_nhds
  have hν3 : ν ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hν1 (by norm_num)
  have hν30 : 0 < ν ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos hν0 _
  -- the factor `ψᵢ g`
  have hgb : ∀ x ∈ upperHalfPlane, PDE.HasPointBounds g x (G * (1 + ‖x‖) ^ (-(2 / 3) : ℝ))
      (G * (1 + ‖x‖) ^ ((-(2 / 3) : ℝ) - 1)) := fun x hx ↦ by
    rw [show (-(2 / 3) : ℝ) - 1 = -(5 / 3) by norm_num]; exact hg x hx
  obtain ⟨hv, hd⟩ := rpow_bounds_of_pointBounds hG (by norm_num) hν1 hgb hg0
  have hgH : ∀ x ∈ quadrant, ∀ z ∈ quadrant,
      |g x * holderWeight i x - g z * holderWeight i z| ≤
        36 * (G * ν ^ ((-(2 / 3) : ℝ) - 1 / 3)) * ‖x - z‖ ^ (1 / 2 : ℝ) := fun x hx z hz ↦
    abs_mul_holderWeight_sub_le_of_rpow_bounds i (by positivity)
      (fun y hy ↦ (hgb y hy.2).differentiableAt) hv hd hx hz
  have hν1' : ν ^ ((-(2 / 3) : ℝ) - 1 / 3) ≤ ν ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
  -- sup bounds on the support
  have hgs : ∀ y ∈ quadrant, ν ≤ ‖y‖ →
      |g y * holderWeight i y| ≤ 6 * G * ‖y‖ ^ (-(1 / 2) : ℝ) := by
    intro y hy hyν
    have hy1 : 1 ≤ ‖y‖ := by linarith
    have hr : 0 < ‖y‖ := by linarith
    obtain ⟨hψ, -, -, -⟩ := holderWeight_far_bounds i hy1
    have hne : y ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy1; linarith
    have hψ0 := (holderWeight_pos i hne).le
    have hgy := (hg y hy.2).abs_le
    have ht : (1 + ‖y‖) ^ (-(2 / 3) : ℝ) ≤ ‖y‖ ^ (-(2 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hr (by linarith) (by norm_num)
    have e : ‖y‖ ^ (-(2 / 3) : ℝ) * ‖y‖ ^ (1 / 6 : ℝ) = ‖y‖ ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_add hr]; norm_num
    rw [abs_mul, abs_of_nonneg hψ0]
    calc |g y| * holderWeight i y ≤ (G * ‖y‖ ^ (-(2 / 3) : ℝ)) * (6 * ‖y‖ ^ (1 / 6 : ℝ)) := by
          gcongr; exact hgy.trans (mul_le_mul_of_nonneg_left ht hG)
      _ = 6 * G * (‖y‖ ^ (-(2 / 3) : ℝ) * ‖y‖ ^ (1 / 6 : ℝ)) := by ring
      _ = 6 * G * ‖y‖ ^ (-(1 / 2) : ℝ) := by rw [e]
  have hνh : ∀ y : ℝ^2, ν ≤ ‖y‖ → ‖y‖ ^ (-(1 / 2) : ℝ) ≤ ν ^ (-(1 / 2) : ℝ) := fun y hy ↦
    Real.rpow_le_rpow_of_nonpos hν0 hy (by norm_num)
  have hν23 : ν ^ (-(1 / 2) : ℝ) ≤ ν ^ (-(1 / 3) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
  have hFs : ∀ y ∈ quadrant, |E y * g y * holderWeight i y| ≤ 6 * A * G * ν ^ (-(1 / 3) : ℝ) := by
    intro y hy
    by_cases hyν : ‖y‖ < ν
    · rw [hgz y hyν, mul_zero, zero_mul, abs_zero]; positivity
    push Not at hyν
    have hEy := hE y hy (by linarith)
    calc |E y * g y * holderWeight i y| = |E y| * |g y * holderWeight i y| := by
          rw [mul_assoc, abs_mul]
      _ ≤ A * (6 * G * ‖y‖ ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul hEy (hgs y hy hyν) (abs_nonneg _) hA
      _ ≤ A * (6 * G * ν ^ (-(1 / 3) : ℝ)) := by
          gcongr; exact (hνh y hyν).trans hν23
      _ = 6 * A * G * ν ^ (-(1 / 3) : ℝ) := by ring
  -- close pairs with a point in the support
  have hclose : ∀ a ∈ quadrant, ∀ b ∈ quadrant, ‖a - b‖ < 1 → ν ≤ ‖b‖ →
      |E a * g a * holderWeight i a - E b * g b * holderWeight i b| ≤
        456 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by
    intro a ha b hb hab hbν
    have hb1 : 1 ≤ ‖b‖ := by linarith
    have hba : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by
      have := norm_sub_norm_le b a; rw [norm_sub_rev] at this; linarith
    have hab' : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
      have := norm_sub_norm_le a b; linarith
    have ha1 : 1 ≤ ‖a‖ := by linarith
    have hs : 0 ≤ ‖a - b‖ ^ (1 / 2 : ℝ) := by positivity
    have hra : 0 < ‖a‖ := by linarith
    have hEa := hE a ha ha1
    have hEab := abs_sub_le_of_holderWeight_bound hA hE hEh ha hb (by linarith) hab
    have ha6 : ‖a‖ ^ (1 / 6 : ℝ) ≤ 2 * ‖b‖ ^ (1 / 6 : ℝ) := by
      have h2b : ‖a‖ ≤ 2 * ‖b‖ := by linarith
      calc ‖a‖ ^ (1 / 6 : ℝ) ≤ (2 * ‖b‖) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow hra.le h2b (by norm_num)
        _ = 2 ^ (1 / 6 : ℝ) * ‖b‖ ^ (1 / 6 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 * ‖b‖ ^ (1 / 6 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hrb : 0 < ‖b‖ := by linarith
    have eb : ‖b‖ ^ (-(1 / 2) : ℝ) * ‖b‖ ^ (1 / 6 : ℝ) = ‖b‖ ^ (-(1 / 3) : ℝ) := by
      rw [← Real.rpow_add hrb]; norm_num
    have hbν3 : ‖b‖ ^ (-(1 / 3) : ℝ) ≤ ν ^ (-(1 / 3) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hν0 hbν (by norm_num)
    -- the two terms of the increment of `E · ψᵢ g`: `(ψᵢ g)(b) δE` and `E(a) δ(ψᵢ g)`
    have t2 : |g b * holderWeight i b| * |E a - E b| ≤
        420 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by
      calc |g b * holderWeight i b| * |E a - E b| ≤ (6 * G * ‖b‖ ^ (-(1 / 2) : ℝ)) *
            (35 * A * (2 * ‖b‖ ^ (1 / 6 : ℝ)) * ‖a - b‖ ^ (1 / 2 : ℝ)) := by
            refine mul_le_mul (hgs b hb hbν) (hEab.trans ?_) (abs_nonneg _) (by positivity)
            gcongr
        _ = 420 * A * G * (‖b‖ ^ (-(1 / 2) : ℝ) * ‖b‖ ^ (1 / 6 : ℝ)) *
            ‖a - b‖ ^ (1 / 2 : ℝ) := by ring
        _ ≤ 420 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by rw [eb]; gcongr
    have t1 : |E a| * |g a * holderWeight i a - g b * holderWeight i b| ≤
        36 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by
      calc |E a| * |g a * holderWeight i a - g b * holderWeight i b| ≤
            A * (36 * (G * ν ^ ((-(2 / 3) : ℝ) - 1 / 3)) * ‖a - b‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul hEa (hgH a ha b hb) (abs_nonneg _) hA
        _ ≤ A * (36 * (G * ν ^ (-(1 / 3) : ℝ)) * ‖a - b‖ ^ (1 / 2 : ℝ)) := by gcongr
        _ = 36 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by ring
    calc |E a * g a * holderWeight i a - E b * g b * holderWeight i b|
        = |E a * (g a * holderWeight i a - g b * holderWeight i b) +
            (g b * holderWeight i b) * (E a - E b)| := by ring_nf
      _ ≤ |E a| * |g a * holderWeight i a - g b * holderWeight i b| +
            |g b * holderWeight i b| * |E a - E b| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 36 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) +
            420 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := add_le_add t1 t2
      _ = 456 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖a - b‖ ^ (1 / 2 : ℝ) := by ring
  -- the criterion away from the origin: the sup bound, the axis bound and the two-point bound
  refine isComponentBounded_far_of_holder hν i (A := A * G * ν ^ (envelopeExponent i - 2 / 3) + B)
    (L := 500 * A * G * ν ^ (-(1 / 3) : ℝ)) (by positivity) (by positivity)
    (fun x _ hx ↦ by simp only [hgz x (by linarith), mul_zero]) (fun x hx ↦ ?_)
    (fun x hx hi ↦ ?_) (fun x hx z hz ↦ ?_)
  · -- the sup bound
    by_cases hxν : ‖x‖ < ν
    · simp only [hgz x hxν, mul_zero, abs_zero]; positivity
    push Not at hxν
    have ht : ν ≤ 1 + ‖x‖ := by linarith
    have hEx := hE x hx (by linarith)
    have hgx := (hg x hx.2).abs_le
    have e : (1 + ‖x‖) ^ (-(2 / 3) : ℝ) =
        (1 + ‖x‖) ^ (envelopeExponent i - 2 / 3) * (1 + ‖x‖) ^ (-envelopeExponent i) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    have e2 : (1 + ‖x‖) ^ (envelopeExponent i - 2 / 3) ≤ ν ^ (envelopeExponent i - 2 / 3) :=
      Real.rpow_le_rpow_of_nonpos hν0 ht (by linarith)
    have hp : 0 ≤ (1 + ‖x‖) ^ (-envelopeExponent i) := Real.rpow_nonneg (by positivity) _
    calc |E x * g x| = |E x| * |g x| := abs_mul _ _
      _ ≤ A * (G * ((1 + ‖x‖) ^ (envelopeExponent i - 2 / 3) *
            (1 + ‖x‖) ^ (-envelopeExponent i))) := by
          rw [← e]; exact mul_le_mul hEx hgx (abs_nonneg _) hA
      _ ≤ A * (G * (ν ^ (envelopeExponent i - 2 / 3) * (1 + ‖x‖) ^ (-envelopeExponent i))) := by
          gcongr
      _ ≤ (A * G * ν ^ (envelopeExponent i - 2 / 3) + B) * (1 + ‖x‖) ^ (-envelopeExponent i) := by
          nlinarith [mul_nonneg hB hp]
  · -- the axis bound
    by_cases hxν : ‖x‖ < ν
    · simp only [hgz x hxν, mul_zero, abs_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _)
    push Not at hxν
    have hp : 0 ≤ x 0 ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx.1.le _
    calc |E x * g x| ≤ B * x 0 ^ (1 / 2 : ℝ) := hAx x hx hxν hi
      _ ≤ (A * G * ν ^ (envelopeExponent i - 2 / 3) + B) * x 0 ^ (1 / 2 : ℝ) := by
          have : 0 ≤ A * G * ν ^ (envelopeExponent i - 2 / 3) := by positivity
          nlinarith
  · -- the two-point bound
    have hs : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    -- separated pairs: the sup bound of `ψᵢ E g` at the two points
    by_cases hxz : 1 ≤ ‖x - z‖
    · have h1 : 1 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.one_le_rpow hxz (by norm_num)
      calc |E x * g x * holderWeight i x - E z * g z * holderWeight i z| ≤
            6 * A * G * ν ^ (-(1 / 3) : ℝ) + 6 * A * G * ν ^ (-(1 / 3) : ℝ) :=
            (abs_sub _ _).trans (add_le_add (hFs x hx) (hFs z hz))
        _ ≤ 500 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
            have : 0 ≤ A * G * ν ^ (-(1 / 3) : ℝ) := by positivity
            nlinarith
    push Not at hxz
    have h456 : 456 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
        500 * A * G * ν ^ (-(1 / 3) : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      have : 0 ≤ A * G * ν ^ (-(1 / 3) : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    -- close pairs: one of the points is in the support, or `g = 0` at both
    by_cases hzν : ν ≤ ‖z‖
    · exact (hclose x hx z hz hxz hzν).trans h456
    by_cases hxν : ν ≤ ‖x‖
    · have h := hclose z hz x hx (by rw [norm_sub_rev]; exact hxz) hxν
      rw [abs_sub_comm, norm_sub_rev]
      exact h.trans (by rw [norm_sub_rev]; exact h456)
    push Not at hzν hxν
    simp only [hgz x hxν, hgz z hzν, mul_zero, zero_mul, sub_zero, abs_zero]
    positivity

end Euler.BoundaryBlowup
