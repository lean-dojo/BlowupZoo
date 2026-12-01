/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Scalar.Sums
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Weighted finite sums: Cauchy and Schwarz bounds, exchanges and bilinear double sums

## Motivation

A certificate replaces a weighted finite sum of products `∑ μ p q` by a sum `∑ ν p' q'` of
numbers that it can compute: the factors are approximated and the weights are enlarged. How
far apart are the two sums, and which exchanges of finite sums and which bounds of bilinear
double sums does such a comparison use?

## The idea

The difference of the two sums is `∑ μ ((p - p') q' + p' (q - q') + (p - p') (q - q'))` minus
`∑ (ν - μ) p' q'`. Each of the four sums is bounded by the inequality of Cauchy and Schwarz
for a sum with nonnegative weights, which is Mathlib's
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` for the three sequences `m u v`, `m u²`, `m v²`.
With bounds `A²`, `B²` of the two sums of squares it gives `|∑ m u v| ≤ A B` without square
roots. A bilinear double sum `∑ₗ ∑ₗ' uₗ vₗ' Dₗₗ'` with entries `|D| ≤ E` is at most
`E (∑ |u|)(∑ |v|)`, and a weighted sum of products of two linear combinations is the bilinear
form of the weighted Gram numbers, by an exchange of the sums.

## Main results

* `PDE.sq_le_young` (scope: all real `x`, `y`, all `η > 0`):
  `x² ≤ (1 + η) y² + (1 + 1/η) (x - y)²`.
* `abs_sub_mul_le_of_abs_sub_div_le`, `abs_div_sub_div_mul_le`, `abs_mul_sub_div_mul_le` (all
  real numbers with the stated relations and signs): three scalar steps between a value and a
  scaled value.
* `sum_sum_mul_mul_mul_sum_eq` (all finite index types, all real numbers):
  `∑ᵢⱼ cᵢ cⱼ (K ∑ₐ τₐ g i j a) = K ∑ₐ τₐ ∑ᵢⱼ cᵢ cⱼ g i j a`.
* `sq_sum_mul_mul_le_sum_mul_sq_mul_sum_mul_sq`, `abs_sum_mul_mul_le_of_sum_mul_sq_le` (all
  finite sets, all nonnegative weights, all real `u`, `v`): the inequality of Cauchy and
  Schwarz for a weighted finite sum, squared and with bounds `A²`, `B²` of the two sums of
  squares.
* `abs_sum_mul_mul_sub_sum_mul_mul_le` (all finite sets, all weights
  `0 ≤ μ ≤ ν ≤ (1 + ε) μ`, all factors with errors and bounds): the difference of two weighted
  pairings.
* `sum_prod_prod_mul_mul` (all finite types): a sum of products of three factors over a
  product of three types is the product of the three sums.
* `sum_sum_mul_sum_mul_sum_eq` (all finite sets and types, all real numbers): a weighted sum
  of products of two linear combinations as a bilinear form of Gram numbers.
* `abs_sum_sum_mul_mul_le_of_abs_le`, `abs_mul_sum_sum_sub_sum_sum_le` (all finite sets `s`,
  `t`, all real numbers): a bilinear double sum against small entries, and two bilinear
  double sums whose entries agree up to a factor.

## Relations

`PDE.sq_le_young` is `PDE.Analysis.add_sq_le_one_add_mul_sq`
(`PDE/Analysis/Scalar/Inequalities/Basic.lean`) for the numbers `y` and `x - y`, in the form
that its users apply: the square of `x` on the left and the factor `1 + 1/η`.
`PDE.norm_sub_sq_le_young` (`PDE/Analysis/Normed/YoungSplit.lean`) is the same inequality for
a norm, and `PDE.Analysis.norm_add_sq_le_young`
(`PDE/Analysis/LinearAlgebra/InnerProduct.lean`) is the form with a sum.
`PDE/Analysis/Scalar/Sums.lean` has the inequality of Cauchy and Schwarz
without weights and with square roots (`abs_sum_mul_le_sqrt_mul_sqrt`) and with weights for
pairs of integers (`sq_sum_mul_le_sum_mul_sum`, the case `u = 1` of the squared statement
here on that index type). `PDE.Analysis.Approximation.abs_sum_mul_le`
(`PDE/Analysis/Approximation/LagrangeBounds.lean`) is the bound of a single sum against small
entries, and `PDE.Analysis.Matrix.abs_sum_sum_mul_le_of_envelope`
(`Upstream/PDEAtlas/Analysis/Matrix/EnvelopeCongruence.lean`) the bound of a bilinear form on
one finite type with an envelope of the entries. BlowupZoo uses these statements for the
gradient form and for single entries of a mass Gram matrix of stored odd fields
(`NavierStokes/Nonuniqueness/Exact/OddFields/GradientRowBound.lean`,
`GradientRowAssembly.lean`, `GradientRowFinal.lean` and
`NavierStokes/Nonuniqueness/Exact/FiniteRank/NodeGramCross.lean`).

## What stays open

The statements are for real numbers. The link of `abs_sum_sum_mul_mul_le_of_abs_le` with
BlowupZoo's `FiniteRank.abs_sum_sum_mul_mul_le`
(`NavierStokes/Nonuniqueness/Exact/Trial/GradNodes.lean`, the case of two ranges) is not
proved here.
-/

@[expose] public noncomputable section

namespace PDE

/-- **Young's inequality for a square**: for real `x`, `y` and every `η > 0`,
`x² ≤ (1 + η) y² + (1 + 1/η) (x - y)²`. It is `PDE.Analysis.add_sq_le_one_add_mul_sq` for the
numbers `y` and `x - y`, whose sum is `x`. -/
theorem sq_le_young (x y : ℝ) {η : ℝ} (hη : 0 < η) :
    x ^ 2 ≤ (1 + η) * y ^ 2 + (1 + 1 / η) * (x - y) ^ 2 := by
  have h := PDE.Analysis.add_sq_le_one_add_mul_sq (x := y) (y := x - y) hη
  rwa [add_sub_cancel, ← one_div] at h

end PDE

namespace PDE.Analysis

open Finset

/-! ### From a scaled value to the value -/

/-- **From the bound of a scaled value to the bound of the value.** Let `y = α x`, `g α = 1`
and `ρ = g / K`. If `y` is within `δ` of `m / K` and `|g| ≤ γ`, then `x` is within `γ δ` of
`ρ m`. The difference `x - ρ m` is `g (y - m / K)`. -/
theorem abs_sub_mul_le_of_abs_sub_div_le {x y m K δ α g ρ γ : ℝ} (hy : y = α * x)
    (hα : g * α = 1) (hρ : ρ = g / K) (hg : |g| ≤ γ) (h : |y - m / K| ≤ δ) :
    |x - ρ * m| ≤ γ * δ := by
  have e : x - ρ * m = g * (y - m / K) := by
    rw [hy]
    linear_combination (-x) * hα + (-m) * hρ
  rw [e, abs_mul]
  exact mul_le_mul hg h (abs_nonneg _) ((abs_nonneg g).trans hg)

/-! ### A quadratic form of weighted sums -/

/-- **A quadratic form of weighted node sums is the weighted node sum of the quadratic
forms**: for finite index types, coefficients `c`, a factor `K`, weights `τ` and numbers
`g i j a`, `∑ᵢⱼ cᵢ cⱼ (K ∑_a τ_a g i j a) = K ∑_a τ_a ∑ᵢⱼ cᵢ cⱼ g i j a`. The three sums are
exchanged. -/
theorem sum_sum_mul_mul_mul_sum_eq {ι ν : Type*} [Fintype ι] [Fintype ν] (c : ι → ℝ) (K : ℝ)
    (τ : ν → ℝ) (g : ι → ι → ν → ℝ) :
    ∑ i, ∑ j, c i * c j * (K * ∑ a, τ a * g i j a) =
      K * ∑ a, τ a * ∑ i, ∑ j, c i * c j * g i j a := by
  have hij : ∀ i j : ι, c i * c j * (K * ∑ a, τ a * g i j a) =
      ∑ a, K * (τ a * (c i * c j * g i j a)) := fun i j ↦ by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun a _ ↦ by ring
  have ha : ∀ a : ν, K * (τ a * ∑ i, ∑ j, c i * c j * g i j a) =
      ∑ i, ∑ j, K * (τ a * (c i * c j * g i j a)) := fun a ↦ by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum, mul_sum]
  simp only [hij]
  rw [mul_sum]
  simp only [ha]
  exact (sum_congr rfl fun i _ ↦ sum_comm).trans sum_comm

/-! ### The inequality of Cauchy and Schwarz for weighted finite sums -/

/-- **The inequality of Cauchy and Schwarz for a weighted finite sum, squared**: for every
finite set `s`, weights `m x ≥ 0` on `s` and all `u`, `v`,
`(∑ₓ mₓ uₓ vₓ)² ≤ (∑ₓ mₓ uₓ²) (∑ₓ mₓ vₓ²)`. It is Mathlib's
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul` for the three sequences. -/
theorem sq_sum_mul_mul_le_sum_mul_sq_mul_sum_mul_sq {ι : Type*} (s : Finset ι) {m : ι → ℝ}
    (hm : ∀ x ∈ s, 0 ≤ m x) (u v : ι → ℝ) :
    (∑ x ∈ s, m x * (u x * v x)) ^ 2 ≤ (∑ x ∈ s, m x * u x ^ 2) * ∑ x ∈ s, m x * v x ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun x hx ↦ mul_nonneg (hm x hx) (sq_nonneg _))
    (fun x hx ↦ mul_nonneg (hm x hx) (sq_nonneg _)) fun x _ ↦ le_of_eq (by ring)

/-- **The inequality of Cauchy and Schwarz for a weighted finite sum, with bounds**: for every
finite set `s`, weights `m x ≥ 0` on `s`, all `u`, `v` and `A, B ≥ 0` with `∑ₓ mₓ uₓ² ≤ A²` and
`∑ₓ mₓ vₓ² ≤ B²`, `|∑ₓ mₓ uₓ vₓ| ≤ A B`. The square of the sum is at most `(A B)²` by
`sq_sum_mul_mul_le_sum_mul_sq_mul_sum_mul_sq`. -/
theorem abs_sum_mul_mul_le_of_sum_mul_sq_le {ι : Type*} (s : Finset ι) {m u v : ι → ℝ}
    {A B : ℝ} (hm : ∀ x ∈ s, 0 ≤ m x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∑ x ∈ s, m x * u x ^ 2 ≤ A ^ 2) (hv : ∑ x ∈ s, m x * v x ^ 2 ≤ B ^ 2) :
    |∑ x ∈ s, m x * (u x * v x)| ≤ A * B := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hA hB)
  calc (∑ x ∈ s, m x * (u x * v x)) ^ 2
      ≤ (∑ x ∈ s, m x * u x ^ 2) * ∑ x ∈ s, m x * v x ^ 2 :=
        sq_sum_mul_mul_le_sum_mul_sq_mul_sum_mul_sq s hm u v
    _ ≤ A ^ 2 * B ^ 2 :=
        mul_le_mul hu hv (sum_nonneg fun x hx ↦ mul_nonneg (hm x hx) (sq_nonneg _))
          (sq_nonneg A)
    _ = (A * B) ^ 2 := (mul_pow A B 2).symm

/-- **The difference of two weighted pairings.** On a finite set `s` let the weights satisfy
`0 ≤ μ ≤ ν ≤ (1 + ε) μ` with `ε ≥ 0`, let `p`, `q` be within `a`, `b` of `p'`, `q'`, and let
`A, B, Da, Db ≥ 0` with `∑ ν p'² ≤ A²`, `∑ ν q'² ≤ B²`, `∑ ν a² ≤ Da²`, `∑ ν b² ≤ Db²`. Then
`|∑ μ p q - ∑ ν p' q'| ≤ ε A B + (Da B + Db A) + Da Db`. The difference is
`∑ μ ((p - p') q' + p' (q - q') + (p - p') (q - q')) - ∑ (ν - μ) p' q'`, and each of the four
sums is bounded by the inequality of Cauchy and Schwarz, the last with `0 ≤ ν - μ ≤ ε ν`. -/
theorem abs_sum_mul_mul_sub_sum_mul_mul_le {ι : Type*} (s : Finset ι)
    {μ ν p q p' q' a b : ι → ℝ} {ε A B Da Db : ℝ}
    (hμ : ∀ x ∈ s, 0 ≤ μ x) (hμν : ∀ x ∈ s, μ x ≤ ν x) (hε : 0 ≤ ε)
    (hνμ : ∀ x ∈ s, ν x ≤ (1 + ε) * μ x)
    (hp : ∀ x ∈ s, |p x - p' x| ≤ a x) (hq : ∀ x ∈ s, |q x - q' x| ≤ b x)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hDa : 0 ≤ Da) (hDb : 0 ≤ Db)
    (hpA : ∑ x ∈ s, ν x * p' x ^ 2 ≤ A ^ 2) (hqB : ∑ x ∈ s, ν x * q' x ^ 2 ≤ B ^ 2)
    (haD : ∑ x ∈ s, ν x * a x ^ 2 ≤ Da ^ 2) (hbD : ∑ x ∈ s, ν x * b x ^ 2 ≤ Db ^ 2) :
    |(∑ x ∈ s, μ x * (p x * q x)) - ∑ x ∈ s, ν x * (p' x * q' x)| ≤
      ε * (A * B) + (Da * B + Db * A) + Da * Db := by
  have hν : ∀ x ∈ s, 0 ≤ ν x := fun x hx ↦ (hμ x hx).trans (hμν x hx)
  have hd0 : ∀ x ∈ s, 0 ≤ ν x - μ x := fun x hx ↦ sub_nonneg.mpr (hμν x hx)
  have hdε : ∀ x ∈ s, ν x - μ x ≤ ε * ν x := fun x hx ↦
    calc ν x - μ x ≤ (1 + ε) * μ x - μ x := sub_le_sub_right (hνμ x hx) _
      _ = ε * μ x := by ring
      _ ≤ ε * ν x := mul_le_mul_of_nonneg_left (hμν x hx) hε
  -- the sums of squares for the weights `μ`
  have h1 : ∑ x ∈ s, μ x * (p x - p' x) ^ 2 ≤ Da ^ 2 :=
    le_trans (sum_le_sum fun x hx ↦ mul_le_mul (hμν x hx)
      (sq_le_sq' (abs_le.mp (hp x hx)).1 (abs_le.mp (hp x hx)).2) (sq_nonneg _) (hν x hx)) haD
  have h2 : ∑ x ∈ s, μ x * (q x - q' x) ^ 2 ≤ Db ^ 2 :=
    le_trans (sum_le_sum fun x hx ↦ mul_le_mul (hμν x hx)
      (sq_le_sq' (abs_le.mp (hq x hx)).1 (abs_le.mp (hq x hx)).2) (sq_nonneg _) (hν x hx)) hbD
  have h3 : ∑ x ∈ s, μ x * p' x ^ 2 ≤ A ^ 2 :=
    le_trans (sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hμν x hx) (sq_nonneg _)) hpA
  have h4 : ∑ x ∈ s, μ x * q' x ^ 2 ≤ B ^ 2 :=
    le_trans (sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hμν x hx) (sq_nonneg _)) hqB
  -- the sums of squares for the weights `ν - μ`
  have h5 : ∑ x ∈ s, (ν x - μ x) * p' x ^ 2 ≤ ε * A ^ 2 :=
    calc ∑ x ∈ s, (ν x - μ x) * p' x ^ 2 ≤ ∑ x ∈ s, ε * (ν x * p' x ^ 2) :=
          sum_le_sum fun x hx ↦
            (mul_le_mul_of_nonneg_right (hdε x hx) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
      _ = ε * ∑ x ∈ s, ν x * p' x ^ 2 := (mul_sum _ _ _).symm
      _ ≤ ε * A ^ 2 := mul_le_mul_of_nonneg_left hpA hε
  have h6 : ∑ x ∈ s, (ν x - μ x) * q' x ^ 2 ≤ ε * B ^ 2 :=
    calc ∑ x ∈ s, (ν x - μ x) * q' x ^ 2 ≤ ∑ x ∈ s, ε * (ν x * q' x ^ 2) :=
          sum_le_sum fun x hx ↦
            (mul_le_mul_of_nonneg_right (hdε x hx) (sq_nonneg _)).trans_eq (mul_assoc _ _ _)
      _ = ε * ∑ x ∈ s, ν x * q' x ^ 2 := (mul_sum _ _ _).symm
      _ ≤ ε * B ^ 2 := mul_le_mul_of_nonneg_left hqB hε
  -- the four sums
  have e1 : |∑ x ∈ s, μ x * ((p x - p' x) * q' x)| ≤ Da * B :=
    abs_sum_mul_mul_le_of_sum_mul_sq_le s hμ hDa hB h1 h4
  have e2 : |∑ x ∈ s, μ x * (p' x * (q x - q' x))| ≤ A * Db :=
    abs_sum_mul_mul_le_of_sum_mul_sq_le s hμ hA hDb h3 h2
  have e3 : |∑ x ∈ s, μ x * ((p x - p' x) * (q x - q' x))| ≤ Da * Db :=
    abs_sum_mul_mul_le_of_sum_mul_sq_le s hμ hDa hDb h1 h2
  have e4 : |∑ x ∈ s, (ν x - μ x) * (p' x * q' x)| ≤ ε * (A * B) := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hε (mul_nonneg hA hB))
    calc (∑ x ∈ s, (ν x - μ x) * (p' x * q' x)) ^ 2
        ≤ (∑ x ∈ s, (ν x - μ x) * p' x ^ 2) * ∑ x ∈ s, (ν x - μ x) * q' x ^ 2 :=
          sq_sum_mul_mul_le_sum_mul_sq_mul_sum_mul_sq s hd0 p' q'
      _ ≤ ε * A ^ 2 * (ε * B ^ 2) :=
          mul_le_mul h5 h6 (sum_nonneg fun x hx ↦ mul_nonneg (hd0 x hx) (sq_nonneg _))
            (mul_nonneg hε (sq_nonneg A))
      _ = (ε * (A * B)) ^ 2 := by ring
  have hsplit : (∑ x ∈ s, μ x * (p x * q x)) - ∑ x ∈ s, ν x * (p' x * q' x) =
      ∑ x ∈ s, μ x * ((p x - p' x) * q' x) + ∑ x ∈ s, μ x * (p' x * (q x - q' x)) +
        ∑ x ∈ s, μ x * ((p x - p' x) * (q x - q' x)) -
          ∑ x ∈ s, (ν x - μ x) * (p' x * q' x) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)) e4).trans (le_of_eq ?_))
  ring

/-! ### A sum of products of three factors -/

/-- **A sum of products of three factors over a product of three finite types** is the product
of the three sums: `∑_{(a, b, c)} f a · g b · h c = (∑ₐ f a) (∑_b g b) (∑_c h c)`, for all
finite types and all real `f`, `g`, `h`. -/
theorem sum_prod_prod_mul_mul {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → ℝ)
    (g : β → ℝ) (h : γ → ℝ) :
    ∑ x : α × β × γ, f x.1 * g x.2.1 * h x.2.2 = (∑ a, f a) * (∑ b, g b) * ∑ c, h c := by
  rw [Fintype.sum_prod_type' (fun a (y : β × γ) ↦ f a * g y.1 * h y.2), mul_assoc, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_prod_type' (fun b c ↦ f a * g b * h c), sum_mul_sum, mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun c _ ↦ mul_assoc _ _ _

/-! ### Bilinear double sums -/

/-- **A weighted sum of products of two linear combinations is a bilinear form of the weighted
Gram numbers**: for a finite set `s`, finite types of the indices `b` and `l`, weights `c b`,
numbers `f p l b` and all `u`, `v`,
`∑_{p ∈ s} ∑_b c_b (∑ₗ uₗ f p l b) (∑ₗ' vₗ' f p l' b) =
∑ₗ ∑ₗ' uₗ vₗ' ∑_{p ∈ s} ∑_b c_b f p l b · f p l' b`. The four sums are exchanged. -/
theorem sum_sum_mul_sum_mul_sum_eq {ι β τ : Type*} [Fintype β] [Fintype τ] (s : Finset ι)
    (c : β → ℝ) (f : ι → τ → β → ℝ) (u v : τ → ℝ) :
    ∑ p ∈ s, ∑ b, c b * ((∑ l, u l * f p l b) * ∑ l', v l' * f p l' b) =
      ∑ l, ∑ l', u l * v l' * ∑ p ∈ s, ∑ b, c b * (f p l b * f p l' b) := by
  set F : ι → β → τ → τ → ℝ := fun p b l l' ↦ u l * v l' * (c b * (f p l b * f p l' b))
  have h1 : ∀ p b, c b * ((∑ l, u l * f p l b) * ∑ l', v l' * f p l' b) =
      ∑ l, ∑ l', F p b l l' := by
    intro p b
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun l' _ ↦ by simp only [F]; ring
  have h2 : ∀ l l', u l * v l' * ∑ p ∈ s, ∑ b, c b * (f p l b * f p l' b) =
      ∑ p ∈ s, ∑ b, F p b l l' := by
    intro l l'
    rw [mul_sum]
    exact sum_congr rfl fun p _ ↦ mul_sum _ _ _
  simp only [h1, h2]
  calc ∑ p ∈ s, ∑ b, ∑ l, ∑ l', F p b l l'
      = ∑ p ∈ s, ∑ l, ∑ b, ∑ l', F p b l l' := sum_congr rfl fun p _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ p ∈ s, ∑ b, ∑ l', F p b l l' := Finset.sum_comm
    _ = ∑ l, ∑ p ∈ s, ∑ l', ∑ b, F p b l l' :=
        sum_congr rfl fun l _ ↦ sum_congr rfl fun p _ ↦ Finset.sum_comm
    _ = ∑ l, ∑ l', ∑ p ∈ s, ∑ b, F p b l l' := sum_congr rfl fun l _ ↦ Finset.sum_comm

/-- **A bilinear double sum against small entries**, for all finite sets `s`, `t` and all real
`u`, `v`, `D`: if `|D l l'| ≤ E` for `l ∈ s` and `l' ∈ t`, then
`|∑ₗ ∑ₗ' uₗ vₗ' Dₗₗ'| ≤ E (∑ₗ |uₗ|) (∑ₗ' |vₗ'|)`. The absolute value goes inside the two
sums. -/
theorem abs_sum_sum_mul_mul_le_of_abs_le {σ τ : Type*} (s : Finset σ) (t : Finset τ) {E : ℝ}
    (u : σ → ℝ) (v : τ → ℝ) (D : σ → τ → ℝ) (hD : ∀ l ∈ s, ∀ l' ∈ t, |D l l'| ≤ E) :
    |∑ l ∈ s, ∑ l' ∈ t, u l * v l' * D l l'| ≤ E * (∑ l ∈ s, |u l|) * ∑ l' ∈ t, |v l'| := by
  calc |∑ l ∈ s, ∑ l' ∈ t, u l * v l' * D l l'|
      ≤ ∑ l ∈ s, |∑ l' ∈ t, u l * v l' * D l l'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, ∑ l' ∈ t, |u l * v l' * D l l'| :=
        sum_le_sum fun l _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ s, ∑ l' ∈ t, E * (|u l| * |v l'|) := by
        refine sum_le_sum fun l hl ↦ sum_le_sum fun l' hl' ↦ ?_
        rw [abs_mul, abs_mul, mul_comm E]
        exact mul_le_mul_of_nonneg_left (hD l hl l' hl') (by positivity)
    _ = E * (∑ l ∈ s, |u l|) * ∑ l' ∈ t, |v l'| := by
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        exact sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]

/-- **Two bilinear double sums whose entries agree up to a factor**, for all finite sets `s`,
`t` and all real `u`, `v`, `Γ`, `D`, `K`: if `|K Γ l l' - D l l'| ≤ E` for `l ∈ s` and `l' ∈ t`,
then `|K ∑ₗ ∑ₗ' uₗ vₗ' Γₗₗ' - ∑ₗ ∑ₗ' uₗ vₗ' Dₗₗ'| ≤ E (∑ₗ |uₗ|) (∑ₗ' |vₗ'|)`. The difference is
the double sum with the entries `K Γ - D`. -/
theorem abs_mul_sum_sum_sub_sum_sum_le {σ τ : Type*} (s : Finset σ) (t : Finset τ) {K E : ℝ}
    (u : σ → ℝ) (v : τ → ℝ) (Γ D : σ → τ → ℝ)
    (h : ∀ l ∈ s, ∀ l' ∈ t, |K * Γ l l' - D l l'| ≤ E) :
    |K * ∑ l ∈ s, ∑ l' ∈ t, u l * v l' * Γ l l' - ∑ l ∈ s, ∑ l' ∈ t, u l * v l' * D l l'| ≤
      E * (∑ l ∈ s, |u l|) * ∑ l' ∈ t, |v l'| := by
  have he : K * ∑ l ∈ s, ∑ l' ∈ t, u l * v l' * Γ l l' -
      ∑ l ∈ s, ∑ l' ∈ t, u l * v l' * D l l' =
      ∑ l ∈ s, ∑ l' ∈ t, u l * v l' * (K * Γ l l' - D l l') := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun l' _ ↦ by ring
  rw [he]
  exact abs_sum_sum_mul_mul_le_of_abs_le s t u v (fun l l' ↦ K * Γ l l' - D l l') h

/-! ### Two scalar steps -/

/-- If `|K S₁ - S₂| ≤ R` with `K, c > 0`, then `|S₁ / c - S₂ / (K c)| ≤ R / (K c)`. -/
theorem abs_div_sub_div_mul_le {S₁ S₂ K c R : ℝ} (hK : 0 < K) (hc : 0 < c)
    (h : |K * S₁ - S₂| ≤ R) : |S₁ / c - S₂ / (K * c)| ≤ R / (K * c) := by
  have e : S₁ / c - S₂ / (K * c) = (K * S₁ - S₂) / (K * c) := by
    rw [← mul_div_mul_left S₁ c hK.ne', sub_div]
  rw [e, abs_div, abs_of_pos (mul_pos hK hc)]
  exact div_le_div_of_nonneg_right h (mul_pos hK hc).le

/-- If `|x - y / c| ≤ R / c` and `ω ≥ 0`, then `|ω x - ω / c · y| ≤ ω / c · R`. -/
theorem abs_mul_sub_div_mul_le {ω x y c R : ℝ} (hω : 0 ≤ ω) (h : |x - y / c| ≤ R / c) :
    |ω * x - ω / c * y| ≤ ω / c * R := by
  have e : ω * x - ω / c * y = ω * (x - y / c) := by ring
  rw [e, abs_mul, abs_of_nonneg hω]
  exact (mul_le_mul_of_nonneg_left h hω).trans_eq (by ring)

end PDE.Analysis
