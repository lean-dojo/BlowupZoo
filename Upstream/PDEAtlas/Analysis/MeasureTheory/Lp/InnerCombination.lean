/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.FiniteRankNorms
public import CAS.Analysis.Matrix.QuadraticFormBounds

/-!
# Pairings of combinations of `L²` functions

## Motivation

A computation encloses the integrals `∫ ⟨uᵢ, uⱼ⟩`, `∫ ⟨uᵢ, w⟩` and `∫ |w|²` of raw fields. The
fields of a proof are combinations `uᵢ - aᵢ w`, for example projections off a unit function.
Which numbers are the integrals `∫ ⟨uᵢ - aᵢ w, uⱼ - aⱼ w⟩`, also when each field is a row of
several functions, such as the columns of a gradient?

## The idea

The pointwise inner product is bilinear, and the integral is linear on integrable functions.
The product of two `L²` functions is integrable. So
`∫ ⟨u₁ - a w₁, u₂ - c w₂⟩ = ∫ ⟨u₁, u₂⟩ - c ∫ ⟨u₁, w₂⟩ - a ∫ ⟨u₂, w₁⟩ + a c ∫ ⟨w₁, w₂⟩`.
For rows of functions the same identity holds for the sums over the row, term by term.
A pairing of a field `A ψ` with any function, where `A` vanishes off a set, is an integral over
that set and sees `ψ` and the other function only there. A pairing of two such fields is the
case in which the other function is `A φ`.

## Main results

All of them hold for every measure space, every real inner product space of values and all
`L²` functions (scope: all).

* `integral_inner_sub_smul_right`: `∫ ⟨g, u - c w⟩ = ∫ ⟨g, u⟩ - c ∫ ⟨g, w⟩`.
* `integral_inner_sub_smul_sub_smul`: the expansion of `∫ ⟨u₁ - a w₁, u₂ - c w₂⟩`.
* `integral_sum_inner_sub_smul_sub_smul`: the same for finite rows, with
  `∫ ∑ₖ ⟨u₁ₖ - a w₁ₖ, u₂ₖ - c w₂ₖ⟩`.
* `integral_sum_norm_sq_sum_smul`, `integral_norm_sq_sum_smul`: for a finite family of rows
  `ψⱼₖ` and the matrix `D i j = ∫ ∑ₖ ⟨ψᵢₖ, ψⱼₖ⟩`, `∫ ∑ₖ |∑ⱼ cⱼ ψⱼₖ|² = cᵀ D c`; the case of one
  function in each row is `∫ |∑ⱼ cⱼ φⱼ|² = cᵀ D c` for `D i j = ∫ ⟨φᵢ, φⱼ⟩`.
* `memLp_clm_apply`: if an operator-valued function `A` is in `Lᵖ`, so is `x ↦ A(x) e` for every
  vector `e`. For `A = ∇u` these are the columns of the gradient.
* `integral_inner_smul_apply_left_eq_setIntegral` (scope: all measures, all sets `s`, all fields
  `A` of maps that vanish off `s`, all functions; no integrability and no linearity is asked):
  `∫ ⟨c A ψ, g⟩ = c ∫_s ⟨A ψ', g'⟩` for functions `ψ'`, `g'` that agree with `ψ`, `g` almost
  everywhere on `s`.
* `integral_inner_smul_apply_eq_setIntegral` (the same scope): its case `g = d A φ`,
  `∫ ⟨c A ψ, d A φ⟩ = c d ∫_s ⟨A ψ', A φ'⟩` for functions `ψ'`, `φ'` that agree with `ψ`, `φ` almost
  everywhere on `s`.

## Relations

The integrability of the products is `MeasureTheory.integrable_inner_of_memLp_two`. The module
belongs next to `PDE.Analysis.integral_inner_sub_integral_smul`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/UnitProjection.lean`), which pairs a function with
its own projection coefficient on the left; that lemma is not derived from the ones here. The
pointwise expansion of a squared norm is
`PDE.Analysis.norm_sq_sum_smul_eq_sum_inner`. `NavierStokes.Nonuniqueness.Exact.November` uses
the expansions for the projected Gram matrices of the odd inverse fields, and the forms
`cᵀ D c` to pass from a matrix of integrals to the hypotheses of
`NavierStokes.Selfsimilar.integral_norm_sq_sum_coord_smul_le_of_upper`
(`Candidates/OddGram.lean`). `integral_inner_smul_apply_eq_setIntegral` gives the Gram entries of
the fields `q_j = Q ψ̄_j / λ̄_j` as integrals over the ball where `Q` lives
(`November.integral_inner_qOdd_eq`, `Exact/Forcing/OddQRule.lean`; the statement
`November.integral_inner_qEven_eq` of the even fields is a case of it, with its own proof in
`Candidates/FiniteRankBounds.lean`). `integral_inner_smul_apply_left_eq_setIntegral` gives the
entries of the cross matrix of the fields `q_i` and the stored odd inverse fields as integrals
over the ball (`November.crossQPhiRawOdd_eq`, `Exact/OddFields/BallCrossNode.lean`).

## What stays open

The complex case is not stated.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory
open scoped ENNReal RealInnerProductSpace Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The pairing with a combination**, for all `L²` functions: `∫ ⟨g, u - c w⟩ = ∫ ⟨g, u⟩ -
c ∫ ⟨g, w⟩`. -/
theorem integral_inner_sub_smul_right {g u w : Ω → E} (hg : MemLp g 2 μ) (hu : MemLp u 2 μ)
    (hw : MemLp w 2 μ) (c : ℝ) :
    ∫ x, ⟪g x, u x - c • w x⟫ ∂μ = (∫ x, ⟪g x, u x⟫ ∂μ) - c * ∫ x, ⟪g x, w x⟫ ∂μ := by
  have i1 : Integrable (fun x ↦ ⟪g x, u x⟫) μ := integrable_inner_of_memLp_two hg hu
  have i2 : Integrable (fun x ↦ c * ⟪g x, w x⟫) μ :=
    (integrable_inner_of_memLp_two hg hw).const_mul c
  have hpt (x : Ω) : ⟪g x, u x - c • w x⟫ = ⟪g x, u x⟫ - c * ⟪g x, w x⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
  simp only [hpt]
  rw [integral_sub i1 i2, integral_const_mul]

/-- **The pairing of two combinations**, for all `L²` functions:
`∫ ⟨u₁ - a w₁, u₂ - c w₂⟩ = ∫ ⟨u₁, u₂⟩ - c ∫ ⟨u₁, w₂⟩ - a ∫ ⟨u₂, w₁⟩ + a c ∫ ⟨w₁, w₂⟩`. -/
theorem integral_inner_sub_smul_sub_smul {u₁ u₂ w₁ w₂ : Ω → E} (hu₁ : MemLp u₁ 2 μ)
    (hu₂ : MemLp u₂ 2 μ) (hw₁ : MemLp w₁ 2 μ) (hw₂ : MemLp w₂ 2 μ) (a c : ℝ) :
    ∫ x, ⟪u₁ x - a • w₁ x, u₂ x - c • w₂ x⟫ ∂μ =
      (∫ x, ⟪u₁ x, u₂ x⟫ ∂μ) - c * (∫ x, ⟪u₁ x, w₂ x⟫ ∂μ) - a * (∫ x, ⟪u₂ x, w₁ x⟫ ∂μ) +
        a * c * ∫ x, ⟪w₁ x, w₂ x⟫ ∂μ := by
  have i1 : Integrable (fun x ↦ ⟪u₁ x, u₂ x⟫) μ := integrable_inner_of_memLp_two hu₁ hu₂
  have i2 : Integrable (fun x ↦ c * ⟪u₁ x, w₂ x⟫) μ :=
    (integrable_inner_of_memLp_two hu₁ hw₂).const_mul c
  have i3 : Integrable (fun x ↦ a * ⟪u₂ x, w₁ x⟫) μ :=
    (integrable_inner_of_memLp_two hu₂ hw₁).const_mul a
  have i4 : Integrable (fun x ↦ a * c * ⟪w₁ x, w₂ x⟫) μ :=
    (integrable_inner_of_memLp_two hw₁ hw₂).const_mul (a * c)
  have i12 : Integrable (fun x ↦ ⟪u₁ x, u₂ x⟫ - c * ⟪u₁ x, w₂ x⟫) μ := i1.sub i2
  have i123 : Integrable
      (fun x ↦ ⟪u₁ x, u₂ x⟫ - c * ⟪u₁ x, w₂ x⟫ - a * ⟪u₂ x, w₁ x⟫) μ := i12.sub i3
  have hpt (x : Ω) : ⟪u₁ x - a • w₁ x, u₂ x - c • w₂ x⟫ =
      ⟪u₁ x, u₂ x⟫ - c * ⟪u₁ x, w₂ x⟫ - a * ⟪u₂ x, w₁ x⟫ + a * c * ⟪w₁ x, w₂ x⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (u₂ x) (w₁ x)]
    ring
  simp only [hpt]
  rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- **The pairing of two combinations of rows**, for all finite rows of `L²` functions:
`∫ ∑ₖ ⟨u₁ₖ - a w₁ₖ, u₂ₖ - c w₂ₖ⟩ = ∫ ∑ₖ ⟨u₁ₖ, u₂ₖ⟩ - c ∫ ∑ₖ ⟨u₁ₖ, w₂ₖ⟩ - a ∫ ∑ₖ ⟨u₂ₖ, w₁ₖ⟩ +
a c ∫ ∑ₖ ⟨w₁ₖ, w₂ₖ⟩`. With the columns of gradients as rows, the sums are the Frobenius inner
products. -/
theorem integral_sum_inner_sub_smul_sub_smul {κ : Type*} [Fintype κ] {u₁ u₂ w₁ w₂ : κ → Ω → E}
    (hu₁ : ∀ k, MemLp (u₁ k) 2 μ) (hu₂ : ∀ k, MemLp (u₂ k) 2 μ) (hw₁ : ∀ k, MemLp (w₁ k) 2 μ)
    (hw₂ : ∀ k, MemLp (w₂ k) 2 μ) (a c : ℝ) :
    ∫ x, ∑ k, ⟪u₁ k x - a • w₁ k x, u₂ k x - c • w₂ k x⟫ ∂μ =
      (∫ x, ∑ k, ⟪u₁ k x, u₂ k x⟫ ∂μ) - c * (∫ x, ∑ k, ⟪u₁ k x, w₂ k x⟫ ∂μ) -
        a * (∫ x, ∑ k, ⟪u₂ k x, w₁ k x⟫ ∂μ) + a * c * ∫ x, ∑ k, ⟪w₁ k x, w₂ k x⟫ ∂μ := by
  have hd (k : κ) : MemLp (fun x ↦ u₁ k x - a • w₁ k x) 2 μ :=
    (hu₁ k).sub ((hw₁ k).const_smul a)
  have he (k : κ) : MemLp (fun x ↦ u₂ k x - c • w₂ k x) 2 μ :=
    (hu₂ k).sub ((hw₂ k).const_smul c)
  have j0 (k : κ) : Integrable (fun x ↦ ⟪u₁ k x - a • w₁ k x, u₂ k x - c • w₂ k x⟫) μ :=
    integrable_inner_of_memLp_two (hd k) (he k)
  have j1 (k : κ) : Integrable (fun x ↦ ⟪u₁ k x, u₂ k x⟫) μ :=
    integrable_inner_of_memLp_two (hu₁ k) (hu₂ k)
  have j2 (k : κ) : Integrable (fun x ↦ ⟪u₁ k x, w₂ k x⟫) μ :=
    integrable_inner_of_memLp_two (hu₁ k) (hw₂ k)
  have j3 (k : κ) : Integrable (fun x ↦ ⟪u₂ k x, w₁ k x⟫) μ :=
    integrable_inner_of_memLp_two (hu₂ k) (hw₁ k)
  have j4 (k : κ) : Integrable (fun x ↦ ⟪w₁ k x, w₂ k x⟫) μ :=
    integrable_inner_of_memLp_two (hw₁ k) (hw₂ k)
  rw [integral_finsetSum Finset.univ fun k _ ↦ j0 k,
    integral_finsetSum Finset.univ fun k _ ↦ j1 k,
    integral_finsetSum Finset.univ fun k _ ↦ j2 k,
    integral_finsetSum Finset.univ fun k _ ↦ j3 k,
    integral_finsetSum Finset.univ fun k _ ↦ j4 k, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    integral_inner_sub_smul_sub_smul (hu₁ k) (hu₂ k) (hw₁ k) (hw₂ k) a c

/-- **The squared norm of a combination of rows of functions is the form of the matrix of
integrals**, for all finite families of finite rows of `L²` functions: with
`D i j = ∫ ∑ₖ ⟨ψᵢₖ, ψⱼₖ⟩`, `∫ ∑ₖ |∑ⱼ cⱼ ψⱼₖ|² = cᵀ D c`. -/
theorem integral_sum_norm_sq_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ψ : ι → κ → Ω → E} (hψ : ∀ j k, MemLp (ψ j k) 2 μ) {D : Matrix ι ι ℝ}
    (hD : ∀ i j, D i j = ∫ x, ∑ k, ⟪ψ i k x, ψ j k x⟫ ∂μ) (c : ι → ℝ) :
    ∫ x, ∑ k, ‖∑ j, c j • ψ j k x‖ ^ 2 ∂μ = c ⬝ᵥ D *ᵥ c := by
  have hint (i j : ι) : Integrable (fun x ↦ ∑ k, ⟪ψ i k x, ψ j k x⟫) μ :=
    integrable_finsetSum Finset.univ fun k _ ↦ integrable_inner_of_memLp_two (hψ i k) (hψ j k)
  have hterm (i j : ι) : Integrable (fun x ↦ (∑ k, ⟪ψ i k x, ψ j k x⟫) * c i * c j) μ :=
    ((hint i j).mul_const (c i)).mul_const (c j)
  have hrow (i : ι) : Integrable (fun x ↦ ∑ j, (∑ k, ⟪ψ i k x, ψ j k x⟫) * c i * c j) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  have hpt (x : Ω) : ∑ k, ‖∑ j, c j • ψ j k x‖ ^ 2 =
      ∑ i, ∑ j, (∑ k, ⟪ψ i k x, ψ j k x⟫) * c i * c j := by
    simp only [norm_sq_sum_smul_eq_sum_inner, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  calc ∫ x, ∑ k, ‖∑ j, c j • ψ j k x‖ ^ 2 ∂μ
      = ∫ x, ∑ i, ∑ j, (∑ k, ⟪ψ i k x, ψ j k x⟫) * c i * c j ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = ∑ i, ∑ j, (∫ x, ∑ k, ⟪ψ i k x, ψ j k x⟫ ∂μ) * c i * c j := by
        rw [integral_finsetSum Finset.univ fun i _ ↦ hrow i]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_mul_const]
    _ = c ⬝ᵥ D *ᵥ c := by
        rw [← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hD]

/-- **The squared norm of a combination of functions is the form of the matrix of integrals**,
for all finite families of `L²` functions: with `D i j = ∫ ⟨φᵢ, φⱼ⟩`,
`∫ |∑ⱼ cⱼ φⱼ|² = cᵀ D c`. It is `integral_sum_norm_sq_sum_smul` for rows of one function. -/
theorem integral_norm_sq_sum_smul {ι : Type*} [Fintype ι] {φ : ι → Ω → E}
    (hφ : ∀ j, MemLp (φ j) 2 μ) {D : Matrix ι ι ℝ}
    (hD : ∀ i j, D i j = ∫ x, ⟪φ i x, φ j x⟫ ∂μ) (c : ι → ℝ) :
    ∫ x, ‖∑ j, c j • φ j x‖ ^ 2 ∂μ = c ⬝ᵥ D *ᵥ c := by
  have h := integral_sum_norm_sq_sum_smul (κ := Unit) (ψ := fun j _ ↦ φ j) (fun j _ ↦ hφ j)
    (D := D) (fun i j ↦ by simp only [hD, Fintype.sum_unique]) c
  simpa only [Fintype.sum_unique] using h

/-- **A column of an operator-valued `Lᵖ` function is in `Lᵖ`**, for all normed spaces, all
exponents and all vectors `e`: evaluation at `e` is a bounded linear map. For `A = ∇u` the
function `x ↦ ∇u(x) e` is the derivative of `u` in the direction `e`. -/
theorem memLp_clm_apply {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℝ≥0∞} {A : Ω → F →L[ℝ] G} (hA : MemLp A p μ)
    (e : F) : MemLp (fun x ↦ A x e) p μ :=
  (ContinuousLinearMap.apply ℝ G e).comp_memLp' hA

/-- **The pairing of a field `c A ψ` with any function is an integral over the set off which
`A` vanishes**, for every measure, every set `s`, every field `A` of maps with `A x = 0` for
`x` off `s` (linear or not) and all functions: if `ψ'`, `g'` agree with `ψ`, `g` almost
everywhere on `s`, then `∫ ⟨c A ψ, g⟩ = c ∫_s ⟨A ψ', g'⟩`. No integrability is asked: the left
integrand vanishes off `s`, and on `s` the two integrands are equal almost everywhere. -/
theorem integral_inner_smul_apply_left_eq_setIntegral {F G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {s : Set Ω} {A : Ω → F → G} (hA : ∀ x, x ∉ s → ∀ v, A x v = 0)
    {ψ ψ' : Ω → F} {g g' : Ω → G} (c : ℝ) (hψ : ψ =ᵐ[μ.restrict s] ψ')
    (hg : g =ᵐ[μ.restrict s] g') :
    ∫ x, ⟪c • A x (ψ x), g x⟫ ∂μ = c * ∫ x in s, ⟪A x (ψ' x), g' x⟫ ∂μ := by
  have hsupp : ∀ x, x ∉ s → ⟪c • A x (ψ x), g x⟫ = 0 := fun x hx ↦ by
    rw [hA x hx]
    simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hψ, hg] with x hx1 hx2
  rw [hx1, hx2, real_inner_smul_left]

/-- **The pairing of two fields `c A ψ` and `d A φ` is an integral over the set off which `A`
vanishes**, for every measure, every set `s`, every field `A` of maps with `A x = 0` for `x`
off `s` (linear or not) and all functions: if `ψ'`, `φ'` agree with `ψ`, `φ` almost everywhere
on `s`, then `∫ ⟨c A ψ, d A φ⟩ = c d ∫_s ⟨A ψ', A φ'⟩`. No integrability is asked. It is
`integral_inner_smul_apply_left_eq_setIntegral` for the function `d A φ`, with the factor `d`
taken out of the integral over `s`. A certificate evaluates the right side for smooth
representatives. -/
theorem integral_inner_smul_apply_eq_setIntegral {F G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] {s : Set Ω} {A : Ω → F → G} (hA : ∀ x, x ∉ s → ∀ v, A x v = 0)
    {ψ φ ψ' φ' : Ω → F} (c d : ℝ) (hψ : ψ =ᵐ[μ.restrict s] ψ') (hφ : φ =ᵐ[μ.restrict s] φ') :
    ∫ x, ⟪c • A x (ψ x), d • A x (φ x)⟫ ∂μ = c * d * ∫ x in s, ⟪A x (ψ' x), A x (φ' x)⟫ ∂μ := by
  have hg : (fun x ↦ d • A x (φ x)) =ᵐ[μ.restrict s] fun x ↦ d • A x (φ' x) := by
    filter_upwards [hφ] with x hx
    rw [hx]
  have hd : ∫ x in s, ⟪A x (ψ' x), d • A x (φ' x)⟫ ∂μ =
      d * ∫ x in s, ⟪A x (ψ' x), A x (φ' x)⟫ ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_smul_right _ _ _)
  calc ∫ x, ⟪c • A x (ψ x), d • A x (φ x)⟫ ∂μ
      = c * ∫ x in s, ⟪A x (ψ' x), d • A x (φ' x)⟫ ∂μ :=
        integral_inner_smul_apply_left_eq_setIntegral hA c hψ hg
    _ = c * d * ∫ x in s, ⟪A x (ψ' x), A x (φ' x)⟫ ∂μ := by rw [hd, mul_assoc]

end PDE.Analysis
