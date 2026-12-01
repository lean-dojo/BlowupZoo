/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Selfsimilar.WeightedRepresenters
public import Upstream.PDEAtlas.Analysis.Operator.GramCoordinates
public import PDE.Analysis.MeasureTheory.Lp.L2Pairing

/-!
# The Gram matrix of square integrable fields, from a bound on functions

## Motivation

A certificate bounds the coefficients `⟨f, qⱼ⟩` of every square integrable function `f` against
finitely many fields `qⱼ`: `∑ⱼ ⟨f, qⱼ⟩² ≤ Θ ‖f‖²`. A fixed-point argument asks for a bound of the
Gram matrix of the classes of the `qⱼ` in `L²(ℝⁿ)ⁿ`. Does the first give the second?

## The idea

A combination of the classes is the class of the combination of the functions. So the bound
on functions, applied to `f = ∑ₖ cₖ qₖ`, is the coordinate bound at `∑ₖ cₖ qₖ`, which bounds the
Gram quadratic form at `c`.

## Main results

* `sum_smul_massField` (all finite families of square integrable fields on `ℝⁿ`): a combination
  of mass fields is the mass field of the combination.
* `norm_massField` (all square integrable fields): the norm of the class is the `L²` norm of
  the function.
* `dotProduct_gram_massField_le` (all finite families, `Θ ≥ 0`): `cᵀ G c ≤ Θ |c|²` for the Gram
  matrix `G` of the mass fields, from `∑ⱼ (∫ ⟨f, qⱼ⟩)² ≤ Θ ∫ |f|²` for all `f ∈ L²`.

## Relations

`massField`, `inner_massField_massField` are in
`PDE/Fluid/NavierStokes/Selfsimilar/WeightedRepresenters.lean`, next to which this module
belongs; the step from coordinates to the Gram matrix is
`PDE.Analysis.dotProduct_gram_mulVec_le_of_sum_sq_inner_le`.

BlowupZoo's level 8 has cases of the first two results in dimension three: `massField_add`,
`massField_smul` (`NavierStokes/Nonuniqueness/Eigenvalue/EigenvalueBracket.lean`),
`massField_sub` (`Determinant/Reduction.lean`) and the squared norm
`Determinant.norm_massField_sq` (`Determinant/ReductionTrace.lean`). The links are not proved in
Lean: level 8 is not edited.

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Selfsimilar

open MeasureTheory
open scoped RealInnerProductSpace Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **A combination of mass fields is the mass field of the combination of the functions.** -/
theorem sum_smul_massField (g : ι → ℝ^n → ℝ^n) (hg : ∀ j, MemLp (g j) 2 volume) (c : ι → ℝ)
    (hf : MemLp (fun x ↦ ∑ j, c j • g j x) 2 volume) :
    ∑ j, c j • massField (g j) (hg j) = massField (fun x ↦ ∑ j, c j • g j x) hf := by
  ext i : 1
  refine Lp.ext ?_
  have hsum : (∑ j, c j • massField (g j) (hg j)) i =
      ∑ j, c j • (massField (g j) (hg j) i) := by
    simp
  rw [hsum]
  have hR := massField_apply_ae (fun x ↦ ∑ j, c j • g j x) hf i
  have h1 := Lp.coeFn_fun_finsetSum Finset.univ fun j ↦ c j • (massField (g j) (hg j) i)
  have h2 := fun j ↦ Lp.coeFn_smul (c j) (massField (g j) (hg j) i)
  simp only [SobolevSpace.domainMeasure, Measure.restrict_univ] at h1 h2 ⊢
  filter_upwards [h1, ae_all_iff.mpr h2,
    ae_all_iff.mpr fun j ↦ massField_apply_ae (g j) (hg j) i, hR] with x h1 h2 h3 h4
  rw [h1, h4]
  simp only [h2, h3, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]

/-- **The norm of a mass field is the `L²` norm of the function.** -/
theorem norm_massField (g : ℝ^n → ℝ^n) (hg : MemLp g 2 volume) :
    ‖massField g hg‖ = (eLpNorm g 2 volume).toReal := by
  refine (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_massField_massField, ← Lp.norm_toLp g hg,
    ← L2.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

/-- **A bound of the coefficients of every square integrable function is a bound of the Gram
matrix**: if `∑ⱼ (∫ ⟨f, qⱼ⟩)² ≤ Θ ∫ |f|²` for every `f ∈ L²(ℝⁿ)ⁿ`, then the Gram matrix `G` of the
classes of the `qⱼ` satisfies `cᵀ G c ≤ Θ ∑ⱼ cⱼ²`. -/
theorem dotProduct_gram_massField_le (q : ι → ℝ^n → ℝ^n) (hq : ∀ j, MemLp (q j) 2 volume)
    {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (h : ∀ f : ℝ^n → ℝ^n, MemLp f 2 volume →
      ∑ j, (∫ x, ⟪f x, q j x⟫) ^ 2 ≤ Θ * ∫ x, ‖f x‖ ^ 2) (c : ι → ℝ) :
    c ⬝ᵥ (Matrix.gram ℝ fun j ↦ massField (q j) (hq j)) *ᵥ c ≤ Θ * ∑ j, c j ^ 2 := by
  have hf : MemLp (fun x ↦ ∑ j, c j • q j x) 2 volume :=
    memLp_finsetSum _ fun j _ ↦ (hq j).const_smul (c j)
  refine PDE.Analysis.dotProduct_gram_mulVec_le_of_sum_sq_inner_le _ hΘ c ?_
  rw [sum_smul_massField q hq c hf]
  have h2 (i : ι) : ⟪massField (q i) (hq i), massField _ hf⟫ =
      ∫ x, ⟪∑ j, c j • q j x, q i x⟫ := by
    rw [inner_massField_massField]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)
  have h3 : ‖massField _ hf‖ ^ 2 = ∫ x, ‖∑ j, c j • q j x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_massField_massField]
    simp only [real_inner_self_eq_norm_sq]
  simp only [h2, h3]
  exact h _ hf

end NavierStokes.Selfsimilar
