/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.Representative
public import PDE.Fluid.NavierStokes.Selfsimilar.WeightedRepresenters

/-!
# The `L²` pairing of two `H¹` fields as an integral

## Motivation

Two fields of `H¹(ℝⁿ)ⁿ` are given by functions that represent them. Is their `L²` inner product
the integral of the pointwise inner product of the functions?

## The idea

Yes. The inner product of the mass coordinates is the sum over the components of the `L²`
inner products, each is the integral of the product of the components, and the sum of the
products is the pointwise inner product.

## Main results

* `NavierStokes.Stationary.inner_massCLM_eq_integral` (scope: all fields of `H¹(ℝⁿ)ⁿ`, all
  square integrable functions that represent them): `⟨w₁, w₂⟩_{L²} = ∫ ⟨U₁, U₂⟩`.

## Relations

`NavierStokes.Selfsimilar.inner_massField_massCLM` of PDEAtlas is the case in which the first
factor is the `L²` element made from a function. `Stationary.integral_norm_representative_sq`
is the case `w₁ = w₂` with the chosen representative. The component step is
`SobolevSpace.GraphSpace.inner_eq_integral_mul_of_ae`. The lemma belongs in
`PDE/Fluid/NavierStokes/Selfsimilar/WeightedRepresenters.lean`, next to
`inner_massField_massCLM`, since it uses `Selfsimilar.memLp_two_component` of that module.

## What stays open

Nothing here.
-/

@[expose] public section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Stationary

variable {n : ℕ}

/-- **The `L²` pairing of two `H¹` fields is the integral of the inner product of functions
that represent them**, for all fields `w₁`, `w₂` of `H¹(ℝⁿ)ⁿ` and all square integrable `U₁`,
`U₂` that agree almost everywhere with their representatives. -/
theorem inner_massCLM_eq_integral {w₁ w₂ : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))}
    {U₁ U₂ : ℝ^n → ℝ^n} (hU₁ : MemLp U₁ 2 volume) (hU₂ : MemLp U₂ 2 volume)
    (h₁ : representative w₁ =ᵐ[volume] U₁) (h₂ : representative w₂ =ᵐ[volume] U₂) :
    ⟪massCLM w₁, massCLM w₂⟫ = ∫ x, ⟪U₁ x, U₂ x⟫ := by
  rw [PiLp.inner_apply]
  have hterm (i : Fin n) : ⟪massCLM w₁ i, massCLM w₂ i⟫ = ∫ x, U₁ x i * U₂ x i :=
    inner_eq_integral_mul_of_ae
      (by filter_upwards [h₁] with x hx; rw [← hx]; rfl)
      (by filter_upwards [h₂] with x hx; rw [← hx]; rfl)
  have hint (i : Fin n) : Integrable (fun x ↦ U₁ x i * U₂ x i) volume := by
    have a := Selfsimilar.memLp_two_component hU₁ i
    have b := Selfsimilar.memLp_two_component hU₂ i
    simp only [domainMeasure, Measure.restrict_univ] at a b
    exact a.integrable_mul b
  simp only [hterm]
  rw [← integral_finsetSum _ fun i _ ↦ hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

end NavierStokes.Stationary
