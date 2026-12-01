/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Approximation.Density.Global
public import PDE.Spaces.Sobolev.Variational.Spaces.WholeSpaceL2Pairing
public import PDE.FDeriv.Operators
import PDE.Analysis.Integration.CompactByParts
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support
import PDE.Spaces.Sobolev.Approximation.Mollification.SobolevApproximation.RadialCutoffBounds
import PDE.Spaces.Sobolev.Foundations.Representatives.Algebra
import PDE.Spaces.Sobolev.Foundations.WeakDerivatives.Uniqueness
import Upstream.PDEAtlas.Analysis.MeasureTheory.LpNorm

/-!
# Testing an `L²` identity with functions of `H¹(ℝⁿ)`

## Motivation

A weak equation is tested with smooth compactly supported functions. When may it be tested with
a function that is only in `H¹`? Hou, Wang and Yang do this on p. 11 of arXiv:2509.25116v3:
"the weak equation may be tested against compactly supported `H¹` fields".

## The idea

If the coefficients `c₀, c₁, …, cₙ` are square integrable, the map
`U ↦ ∫ (c₀ U + Σⱼ cⱼ ∂ⱼU)` is a bounded linear functional on `H¹(ℝⁿ)`: it is a sum of `L²`
pairings with the coordinates of `U`. Smooth compactly supported functions are dense in
`H¹(ℝⁿ)`, so a functional of this kind that vanishes on them vanishes everywhere.

## Main results

* `SobolevSpace.GraphSpace.integral_mul_add_sum_mul_eq_zero_of_smooth` (scope: all dimensions,
  all square-integrable coefficients, all `U ∈ H¹(ℝⁿ)`): if `∫ (c₀ ψ + Σⱼ cⱼ ∂ⱼψ) = 0` for every
  test function `ψ`, then `∫ (c₀ U + Σⱼ cⱼ ∂ⱼU) = 0` for every `U ∈ H¹(ℝⁿ)`, with the weak
  derivatives of `U`.
* `SobolevSpace.GraphSpace.integrable_mul_add_sum_mul` (the same scope): the integrand is
  integrable.
* `SobolevSpace.GraphSpace.integral_cutoff_mul_eq_zero_of_smooth` (all dimensions, all
  coefficients that are square integrable on compact sets, all smooth compactly supported `χ`,
  all `U ∈ H¹(ℝⁿ)`): the identity may be tested with the compactly supported `H¹` function
  `χ U`, whose weak derivatives are `∂ⱼχ U + χ ∂ⱼU`.
* `SobolevSpace.GraphSpace.ae_eq_zero_of_hasWeakDerivativeOn` (all dimensions, all open sets):
  a weak derivative vanishes almost everywhere on an open set on which the function vanishes
  almost everywhere.
* `SobolevSpace.GraphSpace.integral_mul_add_sum_mul_eq_zero_of_ae_eq_zero` (the scope of the
  cutoff statement, all `U ∈ H¹(ℝⁿ)` that vanish almost everywhere outside a ball): the
  identity tested with `U` itself and its weak derivatives.
* `SobolevSpace.GraphSpace.integral_divergence_mul_mul_add_sum_eq_zero` (all dimensions, all
  bounded `C¹` fields `β` with bounded divergence, all `a, g ∈ H¹(ℝⁿ)`): integration by parts,
  `∫ ((div β a + β·∇a) g + (β·∇g) a) = 0`, with the integrability of the integrand.
* `SobolevSpace.GraphSpace.sum_integral_mul_add_integral_mul_eq_zero_of_smooth` (the scope of
  the first statement): the same statement with the integral split term by term.
* `SobolevSpace.GraphSpace.memLp_two_coeFn`, `memLp_mul_of_hasCompactSupport`: the coordinates
  of a member of `H¹(ℝⁿ)` are square integrable, and a function of `Lᵖ` times a continuous
  compactly supported function is in `Lᵖ`.

## Relations

Uses `globalApproximation_WkpSpace` (density), `integrable_and_integral_eq_inner`,
`HasWeakDerivativeOn.unique_ae`, `SobolevSpace.Approximation.radialCutoff` and
`PDE.Analysis.integral_mul_partialDeriv_eq_neg`.
`NavierStokes.Stationary.sum_inner_mulH1_partial_self_eq_zero` of PDEAtlas is proved by the
same density argument, written out for one quadratic form, and
`SobolevSpace.GraphSpace.inner_mul_deriv_add_inner_mul_deriv_univ` is the integration by parts
for one direction and a coefficient in `W^{1,∞}`, stated with `L²` pairings.
`SobolevSpace.GraphSpace.integral_energy_eq_of_tested_similarity` and the identities of
`NavierStokes.Stationary.sum_integral_convection_product_eq_zero` are applications.

## What stays open

Coefficients in `Lᵖ` with `p ≠ 2`, paired with the Sobolev embeddings of `H¹`.
-/

@[expose] public noncomputable section

open PDE (iteratedPartialDeriv)
open MeasureTheory Set Filter Topology
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert

namespace SobolevSpace.GraphSpace

variable {n : ℕ}

/-- For square-integrable coefficients `c₀, c₁, …, cₙ` and `U ∈ H¹(ℝⁿ)`, the function
`c₀ U + Σⱼ cⱼ ∂ⱼU` is integrable. -/
theorem integrable_mul_add_sum_mul {c₀ : ℝ^n → ℝ} {c : Fin n → ℝ^n → ℝ}
    (hc₀ : MemLp c₀ 2 volume) (hc : ∀ j, MemLp (c j) 2 volume) (U : H¹(ℝ^n)) :
    Integrable fun x ↦ c₀ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
      ∑ j, c j x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x := by
  have hm : ∀ V : DerivLp n 2 univ, MemLp (V : ℝ^n → ℝ) 2 volume := fun V ↦ by
    simpa only [domainMeasure, Measure.restrict_univ] using Lp.memLp V
  exact (hc₀.integrable_mul (q := 2) (hm _)).add
    (integrable_finsetSum _ fun j _ ↦ (hc j).integrable_mul (q := 2) (hm _))

/-- **Testing with `H¹` functions.** Let `c₀, c₁, …, cₙ` be square integrable on `ℝⁿ` with

`∫ (c₀ ψ + Σⱼ cⱼ ∂ⱼψ) = 0` for every smooth compactly supported `ψ`.

Then `∫ (c₀ U + Σⱼ cⱼ ∂ⱼU) = 0` for every `U ∈ H¹(ℝⁿ)`, where `∂ⱼU` is the weak derivative. The
left side is a bounded linear functional of `U ∈ H¹(ℝⁿ)`, and the smooth compactly supported
functions are dense. -/
theorem integral_mul_add_sum_mul_eq_zero_of_smooth {c₀ : ℝ^n → ℝ} {c : Fin n → ℝ^n → ℝ}
    (hc₀ : MemLp c₀ 2 volume) (hc : ∀ j, MemLp (c j) 2 volume)
    (h : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, (c₀ x * ψ x + ∑ j, c j x * ∂[j] ψ x) = 0)
    (U : H¹(ℝ^n)) :
    ∫ x, (c₀ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
      ∑ j, c j x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x) = 0 := by
  -- The coefficients as elements of `L²`.
  have hc₀' : MemLp c₀ 2 (domainMeasure n univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hc₀
  have hc' : ∀ j, MemLp (c j) 2 (domainMeasure n univ) := fun j ↦ by
    simpa only [domainMeasure, Measure.restrict_univ] using hc j
  have hC₀ : ((hc₀'.toLp c₀ : DerivLp n 2 univ) : ℝ^n → ℝ) =ᵐ[volume] c₀ := by
    simpa only [domainMeasure, Measure.restrict_univ] using hc₀'.coeFn_toLp
  have hC : ∀ j, (((hc' j).toLp (c j) : DerivLp n 2 univ) : ℝ^n → ℝ) =ᵐ[volume] c j := fun j ↦ by
    simpa only [domainMeasure, Measure.restrict_univ] using (hc' j).coeFn_toLp
  -- The functional, as a sum of `L²` pairings.
  set q : H¹(ℝ^n) → ℝ := fun A ↦
    inner ℝ (hc₀'.toLp c₀ : DerivLp n 2 univ) (wkpBaseCoordinateCLM A) +
      ∑ j, inner ℝ ((hc' j).toLp (c j) : DerivLp n 2 univ)
        (wkpCoordinateCLM (singleDerivIndex n j) A) with hqdef
  have hq : Continuous q :=
    (continuous_const.inner (wkpBaseCoordinateCLM (n := n) (m := 1) (p := 2)
      (Ω := univ)).continuous).add
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.inner (wkpCoordinateCLM (singleDerivIndex n j)).continuous)
  have hqint : ∀ A : H¹(ℝ^n), q A = ∫ x, (c₀ x * (wkpBaseCoordinateCLM A : ℝ^n → ℝ) x +
      ∑ j, c j x * (wkpCoordinateCLM (singleDerivIndex n j) A : ℝ^n → ℝ) x) := fun A ↦ by
    have h0 := integrable_and_integral_eq_inner
      (f := fun x ↦ c₀ x * (wkpBaseCoordinateCLM A : ℝ^n → ℝ) x) hC₀
      (Filter.EventuallyEq.refl _ _) (.of_forall fun x ↦ rfl)
    have hj := fun j ↦ integrable_and_integral_eq_inner
      (f := fun x ↦ c j x * (wkpCoordinateCLM (singleDerivIndex n j) A : ℝ^n → ℝ) x) (hC j)
      (Filter.EventuallyEq.refl _ _) (.of_forall fun x ↦ rfl)
    rw [integral_add h0.1 (integrable_finsetSum _ fun j _ ↦ (hj j).1),
      integral_finsetSum _ fun j _ ↦ (hj j).1, h0.2]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (hj j).2.symm)
  -- The functional vanishes on the smooth compactly supported functions.
  have hsmooth : ∀ (f : ℝ^n → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f),
      q (mkWkpSpaceOnOfContDiff (n := n) (k := 1) (p := 2) (Ω := univ) f hf hcs) = 0 := by
    intro f hf hcs
    have hcoord : ∀ α : DerivIndex n 1,
        ((mkWkpSpaceOnOfContDiff (n := n) (k := 1) (p := 2) (Ω := univ) f hf hcs :
          WkpAmbientOn n 1 2 univ) α : ℝ^n → ℝ) =ᵐ[volume]
          fun x ↦ iteratedPartialDeriv α.toList f x := fun α ↦ by
      simpa only [domainMeasure, Measure.restrict_univ] using
        mkWkpSpaceOnOfContDiff_apply_ae (n := n) (k := 1) (p := 2) (Ω := univ) f hf hcs α
    rw [hqint, ← h f hf hcs]
    refine integral_congr_ae ?_
    filter_upwards [hcoord (baseIndex n 1),
      ae_all_iff.mpr fun j ↦ hcoord (singleDerivIndex n j)] with x h0 hj
    simp only [wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply, h0, hj, baseIndex_toList,
      singleDerivIndex_toList, iteratedPartialDeriv]
  -- Density.
  obtain ⟨f, hf, hcs, hconv⟩ := globalApproximation_WkpSpace (n := n) (p := 2)
    (Approximation.standardMollifier n) (by norm_num) 1 U
  have htend : Tendsto (fun m ↦ mkWkpSpaceOnOfContDiff (n := n) (k := 1) (p := 2) (Ω := univ)
      (f m) (hf m) (hcs m)) atTop (𝓝 U) := tendsto_iff_norm_sub_tendsto_zero.mpr hconv
  rw [← hqint]
  exact tendsto_nhds_unique ((hq.tendsto U).comp htend)
    (tendsto_const_nhds.congr fun m ↦ (hsmooth (f m) (hf m) (hcs m)).symm)

/-- The function of an element of `L²` over the whole space is square integrable for the
Lebesgue measure. This holds in particular for the coordinates of a member of `H¹(ℝⁿ)`. -/
theorem memLp_two_coeFn (V : DerivLp n 2 univ) : MemLp (V : ℝ^n → ℝ) 2 volume := by
  simpa only [domainMeasure, Measure.restrict_univ] using Lp.memLp V

/-- A function in `Lᵖ` times a continuous compactly supported function is in `Lᵖ`. -/
theorem memLp_mul_of_hasCompactSupport {p : ℝ≥0∞} {f φ : ℝ^n → ℝ} (hf : MemLp f p volume)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) : MemLp (fun x ↦ f x * φ x) p volume := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  exact hf.mul_bounded hφ.aestronglyMeasurable fun x ↦ (Real.norm_eq_abs _).ge.trans (hC x)

/-- **Testing with `H¹` functions, term by term.** Let `pⱼ` and `qⱼ` be square integrable with
`∫ ((Σⱼ pⱼ) ψ + Σⱼ qⱼ ∂ⱼψ) = 0` for every smooth compactly supported `ψ`. Then for every
`g ∈ H¹(ℝⁿ)` each `pⱼ g` and each `qⱼ ∂ⱼg` is integrable and `Σⱼ (∫ pⱼ g + ∫ qⱼ ∂ⱼg) = 0`. It is
`integral_mul_add_sum_mul_eq_zero_of_smooth` with `c₀ = Σⱼ pⱼ`, and the integral split. -/
theorem sum_integral_mul_add_integral_mul_eq_zero_of_smooth {p q : Fin n → ℝ^n → ℝ}
    (hp : ∀ j, MemLp (p j) 2 volume) (hq : ∀ j, MemLp (q j) 2 volume)
    (h : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, ((∑ j, p j x) * ψ x + ∑ j, q j x * ∂[j] ψ x) = 0)
    (g : H¹(ℝ^n)) :
    (∀ j : Fin n, Integrable fun x ↦ p j x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) ∧
    (∀ j : Fin n, Integrable fun x ↦
      q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) ∧
    ∑ j : Fin n, ((∫ x, p j x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
      ∫ x, q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) = 0 := by
  have i₁ : ∀ j : Fin n,
      Integrable fun x ↦ p j x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x := fun j ↦
    (hp j).integrable_mul (q := 2) (memLp_two_coeFn (wkpBaseCoordinateCLM g))
  have i₂ : ∀ j : Fin n, Integrable fun x ↦
      q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x := fun j ↦
    (hq j).integrable_mul (q := 2) (memLp_two_coeFn (wkpCoordinateCLM (singleDerivIndex n j) g))
  have hc₀ : MemLp (fun x ↦ ∑ j, p j x) 2 volume := memLp_finsetSum _ fun j _ ↦ hp j
  have key : ∫ x, ((∑ j, p j x) * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
      ∑ j, q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) = 0 :=
    integral_mul_add_sum_mul_eq_zero_of_smooth (c₀ := fun x ↦ ∑ j, p j x) (c := q) hc₀ hq h g
  refine ⟨i₁, i₂, ?_⟩
  calc ∑ j : Fin n, ((∫ x, p j x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
        ∫ x, q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x)
      = (∫ x, ∑ j, p j x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
          ∫ x, ∑ j, q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x := by
        rw [Finset.sum_add_distrib, integral_finsetSum _ fun j _ ↦ i₁ j,
          integral_finsetSum _ fun j _ ↦ i₂ j]
    _ = ∫ x, ((∑ j, p j x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
          ∑ j, q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) :=
        (integral_add (integrable_finsetSum _ fun j _ ↦ i₁ j)
          (integrable_finsetSum _ fun j _ ↦ i₂ j)).symm
    _ = ∫ x, ((∑ j, p j x) * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
          ∑ j, q j x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) :=
        integral_congr_ae (.of_forall fun x ↦ by simp only [Finset.sum_mul])
    _ = 0 := key

/-- The algebra behind testing with a product: `(k₀ χ + Σⱼ kⱼ ∂ⱼχ) ψ + Σⱼ (kⱼ χ) ∂ⱼψ` is
`k₀ (χ ψ) + Σⱼ kⱼ (∂ⱼχ ψ + χ ∂ⱼψ)`. -/
private theorem cutoff_algebra (k₀ χ ψ : ℝ) (k dχ dψ : Fin n → ℝ) :
    (k₀ * χ + ∑ j, k j * dχ j) * ψ + ∑ j, k j * χ * dψ j =
      k₀ * (χ * ψ) + ∑ j, k j * (dχ j * ψ + χ * dψ j) := by
  rw [add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib, mul_assoc]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- **Testing with compactly supported `H¹` functions.** Let `k₀, k₁, …, kₙ` be square
integrable on compact sets (their products with continuous compactly supported functions are
square integrable), with

`∫ (k₀ ψ + Σⱼ kⱼ ∂ⱼψ) = 0` for every smooth compactly supported `ψ`.

Then the identity holds for the test function `χ U`, for every smooth compactly supported `χ`
and every `U ∈ H¹(ℝⁿ)`: the integrand `k₀ (χ U) + Σⱼ kⱼ (∂ⱼχ U + χ ∂ⱼU)` is integrable and its
integral is zero. The functions `χ U` are the compactly supported functions of `H¹(ℝⁿ)`, and
`∂ⱼχ U + χ ∂ⱼU` is the weak derivative of `χ U`. -/
theorem integral_cutoff_mul_eq_zero_of_smooth {k₀ : ℝ^n → ℝ} {k : Fin n → ℝ^n → ℝ}
    (hk₀ : ∀ φ : ℝ^n → ℝ, Continuous φ → HasCompactSupport φ →
      MemLp (fun x ↦ k₀ x * φ x) 2 volume)
    (hk : ∀ (j : Fin n) (φ : ℝ^n → ℝ), Continuous φ → HasCompactSupport φ →
      MemLp (fun x ↦ k j x * φ x) 2 volume)
    (h : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, (k₀ x * ψ x + ∑ j, k j x * ∂[j] ψ x) = 0)
    {χ : ℝ^n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (U : H¹(ℝ^n)) :
    Integrable (fun x ↦ k₀ x * (χ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x) +
      ∑ j, k j x * (∂[j] χ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
        χ x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x)) ∧
    ∫ x, (k₀ x * (χ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x) +
      ∑ j, k j x * (∂[j] χ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
        χ x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x)) = 0 := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  have hc₀ : MemLp (fun x ↦ k₀ x * χ x + ∑ j, k j x * ∂[j] χ x) 2 volume :=
    (hk₀ χ hχ.continuous hχc).add (memLp_finsetSum _ fun j _ ↦
      hk j _ (hχ1.continuous_partialDeriv j) (hχc.partialDeriv j))
  have hc : ∀ j, MemLp (fun x ↦ k j x * χ x) 2 volume := fun j ↦ hk j χ hχ.continuous hχc
  have hbase : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, ((k₀ x * χ x + ∑ j, k j x * ∂[j] χ x) * ψ x + ∑ j, k j x * χ x * ∂[j] ψ x) = 0 := by
    intro ψ hψ hψc
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    rw [← h (fun y ↦ χ y * ψ y) (hχ.mul hψ) hχc.mul_right]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [cutoff_algebra]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [PDE.partialDeriv_mul (hχ1.differentiable one_ne_zero x)
      (hψ1.differentiable one_ne_zero x)]
  have hpt : ∀ x, k₀ x * (χ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x) +
      ∑ j, k j x * (∂[j] χ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
        χ x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x) =
      (k₀ x * χ x + ∑ j, k j x * ∂[j] χ x) * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
        ∑ j, k j x * χ x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x :=
    fun x ↦ (cutoff_algebra _ _ _ _ _ _).symm
  refine ⟨(integrable_mul_add_sum_mul hc₀ hc U).congr (.of_forall fun x ↦ (hpt x).symm), ?_⟩
  rw [integral_congr_ae (.of_forall hpt)]
  exact integral_mul_add_sum_mul_eq_zero_of_smooth hc₀ hc hbase U

/-- **Weak derivatives are local.** If `f` vanishes almost everywhere on an open set `Ω` and
`g` is a weak derivative `∂^α f` on `ℝⁿ`, then `g` vanishes almost everywhere on `Ω`. -/
theorem ae_eq_zero_of_hasWeakDerivativeOn {Ω : Set (ℝ^n)} (hΩ : IsOpen Ω) {α : List (Fin n)}
    {f g : ℝ^n → ℝ} (h : HasWeakDerivativeOn univ α f g) (hf : ∀ᵐ x, x ∈ Ω → f x = 0) :
    ∀ᵐ x, x ∈ Ω → g x = 0 := by
  have hf' : (fun _ : ℝ^n ↦ (0 : ℝ)) =ᵐ[domainMeasure n Ω] f := by
    simp only [domainMeasure]
    exact (ae_restrict_iff' hΩ.measurableSet).mpr (hf.mono fun x hx hxΩ ↦ (hx hxΩ).symm)
  have h0 := (hasWeakDerivativeOn_zero Ω α).congr_ae hf' (Filter.EventuallyEq.refl _ _)
  have h1 := HasWeakDerivativeOn.unique_ae hΩ (h.mono hΩ.measurableSet (subset_univ Ω)) h0
  simp only [domainMeasure] at h1
  exact (ae_restrict_iff' hΩ.measurableSet).mp h1

/-- **Testing with a compactly supported `H¹` function**, in terms of the function itself. Let
`k₀, k₁, …, kₙ` be square integrable on compact sets with `∫ (k₀ ψ + Σⱼ kⱼ ∂ⱼψ) = 0` for every
smooth compactly supported `ψ`, and let `U ∈ H¹(ℝⁿ)` vanish almost everywhere outside a ball.
Then `k₀ U + Σⱼ kⱼ ∂ⱼU` is integrable and `∫ (k₀ U + Σⱼ kⱼ ∂ⱼU) = 0`, with the weak derivatives
of `U`. It is `integral_cutoff_mul_eq_zero_of_smooth` for a cutoff `χ` that is `1` on the
ball: there `χ U = U` and `∂ⱼχ U + χ ∂ⱼU = ∂ⱼU`, and outside the ball `U` and its weak
derivatives vanish almost everywhere. -/
theorem integral_mul_add_sum_mul_eq_zero_of_ae_eq_zero {k₀ : ℝ^n → ℝ} {k : Fin n → ℝ^n → ℝ}
    (hk₀ : ∀ φ : ℝ^n → ℝ, Continuous φ → HasCompactSupport φ →
      MemLp (fun x ↦ k₀ x * φ x) 2 volume)
    (hk : ∀ (j : Fin n) (φ : ℝ^n → ℝ), Continuous φ → HasCompactSupport φ →
      MemLp (fun x ↦ k j x * φ x) 2 volume)
    (h : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      ∫ x, (k₀ x * ψ x + ∑ j, k j x * ∂[j] ψ x) = 0)
    (U : H¹(ℝ^n)) {R : ℝ}
    (hU : ∀ᵐ x, R < ‖x‖ → (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x = 0) :
    Integrable (fun x ↦ k₀ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
      ∑ j, k j x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x) ∧
    ∫ x, (k₀ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
      ∑ j, k j x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x) = 0 := by
  obtain ⟨ρ, hρ0, hρR⟩ : ∃ ρ : ℝ, 0 < ρ ∧ R < ρ :=
    ⟨max R 0 + 1, by positivity, by linarith [le_max_left R 0]⟩
  obtain ⟨hi, hz⟩ := integral_cutoff_mul_eq_zero_of_smooth hk₀ hk h
    (Approximation.radialCutoff_contDiff (n := n) ρ)
    (Approximation.radialCutoff_hasCompactSupport hρ0) U
  have hΩ : IsOpen {x : ℝ^n | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
  have hw : ∀ j : Fin n, HasWeakDerivativeOn univ [j] (wkpBaseCoordinateCLM U : ℝ^n → ℝ)
      (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) := fun j ↦ by
    simpa only [wkpBaseCoordinateCLM_apply, wkpCoordinateCLM_apply, singleDerivIndex_toList]
      using U.property (singleDerivIndex n j)
  have hUj : ∀ j : Fin n, ∀ᵐ x, R < ‖x‖ →
      (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x = 0 := fun j ↦
    ae_eq_zero_of_hasWeakDerivativeOn hΩ (hw j) hU
  have hae : (fun x ↦ k₀ x * (Approximation.radialCutoff ρ x *
        (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x) +
      ∑ j, k j x * (∂[j] (Approximation.radialCutoff ρ) x *
          (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
        Approximation.radialCutoff ρ x *
          (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x)) =ᵐ[volume]
      fun x ↦ k₀ x * (wkpBaseCoordinateCLM U : ℝ^n → ℝ) x +
        ∑ j, k j x * (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x := by
    filter_upwards [hU, ae_all_iff.mpr hUj] with x h0 hj
    by_cases hx : R < ‖x‖
    · simp only [h0 hx, hj _ hx, mul_zero, add_zero, Finset.sum_const_zero]
    · have hxρ : ‖x‖ < ρ := (not_lt.mp hx).trans_lt hρR
      simp only [Approximation.radialCutoff_eq_one hρ0 hxρ.le,
        Approximation.partialDeriv_radialCutoff_eq_zero _ hρ0 (Or.inl hxρ), zero_mul, one_mul,
        zero_add]
  exact ⟨hi.congr hae, (integral_congr_ae hae).symm.trans hz⟩

/-- The algebra of the classical divergence theorem for the product `α ψ` and the field
`β`. -/
private theorem divergence_algebra (α ψ : ℝ) (d β dα dψ : Fin n → ℝ) :
    ((∑ j, d j) * α + ∑ j, β j * dα j) * ψ + ∑ j, β j * α * dψ j =
      ∑ j, (α * ψ * d j + (dα j * ψ + α * dψ j) * β j) := by
  simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The two ways of grouping `d a g + Σⱼ βⱼ (∂ⱼa g + a ∂ⱼg)`. -/
private theorem parts_algebra (d a g : ℝ) (β da dg : Fin n → ℝ) :
    (d * g + ∑ j, β j * dg j) * a + ∑ j, β j * g * da j =
      (d * a + ∑ j, β j * da j) * g + ∑ j, β j * a * dg j := by
  simp only [add_mul, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- **Integration by parts in `H¹(ℝⁿ)` against a bounded field.** Let `β` be a bounded `C¹`
vector field on `ℝⁿ` with bounded divergence. For all `a, g ∈ H¹(ℝⁿ)` the function
`(div β a + β·∇a) g + (β·∇g) a` is integrable and

`∫ ((div β a + β·∇a) g + (β·∇g) a) = 0`,

with the weak gradients of `a` and `g`. For smooth compactly supported `a` and `g` this is the
divergence theorem for `a g β`; the general case follows by density, in `g` and then in
`a`. -/
theorem integral_divergence_mul_mul_add_sum_eq_zero {β : ℝ^n → ℝ^n} (hβ : ContDiff ℝ 1 β)
    {M M' : ℝ} (hβb : ∀ x, ‖β x‖ ≤ M) (hdivb : ∀ x, |PDE.divergence β x| ≤ M')
    (a g : H¹(ℝ^n)) :
    Integrable (fun x ↦ (PDE.divergence β x * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x +
        ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x) *
          (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
      ∑ j, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) ∧
    ∫ x, ((PDE.divergence β x * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x +
        ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x) *
          (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
      ∑ j, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) = 0 := by
  have hβj : ∀ j : Fin n, ContDiff ℝ 1 fun x ↦ β x j := fun j ↦
    (EuclideanSpace.proj j : ℝ^n →L[ℝ] ℝ).contDiff.comp hβ
  have hβjb : ∀ (j : Fin n) (x : ℝ^n), |β x j| ≤ M := fun j x ↦
    ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le (β x) j)).trans (hβb x)
  have hdivc : Continuous (PDE.divergence β) :=
    continuous_finsetSum _ fun j _ ↦ (hβj j).continuous_partialDeriv j
  -- The case of a smooth compactly supported `a`.
  have hstep : ∀ α : ℝ^n → ℝ, ContDiff ℝ (⊤ : ℕ∞) α → HasCompactSupport α → ∀ G : H¹(ℝ^n),
      ∫ x, ((PDE.divergence β x * α x + ∑ j, β x j * ∂[j] α x) *
          (wkpBaseCoordinateCLM G : ℝ^n → ℝ) x +
        ∑ j, β x j * α x * (wkpCoordinateCLM (singleDerivIndex n j) G : ℝ^n → ℝ) x) = 0 := by
    intro α hα hαc G
    have hα1 : ContDiff ℝ 1 α := hα.of_le (by simp)
    have hc₀ : MemLp (fun x ↦ PDE.divergence β x * α x + ∑ j, β x j * ∂[j] α x) 2 volume :=
      ((hdivc.mul hα.continuous).memLp_of_hasCompactSupport hαc.mul_left).add
        (memLp_finsetSum _ fun j _ ↦
          ((hβj j).continuous.mul (hα1.continuous_partialDeriv j)).memLp_of_hasCompactSupport
            (hαc.partialDeriv j).mul_left)
    have hc : ∀ j, MemLp (fun x ↦ β x j * α x) 2 volume := fun j ↦
      ((hβj j).continuous.mul hα.continuous).memLp_of_hasCompactSupport hαc.mul_left
    refine integral_mul_add_sum_mul_eq_zero_of_smooth hc₀ hc (fun ψ hψ hψc ↦ ?_) G
    have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hη : ContDiff ℝ 1 fun x ↦ α x * ψ x := hα1.mul hψ1
    have hηc : HasCompactSupport fun x ↦ α x * ψ x := hαc.mul_right
    have hl : ∀ j : Fin n, Integrable fun x ↦ α x * ψ x * ∂[j] (fun y ↦ β y j) x := fun j ↦
      (hη.continuous.mul ((hβj j).continuous_partialDeriv j)).integrable_of_hasCompactSupport
        hηc.mul_right
    have hr : ∀ j : Fin n, Integrable fun x ↦ ∂[j] (fun y ↦ α y * ψ y) x * β x j := fun j ↦
      ((hη.continuous_partialDeriv j).mul (hβj j).continuous).integrable_of_hasCompactSupport
        (hηc.partialDeriv j).mul_right
    have hlr : ∀ j : Fin n, Integrable fun x ↦ α x * ψ x * ∂[j] (fun y ↦ β y j) x +
        ∂[j] (fun y ↦ α y * ψ y) x * β x j := fun j ↦ (hl j).add (hr j)
    have hsum : ∫ x, ∑ j, (α x * ψ x * ∂[j] (fun y ↦ β y j) x +
        ∂[j] (fun y ↦ α y * ψ y) x * β x j) = 0 := by
      rw [integral_finsetSum _ fun j _ ↦ hlr j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_add (hl j) (hr j),
        PDE.Analysis.integral_mul_partialDeriv_eq_neg j hη (hβj j) hηc, neg_add_cancel]
    rw [← hsum]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    simp only [PDE.partialDeriv_mul (hα1.differentiable one_ne_zero x)
      (hψ1.differentiable one_ne_zero x)]
    exact divergence_algebra (α x) (ψ x) (fun j ↦ ∂[j] (fun y ↦ β y j) x) (fun j ↦ β x j)
      (fun j ↦ ∂[j] α x) (fun j ↦ ∂[j] ψ x)
  -- The general case: density in `a` for a fixed `g`.
  have hc₀ : MemLp (fun x ↦ PDE.divergence β x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
      ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) 2 volume :=
    ((memLp_two_coeFn _).bounded_mul hdivc.aestronglyMeasurable hdivb).add
      (memLp_finsetSum _ fun j _ ↦
        (memLp_two_coeFn _).bounded_mul (hβj j).continuous.aestronglyMeasurable (hβjb j))
  have hc : ∀ j, MemLp (fun x ↦ β x j * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) 2 volume :=
    fun j ↦ (memLp_two_coeFn _).bounded_mul (hβj j).continuous.aestronglyMeasurable (hβjb j)
  have hpt : ∀ x, (PDE.divergence β x * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x +
        ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x) *
          (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
      ∑ j, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x =
      (PDE.divergence β x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
        ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) *
          (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x +
      ∑ j, β x j * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x :=
    fun x ↦ (parts_algebra _ _ _ _ _ _).symm
  refine ⟨(integrable_mul_add_sum_mul hc₀ hc a).congr (.of_forall fun x ↦ (hpt x).symm), ?_⟩
  rw [integral_congr_ae (.of_forall hpt)]
  refine integral_mul_add_sum_mul_eq_zero_of_smooth hc₀ hc (fun α hα hαc ↦ ?_) a
  rw [← hstep α hα hαc g]
  exact integral_congr_ae (.of_forall fun x ↦ parts_algebra _ _ _ _ _ _)

end SobolevSpace.GraphSpace
