/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.Incompressible.LerayProjection
public import PDE.Spaces.Sobolev.Calculus.IsolatedPoint
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder
public import PDE.FDeriv.Operators
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# A square integrable gradient pairs to zero with the divergence-free fields of `L²`

## Motivation

Let `p` be a function on `ℝⁿ` and `f` a square integrable field that is divergence free in the
sense of distributions. When is `∫ ∇p · f = 0`, for functions and not for classes?

## The idea

For a test function `p` the integral is zero by the definition of the weak divergence. The test
functions are dense in `H¹(ℝⁿ)` and the pairing with a fixed `f ∈ L²` is continuous in the `H¹`
norm, so it is zero for every `p ∈ H¹(ℝⁿ)`. PDEAtlas has this for classes. A function in `L²`
whose weak partial derivatives are functions in `L²` is a representative of an element of
`H¹(ℝⁿ)`, with these derivatives as its weak gradient. So the pairing of the two functions is the
pairing of the two classes, and it is zero. Nothing is asked of `p` at any point: no continuity,
and no decay beyond square integrability.

## Main results

All for every dimension `n`, every `p` as stated and every `f ∈ L²(ℝⁿ)ⁿ` that is divergence free
in the sense of distributions (scope: all).

* `integral_inner_wkpGradient_eq_zero`: `∫ ⟨∇P, f⟩ = 0` for the weak gradient of `P ∈ H¹(ℝⁿ)`.
* `integral_inner_eq_zero_of_weakGradient`: `∫ ⟨g, f⟩ = 0` when `g ∈ L²` is the weak gradient of
  a function `p ∈ L²`.
* `integral_inner_gradient_eq_zero_of_memLp`: `∫ ⟨gradient p, f⟩ = 0` when the classical partial
  derivatives of `p ∈ L²` are in `L²` and are its weak derivatives on `ℝⁿ`.
* `integral_inner_gradient_eq_zero_of_contDiffAt_off_zero`: the same for `p ∈ L²` that is
  continuously differentiable away from the origin, with partial derivatives in `L²`, in
  dimension at least two.

## Relations

The statement for classes is `inner_solenoidal_wkpGradient_eq_zero`
(`PDE/Fluid/Incompressible/LerayProjection.lean`), with `toLp_mem_l2Solenoidal` for the class of
`f`. The element of `H¹` is `SobolevSpace.GraphSpace.exists_of_weakGradient`. The weak
derivative across the origin is
`SobolevSpace.hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero`.
`NavierStokes.Nonuniqueness.integral_inner_gradient_eq_zero` has the same conclusion for a
smooth compactly supported divergence-free `f` and a locally integrable `p` in dimension three.
Neither statement contains the other.
`IncompressibleFlow.Stokes.inner_gradient_force_eq_zero`
(`PDE/Fluid/Stokes/Variational/GradientForce.lean`) is the neighbour on a domain: an `L²` weak
gradient is orthogonal to every divergence-free field of `H¹₀(Ω)`.
BlowupZoo uses the third result for the stored pressures
of Hou, Wang and Yang (`NavierStokes/Nonuniqueness/Exact/Candidates/ResidualPressure.lean`).

## What stays open

A gradient in `L²` of a locally integrable function that is not in `L²` also pairs to zero with
these fields, in every dimension. The proof needs a cut-off at infinity, and it is not here.
-/

@[expose] public section

namespace IncompressibleFlow

open SobolevSpace SobolevSpace.GraphSpace MeasureTheory
open scoped ENNReal Sobolev RealInnerProductSpace

variable {n : ℕ}

/-- **The weak gradient of an element of `H¹(ℝⁿ)` pairs to zero with every divergence-free
field of `L²`**, for functions: if `f` is square integrable and divergence free in the sense of
distributions, then `∫ ⟨∇P, f⟩ = 0`. This is `inner_solenoidal_wkpGradient_eq_zero` with the
class of `f`. -/
theorem integral_inner_wkpGradient_eq_zero (P : H¹(ℝ^n)) {f : ℝ^n → ℝ^n}
    (hf : MemLp f 2 volume) (hdiv : DistributionallyDivergenceFree f) :
    ∫ x, ⟪wkpGradientCLM P x, f x⟫ = 0 := by
  have hf' : MemLp f 2 (domainMeasure n Set.univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hf
  have hi : inner ℝ (hf'.toLp f) (wkpGradientCLM P) =
      ∫ x, ⟪wkpGradientCLM P x, f x⟫ ∂(domainMeasure n Set.univ) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf'.coeFn_toLp] with x hx
    rw [hx, real_inner_comm]
  have h0 := inner_solenoidal_wkpGradient_eq_zero (hf'.toLp f)
    (toLp_mem_l2Solenoidal hf' hdiv) P
  rw [hi] at h0
  simpa only [domainMeasure, Measure.restrict_univ] using h0

/-- **A weak gradient in `L²` of a function in `L²` pairs to zero with every divergence-free
field of `L²`.** Let `p` be square integrable on `ℝⁿ` and let the square integrable field `g`
be its weak gradient: `gᵢ` is the weak derivative of `p` in the direction `i`. If `f` is square
integrable and divergence free in the sense of distributions, then `∫ ⟨g, f⟩ = 0`. The function
`p` is a representative of an element of `H¹(ℝⁿ)`, whose weak gradient is `g`. -/
theorem integral_inner_eq_zero_of_weakGradient {p : ℝ^n → ℝ} {g f : ℝ^n → ℝ^n}
    (hp : MemLp p 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ i : Fin n, HasWeakDerivativeOn Set.univ [i] p (fun x ↦ g x i))
    (hf : MemLp f 2 volume) (hdiv : DistributionallyDivergenceFree f) :
    ∫ x, ⟪g x, f x⟫ = 0 := by
  have hp' : MemLp p 2 (domainMeasure n Set.univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hp
  have hg' : MemLp g 2 (domainMeasure n Set.univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hg
  obtain ⟨P, -, hP⟩ : ∃ P : H¹(ℝ^n), baseRepresentative P =ᵐ[domainMeasure n Set.univ] p ∧
      (wkpGradientCLM P : ℝ^n → ℝ^n) =ᵐ[domainMeasure n Set.univ] g :=
    exists_of_weakGradient hp' hg' hweak
  have hP' : (wkpGradientCLM P : ℝ^n → ℝ^n) =ᵐ[volume] g := by
    simpa only [domainMeasure, Measure.restrict_univ] using hP
  refine Eq.trans (integral_congr_ae ?_) (integral_inner_wkpGradient_eq_zero P hf hdiv)
  filter_upwards [hP'] with x hx
  rw [hx]

/-- **The gradient of a function of `H¹(ℝⁿ)` pairs to zero with every divergence-free field of
`L²`.** Let `p` be square integrable on `ℝⁿ`, with classical partial derivatives that are square
integrable and are its weak derivatives on `ℝⁿ`. If `f` is square integrable and divergence free
in the sense of distributions, then `∫ ⟨gradient p, f⟩ = 0`. In fluid mechanics: a pressure
gradient does no work against a divergence-free field. -/
theorem integral_inner_gradient_eq_zero_of_memLp {p : ℝ^n → ℝ} {f : ℝ^n → ℝ^n}
    (hp : MemLp p 2 volume) (hdp : ∀ i : Fin n, MemLp (PDE.partialDeriv i p) 2 volume)
    (hweak : ∀ i : Fin n, HasWeakDerivativeOn Set.univ [i] p (PDE.partialDeriv i p))
    (hf : MemLp f 2 volume) (hdiv : DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient p x, f x⟫ = 0 := by
  have hg : MemLp (gradient p) 2 volume := by
    refine memLp_piLp_iff.mpr fun i ↦ ?_
    simpa only [PDE.gradient_apply_eq_partialDeriv] using hdp i
  refine integral_inner_eq_zero_of_weakGradient hp hg (fun i ↦ ?_) hf hdiv
  simpa only [PDE.gradient_apply_eq_partialDeriv] using hweak i

/-- **A classical pressure that is singular at one point.** Let `p` be square integrable on
`ℝⁿ⁺¹`, `n ≥ 1`, continuously differentiable away from the origin, with square integrable
partial derivatives. If `f` is square integrable and divergence free in the sense of
distributions, then `∫ ⟨gradient p, f⟩ = 0`. The function `p` need not be continuous at the
origin: a point is removable for a weak derivative in dimension at least two. -/
theorem integral_inner_gradient_eq_zero_of_contDiffAt_off_zero [NeZero n]
    {p : ℝ^(n + 1) → ℝ} {f : ℝ^(n + 1) → ℝ^(n + 1)}
    (hsmooth : ∀ x : ℝ^(n + 1), x ≠ 0 → ContDiffAt ℝ 1 p x) (hp : MemLp p 2 volume)
    (hdp : ∀ i : Fin (n + 1), MemLp (PDE.partialDeriv i p) 2 volume)
    (hf : MemLp f 2 volume) (hdiv : DistributionallyDivergenceFree f) :
    ∫ x, ⟪gradient p x, f x⟫ = 0 :=
  integral_inner_gradient_eq_zero_of_memLp hp hdp
    (fun i ↦ hasWeakDerivativeOn_partialDeriv_of_contDiffAt_off_zero hsmooth
      ((hp.locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ) i
      (((hdp i).locallyIntegrable (by norm_num)).locallyIntegrableOn Set.univ)) hf hdiv

end IncompressibleFlow
