/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import PDE.FDeriv.PartialDeriv.Support
public import PDE.Fluid.NavierStokes.Stationary.HigherRegularity
public import PDE.Fluid.NavierStokes.Stationary.Representative
public import PDE.Spaces.Sobolev.GraphSpace.Representatives.FirstOrder

/-!
# Divergence-free `H¹` fields from square integrable fields with a weak gradient

## Motivation

Definition 1 of Hou, Wang and Yang (arXiv:2509.25116v3, p. 2) gives a Leray–Hopf solution as a
function `u` with a weak gradient. The gradient is tested against smooth compactly supported
functions, `∫ φ ∂ⱼu = -∫ (∂ⱼφ) u`, and so is the divergence, `∫ ∇φ · u = 0`. Is a time slice
of such a solution an element of the space `H¹(ℝⁿ)ⁿ` of vector fields, with weak divergence
zero?

## The idea

Let `f` be a square integrable field. For each direction `j` let `g j` be a square integrable
field with `∫ φ g j = -∫ (∂ⱼφ) f` for every smooth compactly supported `φ`. These are integrals
of functions with values in `ℝⁿ`. Their coordinate `i` is the scalar identity
`∫ φ (g j)ᵢ = -∫ (∂ⱼφ) fᵢ`, and it says that `(g j)ᵢ` is the weak derivative `∂ⱼfᵢ` on `ℝⁿ`.
This step needs only that the fields are locally integrable. A scalar function in `L²` with
weak partial derivatives in `L²` is an element of `H¹(ℝⁿ)`. So every component `fᵢ` is one,
and together the components are an element `w` of `H¹(ℝⁿ)ⁿ`. Almost everywhere its
representative is `f` and its gradient entries are the `(g j)ᵢ`. For the divergence,
`∇φ(x) · f(x) = ∑ᵢ fᵢ(x) ∂ᵢφ(x)`. So `∫ ∇φ · f = 0` is the condition `∑ᵢ ∫ wᵢ ∂ᵢφ = 0`, and
this condition for every `φ` gives weak divergence zero.

## Main results

* `NavierStokes.Stationary.hasWeakDerivativeOn_univ_of_forall_integral` (**all** dimensions,
  all locally integrable `f` and `g`, all directions `j`): if `∫ φ g = -∫ (∂ⱼφ) f` for every
  smooth compactly supported `φ`, then `g` is the weak derivative `∂ⱼf` on `ℝⁿ`.
* `hasWeakDerivativeOn_univ_component_of_forall_integral` (**all** dimensions, all locally
  integrable vector fields `f` and `G`, all directions `j`): if `∫ φ G = -∫ (∂ⱼφ) f` as vectors
  for every such `φ`, then every component `Gᵢ` is the weak derivative `∂ⱼfᵢ` on `ℝⁿ`.
* `exists_wkpSpace_of_hasWeakDerivativeOn` (**all** dimensions, all exponents `p ≥ 1`, all `u`
  in `Lᵖ(ℝⁿ)` with weak partial derivatives `v j` in `Lᵖ(ℝⁿ)`): there is an element of
  `W^{1,p}(ℝⁿ)` with base representative `u` and derivative coordinates `v j`.
* `divergenceCLM_eq_zero_of_forall_integral_fderiv` (**all** dimensions, all `w` in `H¹(ℝⁿ)ⁿ`,
  all fields `f` whose components are those of `w` almost everywhere): if `∫ ∇ψ · f = 0` for
  every smooth compactly supported `ψ`, then `divergenceCLM w = 0`.
* `exists_solenoidal_H1_of_weakGradient` (**all** dimensions, all square integrable fields
  with a square integrable weak gradient and divergence zero in distributions): there is `w`
  in `H¹(ℝⁿ)ⁿ` with `divergenceCLM w = 0`, with representative the field and with gradient
  representative the weak gradient.

## Relations

The scalar step is `SobolevSpace.GraphSpace.exists_of_weakGradient`, and the divergence step is
`divergenceCLM_eq_zero_of_forall_integral`. `exists_wkpSpace_of_hasWeakDerivativeOn` is
`SobolevSpace.GraphSpace.exists_of_weakGradient` on the whole space, with the weak gradient
given and returned coordinate by coordinate. A coordinate of a vector integral is read with
`MeasureTheory.eval_integral_piLp`, and `∇φ · f` is expanded with
`PDE.fderiv_apply_eq_sum_partialDeriv_mul`. A component of a locally integrable vector field is
locally integrable by `ContinuousLinearMap.integrableAtFilter_comp`, and a square integrable
function is locally integrable by `MeasureTheory.MemLp.locallyIntegrable`.

In the other direction, the components of every element of `H¹(ℝⁿ)ⁿ` satisfy the tested
identity (`integral_representative_mul_partialDeriv`), and a divergence-free element satisfies
`∑ᵢ ∫ wᵢ ∂ᵢψ = 0` (`sum_integral_base_mul_partialDeriv_eq_zero`). The staged
`exists_solenoidal_H1_of_contDiffOn` has the same conclusion for a field that is `C¹` away from
the origin. Used by `NavierStokes.Nonuniqueness.IsLerayHopf.ae_exists_isEnergySlice`, which
reads Definition 1 on almost every time slice.

## What stays open

On paper `exists_solenoidal_H1_of_contDiffOn` is a case of the main theorem: in dimension at
least two the classical derivatives of a field that is `C¹` away from one point are its weak
derivatives. This link is not proved in Lean. The main theorem and
`divergenceCLM_eq_zero_of_forall_integral_fderiv` are for the exponent two, where
`representative` and `divergenceCLM` are defined.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Stationary

variable {n : ℕ}

set_option linter.missingDocs true

/-- **A weak derivative from tested identities.** Let `f` and `g` be locally integrable on `ℝⁿ`.
If `∫ φ g = -∫ (∂ⱼφ) f` for every smooth compactly supported `φ`, then `g` is the weak
derivative of `f` in the direction `j` on the whole space. The hypothesis is the identity in
the definition of `HasWeakDerivativeOn`, with the factors in the other order. Local
integrability of `f` and `g` is the other part of that definition. -/
theorem hasWeakDerivativeOn_univ_of_forall_integral {f g : ℝ^n → ℝ} {j : Fin n}
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (h : ∀ φ : ℝ^n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x * g x = -∫ x, PDE.partialDeriv j φ x * f x) :
    HasWeakDerivativeOn univ [j] f g := by
  refine ⟨hf.locallyIntegrableOn _, hg.locallyIntegrableOn _, ?_⟩
  intro φ _
  have key := h φ.toFun φ.contDiff φ.hasCompactSupport
  have hL : ∫ x, f x * PDE.iteratedPartialDeriv [j] φ.toFun x ∂(domainMeasure n univ) =
      ∫ x, PDE.partialDeriv j φ.toFun x * f x := by
    simp only [domainMeasure, Measure.restrict_univ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  have hR : ∫ x, g x * φ.toFun x ∂(domainMeasure n univ) = ∫ x, φ.toFun x * g x := by
    simp only [domainMeasure, Measure.restrict_univ]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  calc ∫ x, f x * PDE.iteratedPartialDeriv [j] φ.toFun x ∂(domainMeasure n univ)
      = ∫ x, PDE.partialDeriv j φ.toFun x * f x := hL
    _ = -∫ x, φ.toFun x * g x := by rw [key, neg_neg]
    _ = (-1) ^ [j].length * ∫ x, g x * φ.toFun x ∂(domainMeasure n univ) := by
      rw [hR]
      simp only [List.length_singleton, pow_one, neg_mul, one_mul]

/-- **Weak derivatives of the components of a vector field.** Let `f` and `G` be locally
integrable vector fields on `ℝⁿ`. If `∫ φ G = -∫ (∂ⱼφ) f`, an identity between vectors, for
every smooth compactly supported `φ`, then every component `Gᵢ` is the weak derivative of `fᵢ`
in the direction `j` on the whole space. Both integrands are integrable, so the coordinate `i`
of each integral is the integral of the coordinate `i`. The components `fᵢ` and `Gᵢ` are
locally integrable, and `hasWeakDerivativeOn_univ_of_forall_integral` applies. -/
theorem hasWeakDerivativeOn_univ_component_of_forall_integral {f G : ℝ^n → ℝ^n} {j : Fin n}
    (hf : LocallyIntegrable f volume) (hG : LocallyIntegrable G volume)
    (h : ∀ φ : ℝ^n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, φ x • G x = -∫ x, PDE.partialDeriv j φ x • f x) (i : Fin n) :
    HasWeakDerivativeOn univ [j] (fun x ↦ f x i) (fun x ↦ G x i) := by
  -- The component `i` is the continuous linear map `EuclideanSpace.proj i` after the field.
  have hcomp {F : ℝ^n → ℝ^n} (hF : LocallyIntegrable F volume) :
      LocallyIntegrable (fun x ↦ F x i) volume := fun x ↦
    (EuclideanSpace.proj i : ℝ^n →L[ℝ] ℝ).integrableAtFilter_comp (hF x)
  refine hasWeakDerivativeOn_univ_of_forall_integral (hcomp hf) (hcomp hG) fun φ hφ hφc ↦ ?_
  have hint₁ : Integrable (fun x ↦ φ x • G x) :=
    hG.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
  have hint₂ : Integrable (fun x ↦ PDE.partialDeriv j φ x • f x) :=
    hf.integrable_smul_left_of_hasCompactSupport
      (hφ.partialDeriv j (k := 0)).continuous (hφc.partialDeriv j)
  have h₁ : (∫ x, φ x • G x) i = ∫ x, (φ x • G x) i :=
    eval_integral_piLp (fun k ↦ hint₁.eval_piLp k) i
  have h₂ : (∫ x, PDE.partialDeriv j φ x • f x) i =
      ∫ x, (PDE.partialDeriv j φ x • f x) i :=
    eval_integral_piLp (fun k ↦ hint₂.eval_piLp k) i
  have hi : (∫ x, φ x • G x) i = (-∫ x, PDE.partialDeriv j φ x • f x) i :=
    congrArg (fun v : ℝ^n ↦ v i) (h φ hφ hφc)
  rw [h₁, PiLp.neg_apply, h₂] at hi
  simpa only [PiLp.smul_apply, smul_eq_mul] using hi

/-- **A function with weak partial derivatives in `Lᵖ` is in `W^{1,p}`.** Let `p ≥ 1`. Let `u`
be in `Lᵖ(ℝⁿ)` and, for every direction `j`, let `v j` be in `Lᵖ(ℝⁿ)` and a weak derivative of
`u` in the direction `j` on the whole space. Then there is an element of `W^{1,p}(ℝⁿ)` whose
base representative is `u` and whose derivative coordinate in the direction `j` is `v j`,
almost everywhere. This is PDEAtlas's `SobolevSpace.GraphSpace.exists_of_weakGradient` at
`Ω = univ`, for the gradient field `x ↦ (v j x)ⱼ`, with Lebesgue measure in place of
`domainMeasure n univ`. Its conclusion `∇U = g` almost everywhere is read coordinate by
coordinate with `wkpGradientCLM_apply_ae`. Only this coordinate form for functions is new:
PDEAtlas's `SobolevSpace.GraphSpace.exists_of_weakDerivative_coordinates` is the statement for
classes of `Lᵖ(Ω)`, on any open set. -/
theorem exists_wkpSpace_of_hasWeakDerivativeOn {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℝ^n → ℝ}
    {v : Fin n → ℝ^n → ℝ} (hu : MemLp u p volume) (hv : ∀ j, MemLp (v j) p volume)
    (hweak : ∀ j, HasWeakDerivativeOn univ [j] u (v j)) :
    ∃ U : W^{1,p}(ℝ^n), baseRepresentative U =ᵐ[volume] u ∧
      ∀ j, (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) =ᵐ[volume] v j := by
  have hu' : MemLp u p (domainMeasure n univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hu
  have hG : MemLp (fun x ↦ (WithLp.toLp 2 fun j ↦ v j x : ℝ^n)) p volume :=
    memLp_piLp_iff.2 hv
  have hG' : MemLp (fun x ↦ (WithLp.toLp 2 fun j ↦ v j x : ℝ^n)) p (domainMeasure n univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hG
  obtain ⟨U, hbase, hgrad⟩ := exists_of_weakGradient hu' hG' hweak
  simp only [domainMeasure, Measure.restrict_univ] at hbase hgrad
  refine ⟨U, hbase, fun j ↦ ?_⟩
  have hcoord := wkpGradientCLM_apply_ae U
  simp only [domainMeasure, Measure.restrict_univ] at hcoord
  filter_upwards [hcoord, hgrad] with x hx hy
  calc (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) x
      = wkpGradientCLM U x j := (hx j).symm
    _ = v j x := congrArg (fun z : ℝ^n ↦ z j) hy

/-- **Weak divergence zero from `∫ ∇ψ · f = 0`.** Let `w` be in `H¹(ℝⁿ)ⁿ` and let `f` be a
vector field whose components are almost everywhere those of `w`. If `∫ ∇ψ(x) · f(x) dx = 0`
for every smooth compactly supported `ψ`, then the weak divergence of `w` is zero. The
integrand is `∑ᵢ fᵢ ∂ᵢψ`, so the hypothesis is the one of
`divergenceCLM_eq_zero_of_forall_integral`. -/
theorem divergenceCLM_eq_zero_of_forall_integral_fderiv
    (w : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) {f : ℝ^n → ℝ^n}
    (hbase : ∀ i, baseRepresentative (w i) =ᵐ[volume] fun x ↦ f x i)
    (hdiv : ∀ ψ : ℝ^n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, fderiv ℝ ψ x (f x) = 0) :
    divergenceCLM w = 0 := by
  refine divergenceCLM_eq_zero_of_forall_integral w fun ψ hψ hψc ↦ ?_
  have hint (i : Fin n) :
      Integrable (fun x ↦ baseRepresentative (w i) x * PDE.partialDeriv i ψ x) :=
    integrable_baseRepresentative_mul (w i) (hψ.partialDeriv i (k := 0)).continuous
      (hψc.partialDeriv i)
  have hae : (fun x ↦ ∑ i, baseRepresentative (w i) x * PDE.partialDeriv i ψ x) =ᵐ[volume]
      fun x ↦ fderiv ℝ ψ x (f x) := by
    filter_upwards [ae_all_iff.mpr hbase] with x hx
    rw [PDE.fderiv_apply_eq_sum_partialDeriv_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hx i, mul_comm]
  calc ∑ i, ∫ x, baseRepresentative (w i) x * PDE.partialDeriv i ψ x
      = ∫ x, ∑ i, baseRepresentative (w i) x * PDE.partialDeriv i ψ x :=
        (integral_finsetSum Finset.univ fun i _ ↦ hint i).symm
    _ = ∫ x, fderiv ℝ ψ x (f x) := integral_congr_ae hae
    _ = 0 := hdiv ψ hψ hψc

/-- **Main theorem.** A square integrable vector field with a square integrable weak gradient,
divergence free in distributions, is the representative of a divergence-free field of `H¹`.

Let `f` be a square integrable vector field on `ℝⁿ`. For each direction `j` let `x ↦ g x j` be
a square integrable vector field with `∫ φ g(·, j) = -∫ (∂ⱼφ) f` for every smooth compactly
supported `φ`, so `g x j` is the weak derivative `∂ⱼf(x)`. Let `∫ ∇φ · f = 0` for every such
`φ`. Then there is `w` in `H¹(ℝⁿ)ⁿ` with weak divergence zero, with representative `f` almost
everywhere, and with `∂ⱼwᵢ = g(·, j)ᵢ` almost everywhere for all `i` and `j`.

Why it matters: these are the conditions that Definition 1 of Hou, Wang and Yang puts on a
time slice of a Leray–Hopf solution, and elements of `H¹(ℝⁿ)ⁿ` are what the theorems on weak
solutions are stated for. Proof idea: every component is an element of `H¹(ℝⁿ)` by
`hasWeakDerivativeOn_univ_component_of_forall_integral` and
`exists_wkpSpace_of_hasWeakDerivativeOn`, and the divergence is zero by
`divergenceCLM_eq_zero_of_forall_integral_fderiv`. -/
theorem exists_solenoidal_H1_of_weakGradient {f : ℝ^n → ℝ^n} {g : ℝ^n → Fin n → ℝ^n}
    (hf : MemLp f 2 volume) (hg : ∀ j, MemLp (fun x ↦ g x j) 2 volume)
    (hweak : ∀ φ : ℝ^n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin n,
      ∫ x, φ x • g x j = -∫ x, PDE.partialDeriv j φ x • f x)
    (hdiv : ∀ φ : ℝ^n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, fderiv ℝ φ x (f x) = 0) :
    ∃ w : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)), divergenceCLM w = 0 ∧
      representative w =ᵐ[volume] f ∧
      ∀ i j, (fun x ↦ gradientRepresentative w x i j) =ᵐ[volume] fun x ↦ g x j i := by
  have hcomp : ∀ i, ∃ U : H¹(ℝ^n), baseRepresentative U =ᵐ[volume] (fun x ↦ f x i) ∧
      ∀ j, (wkpCoordinateCLM (singleDerivIndex n j) U : ℝ^n → ℝ) =ᵐ[volume]
        fun x ↦ g x j i := fun i ↦
    exists_wkpSpace_of_hasWeakDerivativeOn (p := 2) (u := fun x ↦ f x i)
      (v := fun j x ↦ g x j i) (hf.eval_piLp i) (fun j ↦ (hg j).eval_piLp i) fun j ↦
        hasWeakDerivativeOn_univ_component_of_forall_integral (G := fun x ↦ g x j)
          (hf.locallyIntegrable (by norm_num)) ((hg j).locallyIntegrable (by norm_num))
          (fun φ hφ hφc ↦ hweak φ hφ hφc j) i
  choose U hbase hderiv using hcomp
  refine ⟨WithLp.toLp 2 U, ?_, ?_, fun i j ↦ ?_⟩
  · exact divergenceCLM_eq_zero_of_forall_integral_fderiv (WithLp.toLp 2 U) (f := f) hbase hdiv
  · filter_upwards [ae_all_iff.mpr hbase] with x hx
    ext i
    simp only [representative_apply, massCLM_apply]
    exact hx i
  · filter_upwards [hderiv i j] with x hx
    simp only [gradientRepresentative, gradientCLM_apply]
    exact hx

end NavierStokes.Stationary
