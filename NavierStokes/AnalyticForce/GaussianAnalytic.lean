/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Questions.NavierStokes

/-!
# Gaussian convolutions of continuous functions with compact support are analytic

## Motivation

Is the Gaussian convolution of a continuous function with compact support real-analytic on the
whole space? The results that use this module answer question `analytic` (Hou's third question,
"Could this blowup be built with a real-analytic force?", thought experiment `analytic-force`).
The folder answers it with companion flows: velocity and pressure of a flow of Theorem 1.1 are
replaced, on slabs of time, by Gaussian averages in space with a small positive width.
`Analytic.lean` gets from this module that such an average is real-analytic in space
(`analyticOnNhd_mollify`). The module is general analysis and has no fluid equations in it.

## The idea

Let `V` be a finite-dimensional real inner product space with its volume, `F` a real normed space
and `h : V → F` a continuous function with compact support. This file proves that the Gaussian
convolutions of `h` are real-analytic on the whole of `V`.

With `K` the closure of the support of `h`, the function
`x ↦ ∫ v, exp (-(c * ‖x - v‖ ^ 2)) • h v` is the composition of three maps: the exponent
`x ↦ (v ↦ -(c * ‖x - v‖ ^ 2))`, a polynomial map from `V` to the Banach algebra
`C(K, ℝ)`; the exponential of `C(K, ℝ)`; and the continuous linear map
`φ ↦ ∫ v in K, φ v • h v`. Each of the three is analytic, so the composition is analytic.
The average form `x ↦ ∫ y, exp (-‖y‖ ^ 2) • h (x - ρ • y)` is a constant multiple of
the first function with `c = ρ⁻¹ ^ 2`, by the change of variables `v = x - ρ • y`.

## Main results

* **definition** `NavierStokes.AnalyticForce.kernelExponent K c x`: the exponent
  `v ↦ -(c * ‖x - v‖ ^ 2)` as an element of `C(K, ℝ)`; it is analytic in `x`
  (`analyticOnNhd_kernelExponent`).
* **definition** `NavierStokes.AnalyticForce.smulIntegral K hc`: the continuous linear map
  `φ ↦ ∫ v in K, φ v • h v` on `C(K, ℝ)`; `integral_exp_sub_eq` writes the convolution
  with it.
* **general lemma** `NavierStokes.AnalyticForce.analyticOnNhd_integral_exp_sub`: for every
  continuous `h` with compact support and every real `c`, the function
  `x ↦ ∫ v, exp (-(c * ‖x - v‖ ^ 2)) • h v` is analytic on `V`.
* **general lemma** `NavierStokes.AnalyticForce.analyticOnNhd_integral_gaussian_translate`: for
  every continuous `h` with compact support and every real `ρ ≠ 0`, the function
  `x ↦ ∫ y, exp (-‖y‖ ^ 2) • h (x - ρ • y)` is analytic on `V`.
* **general lemma** `NavierStokes.AnalyticForce.integral_gaussian_translate`: the change of
  variables between the two forms, for every function `h` and every real `ρ ≠ 0`.

## Relations

Apart from `Questions.NavierStokes` (the names of the questions, for the tag `answers`), the
module imports only Mathlib, and it does not mention the equations. From Mathlib, `NormedSpace.exp`
is the exponential of the Banach algebra `C(K, ℝ)`; `NormedSpace.exp_analytic` gives its
analyticity and `NormedSpace.exp_continuousMap_eq` says that it is the pointwise exponential;
`contDiff_norm_sq` gives the analyticity of `‖x‖ ^ 2`; `integral_sub_left_eq_self` and
`Measure.integral_comp_smul` are the two substitutions of the change of variables.

Later modules of this folder: `Analytic.lean` uses `analyticOnNhd_integral_gaussian_translate` for
the Gaussian average in space of a field on space-time (`analyticOnNhd_mollify`).
`UniformAnalytic.lean` uses `kernelExponent`, `analyticOnNhd_kernelExponent`, `smulIntegral`,
`integrable_comap_subtype` and `integral_exp_sub_eq` for bounds that are uniform in a parameter
(`cauchyBounds_integral_exp_sub`), and `integral_gaussian_translate` in `cauchyBounds_mollify`.
`analyticOnNhd_integral_exp_sub` is used inside this module, by
`analyticOnNhd_integral_gaussian_translate`.

## What stays open

* The function `h` is continuous with compact support. Gaussian convolutions of functions without
  compact support are not treated here.
* The statements are qualitative: no bound for the derivatives and no radius of convergence is
  stated. Bounds `M * k! * r⁻¹ ^ k` that are uniform on compact sets and in a parameter are in
  `UniformAnalytic.lean` (`cauchyBounds_integral_exp_sub`), with the tools of `CauchyBounds.lean`.
* Only the variable `x` is treated. The module says nothing about a function `h` that depends on a
  parameter such as the time, and nothing about analyticity in the width `ρ`.
* For a space `F` that is not complete the statements are trivial, because the integrals are zero
  by the definition of the Bochner integral (see the implementation notes).

## Implementation notes

With `K` the closure of the support of `h`, the first function is the composition of the
exponent `x ↦ (v ↦ -(c * ‖x - v‖ ^ 2))`, a polynomial map from `V` to the Banach algebra
`C(K, ℝ)`, the exponential of `C(K, ℝ)`, and the continuous linear map `φ ↦ ∫ v in K, φ v • h v`.

The space `F` need not be complete. If it is not, the integrals are zero by the definition of
the Bochner integral, and the statements are trivial.
-/

noncomputable section

open MeasureTheory Set Module
open scoped RealInnerProductSpace

namespace NavierStokes.AnalyticForce

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The continuous linear map `x ↦ (v ↦ ⟪x, v⟫)` from `V` to the continuous functions on a
subset `K` of `V`. -/
private def innerOn (K : Set V) : V →L[ℝ] C(K, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨fun v ↦ ⟪x, (v : V)⟫, by fun_prop⟩
      map_add' := fun x y ↦ by ext v; simp [inner_add_left]
      map_smul' := fun r x ↦ by ext v; simp [inner_smul_left] }

/-- The exponent `v ↦ -(c * ‖x - v‖ ^ 2)` of the Gaussian kernel centred at `x`, as a continuous
function on a subset `K` of `V`. -/
def kernelExponent (K : Set V) (c : ℝ) (x : V) : C(K, ℝ) :=
  ⟨fun v ↦ -(c * ‖x - v‖ ^ 2), by fun_prop⟩

/-- For a compact subset `K` of `V`, the exponent `x ↦ (v ↦ -(c * ‖x - v‖ ^ 2))` is an analytic
map from `V` to `C(K, ℝ)`.

Why it matters: it is the first of the three analytic maps whose composition is the Gaussian
convolution.

Proof idea: the square expands to `-(c * ‖x‖ ^ 2) + 2 * c * ⟪x, v⟫ - c * ‖v‖ ^ 2`, a
polynomial of degree two in `x` with coefficients in `C(K, ℝ)`. -/
theorem analyticOnNhd_kernelExponent (K : Set V) [CompactSpace K] (c : ℝ) :
    AnalyticOnNhd ℝ (kernelExponent K c) univ := by
  -- expand the square: a polynomial of degree two in `x` with coefficients in `C(K, ℝ)`
  have h : kernelExponent K c = fun x ↦ ‖x‖ ^ 2 • (-c • (1 : C(K, ℝ))) +
      ((2 * c) • innerOn K x + kernelExponent K c 0) := by
    funext x
    ext v
    simp only [kernelExponent, innerOn, ContinuousMap.coe_mk, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, zero_sub, norm_neg, norm_sub_sq_real]
    ring
  rw [h]
  exact ((contDiff_norm_sq ℝ).analyticOnNhd.smul analyticOnNhd_const).fun_add
    (((innerOn K).analyticOnNhd univ).fun_const_smul.fun_add analyticOnNhd_const)

variable [MeasurableSpace V] [BorelSpace V]
variable {F : Type*} [NormedAddCommGroup F]

/-- A continuous function on a compact subset `K` of `V` is integrable with respect to
`Measure.comap Subtype.val volume`, the restriction of the volume to `K`. -/
theorem integrable_comap_subtype {K : Set V} [CompactSpace K] {g : K → F}
    (hg : Continuous g) : Integrable g (Measure.comap Subtype.val volume) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have : IsFiniteMeasureOnCompacts (Measure.comap (Subtype.val : K → V) volume) :=
    IsFiniteMeasureOnCompacts.comap' _ continuous_subtype_val
      (MeasurableEmbedding.subtype_coe hK.measurableSet)
  exact hg.integrable_of_hasCompactSupport (.of_compactSpace _)

variable [NormedSpace ℝ F]

/-- The continuous linear map `φ ↦ ∫ v, φ v • h v` from `C(K, ℝ)` to `F`, for a compact subset
`K` of `V` and a continuous `h : V → F`. The integral is over `K`, with respect to
`Measure.comap Subtype.val volume`, the restriction of the volume to `K`. -/
def smulIntegral (K : Set V) [CompactSpace K] {h : V → F} (hc : Continuous h) :
    C(K, ℝ) →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ v : K, φ v • h v ∂(Measure.comap Subtype.val volume)
      map_add' := fun φ ψ ↦ by
        simp only [ContinuousMap.add_apply, add_smul]
        exact integral_add (integrable_comap_subtype (by fun_prop))
          (integrable_comap_subtype (by fun_prop))
      map_smul' := fun r φ ↦ by
        simp only [ContinuousMap.smul_apply, smul_assoc, RingHom.id_apply]
        exact integral_smul r _ }
    -- the norm of the map is at most the integral of `‖h‖` over `K`
    (∫ v : K, ‖h v‖ ∂(Measure.comap Subtype.val volume)) fun φ ↦ by
      have hi : Integrable (fun v : K ↦ ‖h v‖) (Measure.comap Subtype.val volume) :=
        integrable_comap_subtype (by fun_prop)
      rw [mul_comm, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hi.const_mul _) (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm v) (norm_nonneg _)

/-- **The Gaussian convolution through the Banach algebra `C(K, ℝ)`.** For a compact set `K`, a
continuous function `h` that vanishes outside `K`, a real `c` and a point `x`, the integral
`∫ v, exp (-(c * ‖x - v‖ ^ 2)) • h v` is `smulIntegral K hc` applied to the exponential of
`kernelExponent K c x`.

Why it matters: the identity turns the integral into a composition of maps that are known to be
analytic. `UniformAnalytic.lean` uses the same identity for bounds that are uniform in a parameter
(`cauchyBounds_integral_exp_sub`).

Proof idea: the integrand vanishes outside `K`, so the integral is an integral over `K`, and the
exponential of `C(K, ℝ)` is the pointwise exponential (`NormedSpace.exp_continuousMap_eq`). -/
theorem integral_exp_sub_eq {K : Set V} [CompactSpace K] {h : V → F} (hc : Continuous h)
    (h0 : ∀ v ∉ K, h v = 0) (c : ℝ) (x : V) :
    ∫ v, Real.exp (-(c * ‖x - v‖ ^ 2)) • h v =
      smulIntegral K hc (NormedSpace.exp (kernelExponent K c x)) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hz : ∀ v, v ∉ K → Real.exp (-(c * ‖x - v‖ ^ 2)) • h v = 0 := fun v hv ↦ by
    rw [h0 v hv, smul_zero]
  -- the integrand vanishes outside `K`: integrate over the set `K`, then over the subtype `K`
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← integral_subtype_comap hK.measurableSet]
  simp [smulIntegral, kernelExponent, NormedSpace.exp_continuousMap_eq, Real.exp_eq_exp_ℝ]

/-- **Gaussian convolutions are analytic, kernel form.** Let `V` be a finite-dimensional real
inner product space with its volume, `F` a real normed space and `h : V → F` a continuous
function with compact support. For every real `c`, the function
`x ↦ ∫ v, exp (-(c * ‖x - v‖ ^ 2)) • h v` is analytic on `V`.

Why it matters: this is the analyticity statement of the module; the average form follows from it
by a change of variables.

Proof idea: with `K` the closure of the support of `h`, the function is the composition of
`kernelExponent K c`, a polynomial map into `C(K, ℝ)`, the exponential of the Banach algebra
`C(K, ℝ)` (`NormedSpace.exp_analytic`), and the continuous linear map `smulIntegral K hc`. -/
theorem analyticOnNhd_integral_exp_sub {h : V → F} (hc : Continuous h) (hs : HasCompactSupport h)
    (c : ℝ) :
    AnalyticOnNhd ℝ (fun x : V ↦ ∫ v, Real.exp (-(c * ‖x - v‖ ^ 2)) • h v) univ := by
  have : CompactSpace (tsupport h) := isCompact_iff_compactSpace.mp hs
  have key : (fun x : V ↦ ∫ v, Real.exp (-(c * ‖x - v‖ ^ 2)) • h v) =
      smulIntegral (tsupport h) hc ∘ NormedSpace.exp ∘ kernelExponent (tsupport h) c :=
    funext fun x ↦ integral_exp_sub_eq hc (fun v hv ↦ image_eq_zero_of_notMem_tsupport hv) c x
  rw [key]
  exact (smulIntegral (tsupport h) hc).comp_analyticOnNhd fun x _ ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticOnNhd_kernelExponent _ c x (mem_univ x))

/-- **The change of variables in a Gaussian average.** For `ρ ≠ 0`, every function `h` and
every `x`, the integral `∫ y, exp (-‖y‖ ^ 2) • h (x - ρ • y)` is `|ρ ^ (-dim V)|` times
`∫ v, exp (-(ρ⁻¹ ^ 2 * ‖x - v‖ ^ 2)) • h v`. Nothing is asked of `h`.

Why it matters: it connects the average of the translates by `ρ • y` with Gaussian weight, the
form of the Gaussian average of width `ρ`, with the kernel form, for which analyticity is proved
here. `UniformAnalytic.lean` uses it in `cauchyBounds_mollify`.

Proof idea: substitute `v = x - u` and then `u = ρ • y`; the second substitution gives the
factor (`Measure.integral_comp_smul`). -/
theorem integral_gaussian_translate (h : V → F) {ρ : ℝ} (hρ : ρ ≠ 0) (x : V) :
    ∫ y, Real.exp (-‖y‖ ^ 2) • h (x - ρ • y) =
      |(ρ ^ finrank ℝ V)⁻¹| • ∫ v, Real.exp (-(ρ⁻¹ ^ 2 * ‖x - v‖ ^ 2)) • h v := by
  -- substitute `v = x - u`, then `u = ρ • y`; the second substitution gives the factor
  rw [← integral_sub_left_eq_self (fun v ↦ Real.exp (-(ρ⁻¹ ^ 2 * ‖x - v‖ ^ 2)) • h v) volume x,
    ← Measure.integral_comp_smul volume
      (fun u ↦ Real.exp (-(ρ⁻¹ ^ 2 * ‖x - (x - u)‖ ^ 2)) • h (x - u)) ρ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ, one_pow, one_mul]

/-- **Gaussian convolutions are analytic, average form.** Let `V` be a finite-dimensional real
inner product space with its volume, `F` a real normed space and `h : V → F` a continuous
function with compact support. For every real `ρ ≠ 0`, the function
`x ↦ ∫ y, exp (-‖y‖ ^ 2) • h (x - ρ • y)` is analytic on `V`.

Why it matters: applied to the slice in space of a field at a fixed time, it gives the analyticity
in space of the Gaussian average (`analyticOnNhd_mollify` in `Analytic.lean`).

Proof idea: by `integral_gaussian_translate` the function is a constant multiple of the kernel form
with `c = ρ⁻¹ ^ 2`, which is analytic by `analyticOnNhd_integral_exp_sub`. -/
@[answers analytic : lemma]
theorem analyticOnNhd_integral_gaussian_translate {h : V → F} (hc : Continuous h)
    (hs : HasCompactSupport h) {ρ : ℝ} (hρ : ρ ≠ 0) :
    AnalyticOnNhd ℝ (fun x : V ↦ ∫ y, Real.exp (-‖y‖ ^ 2) • h (x - ρ • y)) univ := by
  have key : (fun x : V ↦ ∫ y, Real.exp (-‖y‖ ^ 2) • h (x - ρ • y)) =
      fun x ↦ |(ρ ^ finrank ℝ V)⁻¹| • ∫ v, Real.exp (-(ρ⁻¹ ^ 2 * ‖x - v‖ ^ 2)) • h v :=
    funext fun x ↦ integral_gaussian_translate h hρ x
  rw [key]
  exact (analyticOnNhd_integral_exp_sub hc hs _).const_smul

end NavierStokes.AnalyticForce
