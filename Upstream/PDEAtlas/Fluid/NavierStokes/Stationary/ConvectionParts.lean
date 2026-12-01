/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Stationary.Representative
public import PDE.Fluid.NavierStokes.Stationary.WeakUniqueness
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import PDE.Analysis.Integration.InnerProductByParts
import PDE.Analysis.MeasureTheory.Lp.Products
import Upstream.PDEAtlas.Analysis.MeasureTheory.Integral
import Upstream.PDEAtlas.Analysis.MeasureTheory.LpNorm
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Support
import Upstream.PDEAtlas.Spaces.Sobolev.Approximation.Density.SobolevTests

/-!
# The convection of a product by a divergence-free field with a smooth part

## Motivation

Does `∫ A·∇(f g)` vanish for a divergence-free field `A` when `A`, `f` and `g` are not
compactly supported and `A` and `f` are sums of a regular bounded part and an `H¹` part?

## The idea

Write `A = β + w` and `f = φ + a`, with `β` a bounded `C¹` field, `φ` smooth and bounded, and
`w`, `a`, `g` in `H¹`. The integral `∑ⱼ ∫ Aⱼ (∂ⱼf g + f ∂ⱼg)` splits into four pieces, one for
each choice of a regular part or an `H¹` part in `A` and in `f`. In three of them the
coefficients of `g` and of `∂ⱼg` are square integrable: a bounded function times a function of
`L²`, or a product of two functions of `L⁴`. So each of these is a bounded linear functional of
`g ∈ H¹`, and it is enough to take `g` smooth with compact support. For such a `g` the piece
with `β` is the divergence theorem for the field `β` and the compactly supported function
`φ g`, and the piece with `w` is the weak divergence of `w` tested with `φ g`. The piece with
`β` and the `H¹` function `a` is `integral_divergence_mul_mul_add_sum_eq_zero` for a field with
zero divergence. The piece with `w` and `a` is the polarization of `∑ⱼ ⟪wⱼ a, ∂ⱼa⟫ = 0`.

## Main results

All of them hold for all fields with the stated hypotheses (scope: all).

* `sum_integral_smooth_mul_smooth`, `sum_integral_smooth_mul_H1`,
  `sum_integral_representative_mul_smooth` (every dimension), and
  `sum_integral_representative_mul_H1` (dimension three): the four pieces, each with the
  integrability of its terms.
* `sum_integral_convection_product_eq_zero` (dimension three):
  `∑ⱼ ∫ (βⱼ + wⱼ) (∂ⱼ(φ + a) g + (φ + a) ∂ⱼg) = 0`.
* `sum_integral_convection_self_eq_zero` (dimension three): `∑ⱼ ∫ (βⱼ + wⱼ) ∂ⱼa a = 0`.

## Relations

Uses `SobolevSpace.GraphSpace.sum_integral_mul_add_integral_mul_eq_zero_of_smooth` (testing
with `H¹` functions), `SobolevSpace.GraphSpace.integral_divergence_mul_mul_add_sum_eq_zero` (a
bounded `C¹` field and two `H¹` functions), `MeasureTheory.MemLp.bounded_mul`,
`PDE.Analysis.integral_inner_gradient_eq_neg_integral_mul_divergence`,
`sum_integral_base_mul_partialDeriv_eq_zero`, `sum_inner_mulH1_partial_self_eq_zero`, `mulH1`,
`mulH1_ae`, `integrable_and_integral_eq_inner` and
`PDE.Analysis.integrable_and_integral_eq_add_four`. `convectionTrilinear_skew` is the case
without a regular part, for vector fields in the place of `a` and `g`; it polarizes the same
identity.

## What stays open

The piece with two `H¹` factors, and with it the two main theorems, in other dimensions: the
product of two functions of `H¹` is in `L²` only up to dimension four, and `mulH1` is stated in
dimension three. Regular parts that are not bounded.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Stationary

set_option linter.missingDocs true

variable {n : ℕ}

local notation "E" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))

/-! ## The divergence theorem for a product of two smooth functions -/

/-- **The divergence theorem for a product.** For a divergence-free `C¹` field `β` on `ℝⁿ`, a
`C¹` function `φ` and a `C¹` function `ψ` with compact support,
`∫ ((∑ⱼ βⱼ ∂ⱼφ) ψ + ∑ⱼ βⱼ φ ∂ⱼψ) = 0`: the integrand is `β·∇(φ ψ)`. In coordinates this is
`PDE.Analysis.integral_mul_fderiv_apply_eq_neg_of_divergence_eq_zero`, `∫ ψ ∇φ·β = -∫ φ ∇ψ·β`. -/
private theorem integral_sum_component_mul_partialDeriv_mul_eq_zero {β : ℝ^n → ℝ^n}
    (hβ : ContDiff ℝ 1 β) (hβdiv : ∀ x, PDE.divergence β x = 0) {φ ψ : ℝ^n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ((∑ j, β x j * ∂[j] φ x) * ψ x + ∑ j, β x j * φ x * ∂[j] ψ x) = 0 := by
  have hη : ContDiff ℝ 1 fun y ↦ φ y * ψ y := hφ.mul hψ
  have hηc : HasCompactSupport fun y ↦ φ y * ψ y := hψc.mul_left
  have h := PDE.Analysis.integral_inner_gradient_eq_neg_integral_mul_divergence hη hβ hηc
  simp only [hβdiv, mul_zero, integral_zero, neg_zero] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  rw [inner_gradient_left, PDE.fderiv_apply_eq_sum_partialDeriv_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PDE.partialDeriv_mul (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  ring

/-- **The weak divergence tested with a product.** For a divergence-free `w ∈ H¹(ℝⁿ)ⁿ`, a
smooth function `φ` and a smooth function `ψ` with compact support,
`∫ ((∑ⱼ wⱼ ∂ⱼφ) ψ + ∑ⱼ wⱼ φ ∂ⱼψ) = 0`: the integrand is `w·∇(φ ψ)`. -/
private theorem integral_sum_representative_mul_partialDeriv_mul_eq_zero {w : E}
    (hw : divergenceCLM w = 0) {φ ψ : ℝ^n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ((∑ j, representative w x j * ∂[j] φ x) * ψ x +
      ∑ j, representative w x j * φ x * ∂[j] ψ x) = 0 := by
  have hη : ContDiff ℝ (⊤ : ℕ∞) fun y ↦ φ y * ψ y := hφ.mul hψ
  have hη1 : ContDiff ℝ 1 fun y ↦ φ y * ψ y := hη.of_le (by simp)
  have hηc : HasCompactSupport fun y ↦ φ y * ψ y := hψc.mul_left
  have hi : ∀ j : Fin n,
      Integrable fun x ↦ representative w x j * ∂[j] (fun y ↦ φ y * ψ y) x := fun j ↦
    integrable_base_mul (w j) (hη1.continuous_partialDeriv j) (hηc.partialDeriv j)
  have h0 : ∑ j : Fin n, ∫ x, representative w x j * ∂[j] (fun y ↦ φ y * ψ y) x = 0 :=
    sum_integral_base_mul_partialDeriv_eq_zero w hw hη hηc
  rw [← h0, ← integral_finsetSum _ fun j _ ↦ hi j]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  beta_reduce
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PDE.partialDeriv_mul (hφ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  ring

/-! ## The four pieces -/

/-- **Regular field, regular factor.** Let `β` be a divergence-free bounded `C¹` field of
`L⁴(ℝⁿ)`, `φ` a `C¹` function of `L⁴` with gradient in `L²`, and `g ∈ H¹(ℝⁿ)`. Then the
functions `βⱼ ∂ⱼφ g` and `βⱼ φ ∂ⱼg` are integrable and `∑ⱼ (∫ βⱼ ∂ⱼφ g + ∫ βⱼ φ ∂ⱼg) = 0`. -/
theorem sum_integral_smooth_mul_smooth {β : ℝ^n → ℝ^n} (hβ : ContDiff ℝ 1 β)
    (hβdiv : ∀ x, PDE.divergence β x = 0) {Mβ : ℝ} (hβb : ∀ x, ‖β x‖ ≤ Mβ)
    (hβ4 : MemLp β 4 volume) {φ : ℝ^n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ4 : MemLp φ 4 volume) (hDφ2 : ∀ j : Fin n, MemLp (∂[j] φ) 2 volume) (g : H¹(ℝ^n)) :
    (∀ j : Fin n, Integrable fun x ↦
      β x j * ∂[j] φ x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) ∧
    (∀ j : Fin n, Integrable fun x ↦
      β x j * φ x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) ∧
    ∑ j : Fin n, ((∫ x, β x j * ∂[j] φ x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
      ∫ x, β x j * φ x * (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) = 0 := by
  have hβc : ∀ j : Fin n, Continuous fun x ↦ β x j := fun j ↦
    (EuclideanSpace.proj j : ℝ^n →L[ℝ] ℝ).continuous.comp hβ.continuous
  have hβj : ∀ (j : Fin n) (x : ℝ^n), |β x j| ≤ Mβ := fun j x ↦
    (Real.norm_eq_abs (β x j)).symm.le.trans ((PiLp.norm_apply_le (β x) j).trans (hβb x))
  have hp : ∀ j : Fin n, MemLp (fun x ↦ β x j * ∂[j] φ x) 2 volume := fun j ↦
    (hDφ2 j).bounded_mul (hβc j).aestronglyMeasurable (hβj j)
  have hq : ∀ j : Fin n, MemLp (fun x ↦ β x j * φ x) 2 volume := fun j ↦
    (hβ4.eval_piLp j).fun_mul (r := 2) hφ4
  exact sum_integral_mul_add_integral_mul_eq_zero_of_smooth
    (p := fun j x ↦ β x j * ∂[j] φ x) (q := fun j x ↦ β x j * φ x) hp hq
    (fun ψ hψ hψc ↦ integral_sum_component_mul_partialDeriv_mul_eq_zero hβ hβdiv hφ
      (hψ.of_le (by simp)) hψc) g

/-- **Regular field, `H¹` factor.** Let `β` be a divergence-free bounded `C¹` field on `ℝⁿ` and
`a`, `g ∈ H¹(ℝⁿ)`. Then the functions `βⱼ ∂ⱼa g` and `βⱼ a ∂ⱼg` are integrable and
`∑ⱼ (∫ βⱼ ∂ⱼa g + ∫ βⱼ a ∂ⱼg) = 0`. This is `integral_divergence_mul_mul_add_sum_eq_zero`
for a field with zero divergence, with the integral split term by term. -/
theorem sum_integral_smooth_mul_H1 {β : ℝ^n → ℝ^n} (hβ : ContDiff ℝ 1 β)
    (hβdiv : ∀ x, PDE.divergence β x = 0) {Mβ : ℝ} (hβb : ∀ x, ‖β x‖ ≤ Mβ)
    (a g : H¹(ℝ^n)) :
    (∀ j : Fin n, Integrable fun x ↦
      β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x *
        (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) ∧
    (∀ j : Fin n, Integrable fun x ↦ β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
      (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) ∧
    ∑ j : Fin n, ((∫ x, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x *
        (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
      ∫ x, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) = 0 := by
  have hm : ∀ V : DerivLp n 2 univ, MemLp (V : ℝ^n → ℝ) 2 volume := memLp_two_coeFn
  have hβc : ∀ j : Fin n, Continuous fun x ↦ β x j := fun j ↦
    (EuclideanSpace.proj j : ℝ^n →L[ℝ] ℝ).continuous.comp hβ.continuous
  have hβj : ∀ (j : Fin n) (x : ℝ^n), |β x j| ≤ Mβ := fun j x ↦
    (Real.norm_eq_abs (β x j)).symm.le.trans ((PiLp.norm_apply_le (β x) j).trans (hβb x))
  have hp : ∀ j : Fin n, MemLp (fun x ↦
      β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x) 2 volume := fun j ↦
    (hm (wkpCoordinateCLM (singleDerivIndex n j) a)).bounded_mul (hβc j).aestronglyMeasurable
      (hβj j)
  have hq : ∀ j : Fin n, MemLp (fun x ↦
      β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x) 2 volume := fun j ↦
    (hm (wkpBaseCoordinateCLM a)).bounded_mul (hβc j).aestronglyMeasurable (hβj j)
  have i₁ : ∀ j : Fin n, Integrable fun x ↦
      β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x *
        (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x := fun j ↦
    (hp j).integrable_mul (q := 2) (hm (wkpBaseCoordinateCLM g))
  have i₂ : ∀ j : Fin n, Integrable fun x ↦ β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
      (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x := fun j ↦
    (hq j).integrable_mul (q := 2) (hm (wkpCoordinateCLM (singleDerivIndex n j) g))
  have hdiv0 : ∀ x, |PDE.divergence β x| ≤ 0 := fun x ↦ by rw [hβdiv x, abs_zero]
  refine ⟨i₁, i₂, ?_⟩
  calc ∑ j : Fin n, ((∫ x, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x *
          (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
        ∫ x, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
          (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x)
      = (∫ x, ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x *
            (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
          ∫ x, ∑ j, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
            (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x := by
        rw [Finset.sum_add_distrib, integral_finsetSum _ fun j _ ↦ i₁ j,
          integral_finsetSum _ fun j _ ↦ i₂ j]
    _ = ∫ x, ((∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x *
            (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
          ∑ j, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
            (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) :=
        (integral_add (integrable_finsetSum _ fun j _ ↦ i₁ j)
          (integrable_finsetSum _ fun j _ ↦ i₂ j)).symm
    _ = ∫ x, ((PDE.divergence β x * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x +
            ∑ j, β x j * (wkpCoordinateCLM (singleDerivIndex n j) a : ℝ^n → ℝ) x) *
              (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x +
          ∑ j, β x j * (wkpBaseCoordinateCLM a : ℝ^n → ℝ) x *
            (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) :=
        integral_congr_ae (.of_forall fun x ↦ by
          simp only [hβdiv, zero_mul, zero_add, Finset.sum_mul])
    _ = 0 := (integral_divergence_mul_mul_add_sum_eq_zero hβ hβb hdiv0 a g).2

/-- **`H¹` field, smooth factor.** Let `w ∈ H¹(ℝⁿ)ⁿ` be divergence-free, `φ` smooth and bounded
with bounded first derivatives, and `g ∈ H¹(ℝⁿ)`. Then the functions `wⱼ ∂ⱼφ g` and `wⱼ φ ∂ⱼg`
are integrable and `∑ⱼ (∫ wⱼ ∂ⱼφ g + ∫ wⱼ φ ∂ⱼg) = 0`. -/
theorem sum_integral_representative_mul_smooth {w : E} (hw : divergenceCLM w = 0)
    {φ : ℝ^n → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {Mφ : ℝ} (hφb : ∀ x, |φ x| ≤ Mφ) {Mφ' : ℝ}
    (hDφb : ∀ (j : Fin n) (x : ℝ^n), |∂[j] φ x| ≤ Mφ') (g : H¹(ℝ^n)) :
    (∀ j : Fin n, Integrable fun x ↦
      representative w x j * ∂[j] φ x * (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) ∧
    (∀ j : Fin n, Integrable fun x ↦ representative w x j * φ x *
      (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) ∧
    ∑ j : Fin n, ((∫ x, representative w x j * ∂[j] φ x *
        (wkpBaseCoordinateCLM g : ℝ^n → ℝ) x) +
      ∫ x, representative w x j * φ x *
        (wkpCoordinateCLM (singleDerivIndex n j) g : ℝ^n → ℝ) x) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hw2 : ∀ j : Fin n, MemLp (fun x ↦ representative w x j) 2 volume := fun j ↦
    (memLp_representative w).eval_piLp j
  have hp : ∀ j : Fin n, MemLp (fun x ↦ representative w x j * ∂[j] φ x) 2 volume := fun j ↦
    (hw2 j).mul_bounded (hφ1.continuous_partialDeriv j).aestronglyMeasurable (hDφb j)
  have hq : ∀ j : Fin n, MemLp (fun x ↦ representative w x j * φ x) 2 volume := fun j ↦
    (hw2 j).mul_bounded hφ.continuous.aestronglyMeasurable hφb
  exact sum_integral_mul_add_integral_mul_eq_zero_of_smooth
    (p := fun j x ↦ representative w x j * ∂[j] φ x)
    (q := fun j x ↦ representative w x j * φ x) hp hq
    (fun ψ hψ hψc ↦ integral_sum_representative_mul_partialDeriv_mul_eq_zero hw hφ hψ hψc) g

local notation "E₃" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-- **`H¹` field, `H¹` factor.** Let `w ∈ H¹(ℝ³)³` be divergence-free and `a`, `g ∈ H¹(ℝ³)`.
Then the functions `wⱼ ∂ⱼa g` and `wⱼ a ∂ⱼg` are integrable and
`∑ⱼ (∫ wⱼ ∂ⱼa g + ∫ wⱼ a ∂ⱼg) = 0`. This is `∑ⱼ ⟪wⱼ a, ∂ⱼa⟫ = 0` at `a + g`, `a` and `g`. -/
theorem sum_integral_representative_mul_H1 {w : E₃} (hw : divergenceCLM w = 0)
    (a g : H¹(ℝ^3)) :
    (∀ j : Fin 3, Integrable fun x ↦
      representative w x j * (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
        (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x) ∧
    (∀ j : Fin 3, Integrable fun x ↦
      representative w x j * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x) ∧
    ∑ j : Fin 3, ((∫ x, representative w x j *
        (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
          (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x) +
      ∫ x, representative w x j * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x) = 0 := by
  have hA : ∀ j : Fin 3,
      Integrable (fun x ↦ representative w x j *
        (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
          (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x) ∧
      ∫ x, representative w x j * (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
          (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x =
        inner ℝ (mulH1 (w j) g) (wkpCoordinateCLM (singleDerivIndex 3 j) a) := fun j ↦
    integrable_and_integral_eq_inner (mulH1_ae (w j) g) Filter.EventuallyEq.rfl
      (.of_forall fun x ↦ mul_right_comm _ _ _)
  have hB : ∀ j : Fin 3,
      Integrable (fun x ↦ representative w x j * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x *
        (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x) ∧
      ∫ x, representative w x j * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x *
          (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x =
        inner ℝ (mulH1 (w j) a) (wkpCoordinateCLM (singleDerivIndex 3 j) g) := fun j ↦
    integrable_and_integral_eq_inner (mulH1_ae (w j) a) Filter.EventuallyEq.rfl
      (.of_forall fun x ↦ rfl)
  refine ⟨fun j ↦ (hA j).1, fun j ↦ (hB j).1, ?_⟩
  calc ∑ j : Fin 3, ((∫ x, representative w x j *
          (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
            (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x) +
        ∫ x, representative w x j * (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x *
          (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x)
      = ∑ j : Fin 3, (inner ℝ (mulH1 (w j) g) (wkpCoordinateCLM (singleDerivIndex 3 j) a) +
          inner ℝ (mulH1 (w j) a) (wkpCoordinateCLM (singleDerivIndex 3 j) g)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [(hA j).2, (hB j).2]
    _ = (∑ j : Fin 3, inner ℝ (mulH1 (w j) (a + g))
            (wkpCoordinateCLM (singleDerivIndex 3 j) (a + g))) -
          (∑ j : Fin 3, inner ℝ (mulH1 (w j) a) (wkpCoordinateCLM (singleDerivIndex 3 j) a)) -
          ∑ j : Fin 3, inner ℝ (mulH1 (w j) g) (wkpCoordinateCLM (singleDerivIndex 3 j) g) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right]
        ring
    _ = 0 := by
        rw [sum_inner_mulH1_partial_self_eq_zero w hw (a + g),
          sum_inner_mulH1_partial_self_eq_zero w hw a,
          sum_inner_mulH1_partial_self_eq_zero w hw g, sub_zero, sub_zero]

/-! ## The sum of the pieces -/

/-- The algebra of `sum_integral_convection_product_eq_zero`: if the four pieces of
`∑ⱼ (∫ (Bⱼ + Wⱼ) (Pⱼ + Qⱼ) G + ∫ (Bⱼ + Wⱼ) (F + A) Dⱼ)` have integrable terms and vanish, then
the terms of the sum are integrable and the sum vanishes. -/
private theorem sum_integral_product_eq_zero_of_parts {B W P Q D : Fin 3 → ℝ^3 → ℝ}
    {F A G : ℝ^3 → ℝ}
    (h₁ : ∀ j, Integrable fun x ↦ B j x * P j x * G x)
    (k₁ : ∀ j, Integrable fun x ↦ B j x * F x * D j x)
    (s₁ : ∑ j, ((∫ x, B j x * P j x * G x) + ∫ x, B j x * F x * D j x) = 0)
    (h₂ : ∀ j, Integrable fun x ↦ B j x * Q j x * G x)
    (k₂ : ∀ j, Integrable fun x ↦ B j x * A x * D j x)
    (s₂ : ∑ j, ((∫ x, B j x * Q j x * G x) + ∫ x, B j x * A x * D j x) = 0)
    (h₃ : ∀ j, Integrable fun x ↦ W j x * P j x * G x)
    (k₃ : ∀ j, Integrable fun x ↦ W j x * F x * D j x)
    (s₃ : ∑ j, ((∫ x, W j x * P j x * G x) + ∫ x, W j x * F x * D j x) = 0)
    (h₄ : ∀ j, Integrable fun x ↦ W j x * Q j x * G x)
    (k₄ : ∀ j, Integrable fun x ↦ W j x * A x * D j x)
    (s₄ : ∑ j, ((∫ x, W j x * Q j x * G x) + ∫ x, W j x * A x * D j x) = 0) :
    (∀ j, Integrable fun x ↦ (B j x + W j x) * (P j x + Q j x) * G x) ∧
    (∀ j, Integrable fun x ↦ (B j x + W j x) * (F x + A x) * D j x) ∧
    ∑ j, ((∫ x, (B j x + W j x) * (P j x + Q j x) * G x) +
      ∫ x, (B j x + W j x) * (F x + A x) * D j x) = 0 := by
  have eA : ∀ (j : Fin 3) (x : ℝ^3), (B j x + W j x) * (P j x + Q j x) * G x =
      B j x * P j x * G x + B j x * Q j x * G x + W j x * P j x * G x +
        W j x * Q j x * G x := fun j x ↦ by ring
  have eB : ∀ (j : Fin 3) (x : ℝ^3), (B j x + W j x) * (F x + A x) * D j x =
      B j x * F x * D j x + B j x * A x * D j x + W j x * F x * D j x +
        W j x * A x * D j x := fun j x ↦ by ring
  have hA : ∀ j : Fin 3, Integrable (fun x ↦ (B j x + W j x) * (P j x + Q j x) * G x) ∧
      ∫ x, (B j x + W j x) * (P j x + Q j x) * G x =
        (∫ x, B j x * P j x * G x) + (∫ x, B j x * Q j x * G x) +
          (∫ x, W j x * P j x * G x) + ∫ x, W j x * Q j x * G x := fun j ↦
    PDE.Analysis.integrable_and_integral_eq_add_four (h₁ j) (h₂ j) (h₃ j) (h₄ j) (eA j)
  have hB : ∀ j : Fin 3, Integrable (fun x ↦ (B j x + W j x) * (F x + A x) * D j x) ∧
      ∫ x, (B j x + W j x) * (F x + A x) * D j x =
        (∫ x, B j x * F x * D j x) + (∫ x, B j x * A x * D j x) +
          (∫ x, W j x * F x * D j x) + ∫ x, W j x * A x * D j x := fun j ↦
    PDE.Analysis.integrable_and_integral_eq_add_four (k₁ j) (k₂ j) (k₃ j) (k₄ j) (eB j)
  refine ⟨fun j ↦ (hA j).1, fun j ↦ (hB j).1, ?_⟩
  calc ∑ j, ((∫ x, (B j x + W j x) * (P j x + Q j x) * G x) +
        ∫ x, (B j x + W j x) * (F x + A x) * D j x)
      = ∑ j, (((∫ x, B j x * P j x * G x) + ∫ x, B j x * F x * D j x) +
          ((∫ x, B j x * Q j x * G x) + ∫ x, B j x * A x * D j x) +
          ((∫ x, W j x * P j x * G x) + ∫ x, W j x * F x * D j x) +
          ((∫ x, W j x * Q j x * G x) + ∫ x, W j x * A x * D j x)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [(hA j).2, (hB j).2]; ring
    _ = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s₁, s₂, s₃,
          s₄, add_zero, add_zero, add_zero]

/-- The algebra of `sum_integral_convection_self_eq_zero`: if `∑ⱼ (∫ Bⱼ Qⱼ A + ∫ Bⱼ A Qⱼ) = 0`
and the same holds for `W`, with integrable terms, then `∑ⱼ ∫ (Bⱼ + Wⱼ) Qⱼ A = 0`. -/
private theorem sum_integral_self_eq_zero_of_parts {B W Q : Fin 3 → ℝ^3 → ℝ} {A : ℝ^3 → ℝ}
    (h₂ : ∀ j, Integrable fun x ↦ B j x * Q j x * A x)
    (s₂ : ∑ j, ((∫ x, B j x * Q j x * A x) + ∫ x, B j x * A x * Q j x) = 0)
    (h₄ : ∀ j, Integrable fun x ↦ W j x * Q j x * A x)
    (s₄ : ∑ j, ((∫ x, W j x * Q j x * A x) + ∫ x, W j x * A x * Q j x) = 0) :
    (∀ j, Integrable fun x ↦ (B j x + W j x) * Q j x * A x) ∧
    ∑ j, ∫ x, (B j x + W j x) * Q j x * A x = 0 := by
  have e : ∀ (j : Fin 3) (x : ℝ^3), (B j x + W j x) * Q j x * A x =
      B j x * Q j x * A x + W j x * Q j x * A x := fun j x ↦ by ring
  have hi : ∀ j : Fin 3, Integrable fun x ↦ (B j x + W j x) * Q j x * A x := fun j ↦
    ((h₂ j).add (h₄ j)).congr (.of_forall fun x ↦ (e j x).symm)
  have hsplit : ∀ j : Fin 3, ∫ x, (B j x + W j x) * Q j x * A x =
      (∫ x, B j x * Q j x * A x) + ∫ x, W j x * Q j x * A x := fun j ↦
    (integral_congr_ae (.of_forall (e j))).trans (integral_add (h₂ j) (h₄ j))
  have hB : ∀ j : Fin 3, ∫ x, B j x * A x * Q j x = ∫ x, B j x * Q j x * A x := fun j ↦
    integral_congr_ae (.of_forall fun x ↦ mul_right_comm _ _ _)
  have hW : ∀ j : Fin 3, ∫ x, W j x * A x * Q j x = ∫ x, W j x * Q j x * A x := fun j ↦
    integral_congr_ae (.of_forall fun x ↦ mul_right_comm _ _ _)
  have t₂ : ∑ j, ∫ x, B j x * Q j x * A x = 0 := by
    have h : ∑ j, ((∫ x, B j x * Q j x * A x) + ∫ x, B j x * A x * Q j x) =
        2 * ∑ j, ∫ x, B j x * Q j x * A x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hB j]; ring
    linarith
  have t₄ : ∑ j, ∫ x, W j x * Q j x * A x = 0 := by
    have h : ∑ j, ((∫ x, W j x * Q j x * A x) + ∫ x, W j x * A x * Q j x) =
        2 * ∑ j, ∫ x, W j x * Q j x * A x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hW j]; ring
    linarith
  refine ⟨hi, ?_⟩
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, t₂, t₄, add_zero]

/-- **The convection of a product.** Let `β` be a divergence-free bounded `C¹` field of
`L⁴(ℝ³)`, `w ∈ H¹(ℝ³)³` divergence-free, `φ` a smooth bounded function of `L⁴` whose first
derivatives are bounded and square integrable, and `a`, `g ∈ H¹(ℝ³)`. With `A = β + w` and
`f = φ + a`, the functions `Aⱼ ∂ⱼf g` and `Aⱼ f ∂ⱼg` are integrable and

`∑ⱼ (∫ Aⱼ ∂ⱼf g + ∫ Aⱼ f ∂ⱼg) = 0`,

which is `∫ A·∇(f g) = 0`. No field has compact support, and `β` and `φ` need not be square
integrable. The sum is split into the four pieces above. -/
theorem sum_integral_convection_product_eq_zero {β : ℝ^3 → ℝ^3} (hβ : ContDiff ℝ 1 β)
    (hβdiv : ∀ x, PDE.divergence β x = 0) {Mβ : ℝ} (hβb : ∀ x, ‖β x‖ ≤ Mβ)
    (hβ4 : MemLp β 4 volume) {w : E₃} (hw : divergenceCLM w = 0) {φ : ℝ^3 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {Mφ : ℝ} (hφb : ∀ x, |φ x| ≤ Mφ) (hφ4 : MemLp φ 4 volume)
    {Mφ' : ℝ} (hDφb : ∀ (j : Fin 3) (x : ℝ^3), |∂[j] φ x| ≤ Mφ')
    (hDφ2 : ∀ j : Fin 3, MemLp (∂[j] φ) 2 volume) (a g : H¹(ℝ^3)) :
    (∀ j : Fin 3, Integrable fun x ↦ (β x j + representative w x j) *
      (∂[j] φ x + (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x) *
        (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x) ∧
    (∀ j : Fin 3, Integrable fun x ↦ (β x j + representative w x j) *
      (φ x + (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x) *
        (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x) ∧
    ∑ j : Fin 3, ((∫ x, (β x j + representative w x j) *
        (∂[j] φ x + (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x) *
          (wkpBaseCoordinateCLM g : ℝ^3 → ℝ) x) +
      ∫ x, (β x j + representative w x j) * (φ x + (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x) *
        (wkpCoordinateCLM (singleDerivIndex 3 j) g : ℝ^3 → ℝ) x) = 0 := by
  obtain ⟨h₁, k₁, s₁⟩ := sum_integral_smooth_mul_smooth hβ hβdiv hβb hβ4 (hφ.of_le (by simp))
    hφ4 hDφ2 g
  obtain ⟨h₂, k₂, s₂⟩ := sum_integral_smooth_mul_H1 hβ hβdiv hβb a g
  obtain ⟨h₃, k₃, s₃⟩ := sum_integral_representative_mul_smooth hw hφ hφb hDφb g
  obtain ⟨h₄, k₄, s₄⟩ := sum_integral_representative_mul_H1 hw a g
  exact sum_integral_product_eq_zero_of_parts h₁ k₁ s₁ h₂ k₂ s₂ h₃ k₃ s₃ h₄ k₄ s₄

/-- **The convection of a square.** Let `β` be a divergence-free bounded `C¹` field on `ℝ³`,
`w ∈ H¹(ℝ³)³` divergence-free and `a ∈ H¹(ℝ³)`. With `A = β + w`, the functions `Aⱼ ∂ⱼa a` are
integrable and `∑ⱼ ∫ Aⱼ ∂ⱼa a = 0`, which is `∫ A·∇(a² / 2) = 0`: the transport of `a` by `A`
does no work on `a`. It is half of the pieces with an `H¹` factor at `g = a`. -/
theorem sum_integral_convection_self_eq_zero {β : ℝ^3 → ℝ^3} (hβ : ContDiff ℝ 1 β)
    (hβdiv : ∀ x, PDE.divergence β x = 0) {Mβ : ℝ} (hβb : ∀ x, ‖β x‖ ≤ Mβ) {w : E₃}
    (hw : divergenceCLM w = 0) (a : H¹(ℝ^3)) :
    (∀ j : Fin 3, Integrable fun x ↦ (β x j + representative w x j) *
      (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
        (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x) ∧
    ∑ j : Fin 3, ∫ x, (β x j + representative w x j) *
      (wkpCoordinateCLM (singleDerivIndex 3 j) a : ℝ^3 → ℝ) x *
        (wkpBaseCoordinateCLM a : ℝ^3 → ℝ) x = 0 := by
  obtain ⟨h₂, -, s₂⟩ := sum_integral_smooth_mul_H1 hβ hβdiv hβb a a
  obtain ⟨h₄, -, s₄⟩ := sum_integral_representative_mul_H1 hw a a
  exact sum_integral_self_eq_zero_of_parts h₂ s₂ h₄ s₄

end NavierStokes.Stationary
