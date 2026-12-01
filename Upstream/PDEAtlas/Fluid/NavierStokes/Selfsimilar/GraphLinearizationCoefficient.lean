/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Selfsimilar.GraphLinearization
public import PDE.Fluid.NavierStokes.Stationary.Representative
public import PDE.Spaces.Sobolev.Variational.Spaces.WholeSpaceL2Pairing

/-!
# The weak self-similar linearization as a function of its coefficient

## Motivation

The linearization `L_b` of the self-similar Navier-Stokes equation at a profile `b` is used at
`b + s γ` when the profile is varied in a direction `γ`. How does `L_b` depend on `b`, and which
field represents the variation of `⟨L_b v, w⟩` in `b`?

## The idea

Only the convection terms `(b·∇)h + (h·∇)b` contain `b`, and they are linear in `b`. So
`L_{b + sγ} = L_b + s C_γ` exactly, where `C_γ` is the convection form with coefficient `γ`. No
smallness and no limit enter.

For a divergence-free `v` the convection form is
`C_γ(v, w) = Σᵢⱼ ∫ γⱼ ∂ⱼvᵢ wᵢ - Σᵢⱼ ∫ γᵢ vⱼ ∂ⱼwᵢ`: the middle term of the weak form is
`∫ (div v)(γ·w)` and vanishes. Collecting the factor of each `γⱼ` gives
`C_γ(v, w) = ∫ γ · (w·∇ᵀv - (v·∇)w)`, with `(w·∇ᵀv)ⱼ = Σᵢ wᵢ ∂ⱼvᵢ` and
`((v·∇)w)ⱼ = Σᵢ vᵢ ∂ᵢwⱼ`. The field in the bracket is a product of `L²` functions, so it is
integrable against the bounded `γ`.

## Main results

Scope of each: all coefficients with components in `L∞`, all fields in vector `H¹`, all
dimensions.

* `convectionForm_add_smul`, `boundedPart_add_smul`: the two forms at `b + s γ`.
* `DilationTestSpace.linearization_add_smul_apply`, `DilationTestSpace.linearization_add_smul`:
  `L_{b + sγ} h = L_b h + s C_γ(h, ·)` on the graph domain.
* `convectionForm_of_divergence_eq_zero`: the convection form of a divergence-free field without
  its middle term.
* `convectionGradient`, `integral_coeff_mul_convectionGradient`: for divergence-free `v`,
  `C_γ(v, w) = ∫ Σⱼ γⱼ (w·∇ᵀv - (v·∇)w)ⱼ`, with integrability.

## Relations

Uses `convectionForm_apply`, `boundedPart_apply`, `DilationTestSpace.linearization_apply`
(`GraphLinearization`), `divergenceCLM_apply`, `Stationary.representative`,
`Stationary.gradientRepresentative`, `mulLpLeft_apply_ae` and
`integrable_and_integral_eq_inner`. `convectionForm_eq_sum_inner` (`GraphConvection`) is the
other reading of the same form, with the derivative moved back onto a `W^{1,∞}` coefficient.
`NavierStokes.Nonuniqueness.Exact.Construction` uses these statements for Appendix C and (5.1) of
Hou, Wang and Yang: the derivative of an eigenvalue in the direction `γ` is
`C_γ(v^r, v^l) / ⟨v^l, v^r⟩`.

## What stays open

The dependence on `b` is stated at the points `b + s γ`. A bundled linear map
`b ↦ convectionForm b` with its norm bound, as `multiplicationCoeffFormCLMOf` has for elliptic
forms, is not built here.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (1.9), p. 3, (5.1), p. 48, and
  Appendix C, pp. 73-74.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal Sobolev ContDiff SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Selfsimilar

open Stationary
open PDE.Analysis.Evolution (restrictForm restrictForm_apply)

variable {n : ℕ}

local notation "H" => PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))

/-! ### The forms at `b + s γ` -/

/-- **The convection form is linear in its coefficient.** For coefficients `b` and `γ` with
components in `L∞`, a real `s` and `v, w ∈ H¹`,
`convectionForm (b + s • γ) v w = convectionForm b v w + s * convectionForm γ v w`.
Each of the three terms of the weak form contains one factor of the coefficient. -/
theorem convectionForm_add_smul (b γ : Fin n → DerivLp n ∞ univ) (s : ℝ) (v w : H) :
    convectionForm (b + s • γ) v w = convectionForm b v w + s * convectionForm γ v w := by
  rw [convectionForm_apply, convectionForm_apply, convectionForm_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, mulLpLeft_apply, Lp.smul_add, Lp.smul_assoc,
    inner_add_left, real_inner_smul_left]
  ring

/-- The bounded part of the weak linearization at `b + s • γ` is the bounded part at `b` plus
`s` times the convection form of `γ`. The mass and gradient terms do not contain the
coefficient. -/
theorem boundedPart_add_smul (b γ : Fin n → DerivLp n ∞ univ) (s : ℝ) (v w : H) :
    boundedPart (b + s • γ) v w = boundedPart b v w + s * convectionForm γ v w := by
  rw [boundedPart_apply, boundedPart_apply, convectionForm_add_smul]
  ring

namespace DilationTestSpace

variable (T : DilationTestSpace n)

/-- The linearization of `h` in the graph domain, tested against `φ` in the closed span of the
test fields: the bounded part minus half the dilation drift. -/
theorem linearization_apply_apply (b : Fin n → DerivLp n ∞ univ) (h : T.graphDomain)
    (φ : T.space) :
    T.linearization b h φ =
      boundedPart b ((h : T.space) : H) (φ : H) - (1 / 2) * T.dilationDrift h φ := by
  rw [linearization_apply, sub_apply, smul_apply, restrictForm_apply, smul_eq_mul]

/-- **The weak linearization is affine in its coefficient.** For `h` in the graph domain and
`φ` in the closed span of the test fields,
`L_{b + sγ} h (φ) = L_b h (φ) + s * convectionForm γ h φ`. The drift does not contain the
coefficient, so the graph domain is the same for every coefficient. -/
theorem linearization_add_smul_apply (b γ : Fin n → DerivLp n ∞ univ) (s : ℝ)
    (h : T.graphDomain) (φ : T.space) :
    T.linearization (b + s • γ) h φ =
      T.linearization b h φ + s * convectionForm γ ((h : T.space) : H) (φ : H) := by
  rw [T.linearization_apply_apply, T.linearization_apply_apply, boundedPart_add_smul]
  ring

/-- The weak linearization at `b + s • γ`, as a functional on the closed span of the test
fields: `L_{b + sγ} h = L_b h + s • C_γ h`, with `C_γ` the convection form of `γ` restricted to
the closed span. -/
theorem linearization_add_smul (b γ : Fin n → DerivLp n ∞ univ) (s : ℝ) (h : T.graphDomain) :
    T.linearization (b + s • γ) h =
      T.linearization b h + s • restrictForm T.space (convectionForm γ) (h : T.space) :=
  ContinuousLinearMap.ext fun φ ↦ by
    rw [T.linearization_add_smul_apply, add_apply, smul_apply, restrictForm_apply, smul_eq_mul]

end DilationTestSpace

/-! ### Divergence-free fields -/

/-- **The convection form of a divergence-free field.** If `div v = 0`, then

`convectionForm γ v w = Σᵢⱼ (⟪γⱼ ∂ⱼvᵢ, wᵢ⟫ - ⟪γᵢ vⱼ, ∂ⱼwᵢ⟫)`,

that is `⟨(γ·∇)v, w⟩ - ⟨(v·∇)w, γ⟩`. The middle term `Σᵢⱼ ⟪γᵢ ∂ⱼvⱼ, wᵢ⟫` of the weak form is
`Σᵢ ⟪γᵢ div v, wᵢ⟫` and vanishes. -/
theorem convectionForm_of_divergence_eq_zero (γ : Fin n → DerivLp n ∞ univ) {v : H}
    (hv : divergenceCLM v = 0) (w : H) :
    convectionForm γ v w = ∑ i, ∑ j,
      (inner ℝ (mulLpLeft (γ j) (wkpCoordinateCLM (singleDerivIndex n j) (v i)))
          (wkpBaseCoordinateCLM (w i)) -
        inner ℝ (mulLpLeft (γ i) (wkpBaseCoordinateCLM (v j)))
          (wkpCoordinateCLM (singleDerivIndex n j) (w i))) := by
  -- the middle term is the pairing with `γᵢ div v`
  have hmid (i : Fin n) : ∑ j,
      inner ℝ (mulLpLeft (γ i) (wkpCoordinateCLM (singleDerivIndex n j) (v j)))
        (wkpBaseCoordinateCLM (w i)) = 0 := by
    rw [← sum_inner, ← map_sum, ← divergenceCLM_apply, hv, map_zero, inner_zero_left]
  rw [convectionForm_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hmid i, sub_zero,
    ← Finset.sum_sub_distrib]

/-- The pairing of `γ u` with `w` in `L²` is the integral of the product of the
representatives: for `γ ∈ L∞` and `u, w ∈ L²`, the function `γ u w` is integrable and
`∫ γ u w = ⟪γ u, w⟫`. -/
theorem integral_mul_mul_eq_inner_mulLpLeft (γ : DerivLp n ∞ univ) (u w : DerivLp n 2 univ) :
    Integrable (fun x ↦ (γ : ℝ^n → ℝ) x * (u : ℝ^n → ℝ) x * (w : ℝ^n → ℝ) x) ∧
      ∫ x, (γ : ℝ^n → ℝ) x * (u : ℝ^n → ℝ) x * (w : ℝ^n → ℝ) x =
        inner ℝ (mulLpLeft γ u) w := by
  have h := mulLpLeft_apply_ae γ u
  simp only [domainMeasure, Measure.restrict_univ] at h
  exact integrable_and_integral_eq_inner h (EventuallyEq.refl _ _)
    (Eventually.of_forall fun _ ↦ rfl)

/-- The field `w·∇ᵀv - (v·∇)w` at the point `x`, in the chosen representatives: its component
`j` is `Σᵢ (∂ⱼvᵢ wᵢ - vᵢ ∂ᵢwⱼ)`. Paired with a coefficient `γ` it gives the convection form
`convectionForm γ v w` of a divergence-free `v`
(`integral_coeff_mul_convectionGradient`). -/
def convectionGradient (v w : H) (x : ℝ^n) (j : Fin n) : ℝ :=
  ∑ i, (gradientRepresentative v x i j * representative w x i -
    representative v x i * gradientRepresentative w x j i)

/-- The part of `integral_coeff_mul_convectionGradient` with one component `γⱼ` of the
coefficient: integrability, and the integral as a sum of `L²` inner products. -/
private theorem integral_coeff_mul_convectionGradient_apply (γ : Fin n → DerivLp n ∞ univ)
    (v w : H) (j : Fin n) :
    Integrable (fun x ↦ (γ j : ℝ^n → ℝ) x * convectionGradient v w x j) ∧
      ∫ x, (γ j : ℝ^n → ℝ) x * convectionGradient v w x j = ∑ i,
        (inner ℝ (mulLpLeft (γ j) (wkpCoordinateCLM (singleDerivIndex n j) (v i)))
            (wkpBaseCoordinateCLM (w i)) -
          inner ℝ (mulLpLeft (γ j) (wkpBaseCoordinateCLM (v i)))
            (wkpCoordinateCLM (singleDerivIndex n i) (w j))) := by
  -- the two kinds of terms, each an `L²` pairing
  have a1 (i : Fin n) := integral_mul_mul_eq_inner_mulLpLeft (γ j)
    (wkpCoordinateCLM (singleDerivIndex n j) (v i)) (wkpBaseCoordinateCLM (w i))
  have a2 (i : Fin n) := integral_mul_mul_eq_inner_mulLpLeft (γ j)
    (wkpBaseCoordinateCLM (v i)) (wkpCoordinateCLM (singleDerivIndex n i) (w j))
  have hsub (i : Fin n) : Integrable (fun x ↦
      (γ j : ℝ^n → ℝ) x * (wkpCoordinateCLM (singleDerivIndex n j) (v i) : ℝ^n → ℝ) x *
          (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) x -
        (γ j : ℝ^n → ℝ) x * (wkpBaseCoordinateCLM (v i) : ℝ^n → ℝ) x *
          (wkpCoordinateCLM (singleDerivIndex n i) (w j) : ℝ^n → ℝ) x) :=
    (a1 i).1.sub (a2 i).1
  -- the integrand as a sum of these terms
  have hfun : (fun x ↦ (γ j : ℝ^n → ℝ) x * convectionGradient v w x j) = fun x ↦ ∑ i,
      ((γ j : ℝ^n → ℝ) x * (wkpCoordinateCLM (singleDerivIndex n j) (v i) : ℝ^n → ℝ) x *
          (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) x -
        (γ j : ℝ^n → ℝ) x * (wkpBaseCoordinateCLM (v i) : ℝ^n → ℝ) x *
          (wkpCoordinateCLM (singleDerivIndex n i) (w j) : ℝ^n → ℝ) x) := by
    funext x
    rw [convectionGradient, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (γ j : ℝ^n → ℝ) x *
        ((wkpCoordinateCLM (singleDerivIndex n j) (v i) : ℝ^n → ℝ) x *
            (wkpBaseCoordinateCLM (w i) : ℝ^n → ℝ) x -
          (wkpBaseCoordinateCLM (v i) : ℝ^n → ℝ) x *
            (wkpCoordinateCLM (singleDerivIndex n i) (w j) : ℝ^n → ℝ) x) = _
    ring
  rw [hfun]
  refine ⟨integrable_finsetSum _ fun i _ ↦ hsub i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hsub i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sub (a1 i).1 (a2 i).1, (a1 i).2, (a2 i).2]

/-- **The convection form as an integral against the coefficient.** Let `γ` have components in
`L∞` and let `v, w ∈ H¹` with `div v = 0`. Then `x ↦ Σⱼ γⱼ(x) (w·∇ᵀv - (v·∇)w)ⱼ(x)` is
integrable and

`∫ Σⱼ γⱼ (w·∇ᵀv - (v·∇)w)ⱼ = convectionForm γ v w`.

So the field `convectionGradient v w` represents the linear functional
`γ ↦ convectionForm γ v w` in the `L²` pairing. The proof writes each term of
`convectionForm_of_divergence_eq_zero` as an integral and exchanges the two summations in the
second group. -/
theorem integral_coeff_mul_convectionGradient (γ : Fin n → DerivLp n ∞ univ) {v : H}
    (hv : divergenceCLM v = 0) (w : H) :
    Integrable (fun x ↦ ∑ j, (γ j : ℝ^n → ℝ) x * convectionGradient v w x j) ∧
      ∫ x, ∑ j, (γ j : ℝ^n → ℝ) x * convectionGradient v w x j = convectionForm γ v w := by
  have h (j : Fin n) := integral_coeff_mul_convectionGradient_apply γ v w j
  refine ⟨integrable_finsetSum _ fun j _ ↦ (h j).1, ?_⟩
  rw [integral_finsetSum _ fun j _ ↦ (h j).1, convectionForm_of_divergence_eq_zero γ hv w]
  refine (Finset.sum_congr rfl fun j _ ↦ (h j).2).trans ?_
  -- both sides are differences of two double sums; the first pair differs by the order of
  -- summation, the second pair by the names of the indices
  simp only [Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

end NavierStokes.Selfsimilar
