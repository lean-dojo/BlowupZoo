/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Compatibility.InitialH1OperatorProduct
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# The affine coordinate trial

For a terminal coordinate `ξ_T` and a frame path `A`, the affine trial is the velocity of the path
`t ↦ A t ((t / T) ξ_T)`, the split `ξ = ξ_0 + t ξ_T / t0` stated after Lemma 3.2. The trial
reaches `A T ξ_T` at the terminal time and stays in the moving plane when `A` does. It realizes
the same terminal coordinate at neighboring labels, so the differences estimated in
`fixedAffineEndpoint_sub_norm_le` are differences of solutions with equal endpoint data.

## Main definitions

* `affineTrial`: the affine trial velocity, as a map of `ξ_T`.

## Main results

* `affineTrial_primitive`, `affineTrial_terminal`, `affineTrial_tangent`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.2.
-/

public section

noncomputable section


namespace Euler.TransverseEndpointParameter

open Set InnerProductSpace ContinuousLinearMap Euler.TimeLp Euler.InitialTimePrimitive
  Euler.VolterraConvolution
open scoped ContDiff

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)

section AffineTrial

variable (A A₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))

/-- The velocity of the affine trial path `t ↦ A t ((t / T) ξ_T)`, as a map of `ξ_T`. -/
@[expose] def affineTrial : U →L[ℝ] TimeLp T E :=
  (initialProductDerivative T hT A A₁).comp
    ((constantFieldOperator T hT).comp (T⁻¹ • ContinuousLinearMap.id ℝ U))

/-- The displacement of the affine trial at time `t` is `A t ((t/T) ξ_T)`. -/
theorem affineTrial_primitive
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (ξT : U) (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (affineTrial T hT A A₁ ξT) t =
      A t (((t : ℝ) / T) • ξT) := by
  change initialPrimitive T hT
    (initialProductDerivative T hT A A₁ (constantFieldOperator T hT (T⁻¹ • ξT))) t = _
  rw [initialPrimitive_initialProductDerivative T hT A A₁ hA,
    initialPrimitive_constantFieldOperator, smul_smul, div_eq_mul_inv]

/-- The affine trial reaches the terminal displacement `A T ξ_T`. -/
theorem affineTrial_terminal (hTpos : 0 < T)
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (ξT : U) :
    initialPrimitive T hT (affineTrial T hT A A₁ ξT) ⟨T, hT, le_rfl⟩ =
      A ⟨T, hT, le_rfl⟩ ξT := by
  rw [affineTrial_primitive T hT A A₁ hA, div_self hTpos.ne', one_smul]

/-- If `A` maps into `m⊥`, the affine trial displacement is orthogonal to `m`. -/
theorem affineTrial_tangent
    (hA : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT A) (A₁ t) (Icc (0 : ℝ) T) t)
    (m : Icc (0 : ℝ) T → E) (hm : ∀ t v, ⟪m t, A t v⟫_ℝ = 0)
    (ξT : U) (t : Icc (0 : ℝ) T) :
    ⟪m t, initialPrimitive T hT (affineTrial T hT A A₁ ξT) t⟫_ℝ = 0 := by
  rw [affineTrial_primitive T hT A A₁ hA]
  exact hm t _

end AffineTrial

end Euler.TransverseEndpointParameter
