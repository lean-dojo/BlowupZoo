/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Hilbert.Coercive.Projection
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Time regularity of coercive inverses

A coercive operator `T` with `c‖x‖² ≤ ⟪T x, x⟫` has a bounded inverse, which agrees with the Banach-
algebra ring inverse. Consequently a differentiable family `T(t)` has a differentiable family of
inverses, and the solution `u = T⁻¹ f` satisfies `u' = T⁻¹ (f' - T' u)`. Difference quotients and
iterated commutators with translations organize the same estimate for spatial derivatives. This is
the regularity step for the Lax-Milgram solution of the mean inverse (3.21).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

section

namespace Euler.InverseRegularity

open Euler.CoerciveProjection InnerProductSpace ContinuousLinearMap
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The coercive inverse agrees with the operator inverse `ContinuousLinearMap.inverse T`. -/
theorem coerciveInverse_eq_mapInverse (T : E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) :
    coerciveInverse T c hc hT = T.inverse := by
  have he : (coerciveEquiv T c hc hT : E →L[ℝ] E) = T := by
    ext x
    exact coerciveEquiv_apply T c hc hT x
  calc
    coerciveInverse T c hc hT =
        (coerciveEquiv T c hc hT).symm.toContinuousLinearMap := rfl
    _ = (coerciveEquiv T c hc hT : E →L[ℝ] E).inverse :=
      (ContinuousLinearMap.inverse_equiv (coerciveEquiv T c hc hT)).symm
    _ = T.inverse := congrArg ContinuousLinearMap.inverse he

/-- The coercive inverse agrees with the ring inverse of `T`. -/
theorem coerciveInverse_eq_ringInverse (T : E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪T x, x⟫_ℝ) :
    coerciveInverse T c hc hT = Ring.inverse T := by
  rw [ContinuousLinearMap.ringInverse_eq_inverse]
  exact coerciveInverse_eq_mapInverse T c hc hT

/-- The time derivative of the constructed inverse is `-I T' I`. -/
private theorem hasDerivAt_coerciveInverse (T : ℝ → E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hT : ∀ t x, c * ‖x‖ ^ 2 ≤ ⟪T t x, x⟫_ℝ)
    (t : ℝ) (T₁ : E →L[ℝ] E) (hder : HasDerivAt T T₁ t) :
    HasDerivAt (fun s ↦ coerciveInverse (T s) c hc (hT s))
      (-(coerciveInverse (T t) c hc (hT t)).comp
        (T₁.comp (coerciveInverse (T t) c hc (hT t)))) t := by
  let u : (E →L[ℝ] E)ˣ := (coerciveEquiv (T t) c hc (hT t)).toUnit
  have hu : (u : E →L[ℝ] E) = T t := by
    ext x
    exact coerciveEquiv_apply (T t) c hc (hT t) x
  have hui : (↑u⁻¹ : E →L[ℝ] E) = coerciveInverse (T t) c hc (hT t) := rfl
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have hcomp := hi.comp_hasDerivAt t hder
  have hfun : (fun s ↦ coerciveInverse (T s) c hc (hT s)) = Ring.inverse ∘ T := by
    funext s
    exact coerciveInverse_eq_ringInverse (T s) c hc (hT s)
  rw [hfun]
  simpa only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hui,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hcomp

/-- Derivative of the coercive solution: `(T⁻¹ f)' = T⁻¹ (f' - T' T⁻¹ f)`. -/
theorem hasDerivAt_coerciveSolution (T : ℝ → E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
    (hT : ∀ t x, c * ‖x‖ ^ 2 ≤ ⟪T t x, x⟫_ℝ)
    (f : ℝ → E) (t : ℝ) (T₁ : E →L[ℝ] E) (f₁ : E)
    (hder : HasDerivAt T T₁ t) (hf : HasDerivAt f f₁ t) :
    HasDerivAt (fun s ↦ coerciveInverse (T s) c hc (hT s) (f s))
      (coerciveInverse (T t) c hc (hT t)
        (f₁ - T₁ (coerciveInverse (T t) c hc (hT t) (f t)))) t := by
  convert (hasDerivAt_coerciveInverse T c hc hT t T₁ hder).clm_apply hf using 1
  simp only [neg_apply, ContinuousLinearMap.comp_apply, map_sub]
  abel

section Projected

variable (S : Submodule ℝ E) [CompleteSpace S]

omit [CompleteSpace E] in
/-- Compression to a closed subspace commutes with time differentiation. -/
theorem hasDerivAt_projectedOperator (G : ℝ → E →L[ℝ] E) (t : ℝ)
    (G₁ : E →L[ℝ] E) (hder : HasDerivAt G G₁ t) :
    HasDerivAt (fun s ↦ projectedOperator S (G s)) (projectedOperator S G₁) t := by
  simpa only [zero_comp, comp_zero, zero_add, add_zero, projectedOperator, comp_assoc] using
    (hasDerivAt_const t S.orthogonalProjectionOnto).clm_comp
      (hder.clm_comp (hasDerivAt_const t S.subtypeL))

end Projected

end Euler.InverseRegularity

end

end
