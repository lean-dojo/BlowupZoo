/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Hilbert.Coercive.Projection
import Euler.Analysis.Energy.Coercivity.DNSelection
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.Star.Real
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The endpoint Schur complement of a coercive form

Let `A` be a coercive operator on `E` and `S` a closed zero-trace subspace. Subtracting from a
trial extension `x` the solution of the `A`-form on `S` gives the stationary part of `x`. It is
`A`-orthogonal to `S` and, for symmetric `A`, minimizes the form among extensions with the same
trace. Composing a bounded lift `L` with it gives the endpoint operator, a positive operator
bounded by the energy of any trial lift.

## Main definitions

* `stationaryPart`: the stationary extension `x - correction x`.
* `endpointOperator`: the operator representing the stationary endpoint energy.

## Main results

* `stationaryPart_minimizes`: the stationary part minimizes the form in its trace class.
* `endpointOperator_positive`, `endpointOperator_norm_le`: positivity and the norm bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.DirichletEndpointReduction

open InnerProductSpace ContinuousLinearMap Euler.CoerciveProjection

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

variable (S : Submodule ℝ E) [CompleteSpace S]
  (A : E →L[ℝ] E) (c : ℝ) (hc : 0 < c)
  (hA : ∀ x, c * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)

/-- The zero-trace correction: the solution in `S` of the `A`-form with right side `A x`. -/
@[expose] def correction : E →L[ℝ] S :=
  (projectedInverse S A c hc hA).comp (S.orthogonalProjectionOnto.comp A)

/-- The stationary part `x - correction x` of a trial extension `x`. -/
@[expose] def stationaryPart : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - S.subtypeL.comp (correction S A c hc hA)

/-- The stationary part is `x` minus its correction. -/
private theorem stationaryPart_eq (x : E) :
    stationaryPart S A c hc hA x = x - (correction S A c hc hA x : E) := rfl

/-- The correction has the same `A`-pairing as `x` against every vector of the subspace. -/
private theorem correction_equation (x : E) (v : S) :
    ⟪A (correction S A c hc hA x : E), (v : E)⟫_ℝ = ⟪A x, (v : E)⟫_ℝ := by
  rw [← projectedOperator_inner S A]
  change ⟪projectedOperator S A
    (projectedInverse S A c hc hA (S.orthogonalProjectionOnto (A x))), v⟫_ℝ = _
  rw [projectedOperator_inverse_apply]
  exact S.inner_orthogonalProjectionOnto_eq_of_mem_right v (A x)

/-- The stationary part is `A`-orthogonal to the zero-trace subspace. -/
theorem stationaryPart_orthogonal (x : E) (v : S) :
    ⟪A (stationaryPart S A c hc hA x), (v : E)⟫_ℝ = 0 := by
  rw [stationaryPart_eq, map_sub, inner_sub_left, correction_equation, sub_self]

/-- The stationary part differs from `x` by a vector of the subspace. -/
theorem stationaryPart_sub_mem (x : E) : stationaryPart S A c hc hA x - x ∈ S := by
  rw [stationaryPart_eq]
  have he : x - (correction S A c hc hA x : E) - x =
      -(correction S A c hc hA x : E) := by abel
  rw [he]
  exact S.neg_mem (correction S A c hc hA x).property

/-- The energy of the stationary part plus a zero-trace variation `v` is the sum of the two
energies. -/
private theorem energy_split (hAs : A.IsSymmetric) (x : E) (v : S) :
    ⟪A (stationaryPart S A c hc hA x + (v : E)),
      stationaryPart S A c hc hA x + (v : E)⟫_ℝ =
        ⟪A (stationaryPart S A c hc hA x), stationaryPart S A c hc hA x⟫_ℝ +
          ⟪A (v : E), (v : E)⟫_ℝ := by
  have hz := stationaryPart_orthogonal S A c hc hA x v
  have hz' : ⟪A (v : E), stationaryPart S A c hc hA x⟫_ℝ = 0 := by
    have hs := hAs (v : E) (stationaryPart S A c hc hA x)
    change ⟪A (v : E), stationaryPart S A c hc hA x⟫_ℝ =
      ⟪(v : E), A (stationaryPart S A c hc hA x)⟫_ℝ at hs
    rw [hs, real_inner_comm]
    exact hz
  simp only [map_add, inner_add_left, inner_add_right, hz, hz', add_zero, zero_add]

/-- The solved extension minimizes the quadratic form in its trace class. -/
private theorem stationaryPart_minimizes (hAs : A.IsSymmetric) (x : E) :
    ⟪A (stationaryPart S A c hc hA x), stationaryPart S A c hc hA x⟫_ℝ ≤
      ⟪A x, x⟫_ℝ := by
  have he := energy_split S A c hc hA hAs x (correction S A c hc hA x)
  rw [stationaryPart_eq, sub_add_cancel] at he
  have hp := hA (correction S A c hc hA x : E)
  have hc0 := mul_nonneg hc.le (sq_nonneg ‖(correction S A c hc hA x : E)‖)
  rw [stationaryPart_eq]
  linarith

variable [CompleteSpace E]

/-- The bounded trial lift `L` followed by the stationary projection. -/
@[expose] def endpointExtension (L : U →L[ℝ] E) : U →L[ℝ] E :=
  (stationaryPart S A c hc hA).comp L

/-- The operator representing the stationary endpoint energy. -/
@[expose] def endpointOperator (L : U →L[ℝ] E) : U →L[ℝ] U :=
  (endpointExtension S A c hc hA L).adjoint.comp
    (A.comp (endpointExtension S A c hc hA L))

/-- The endpoint operator represents the `A`-form on endpoint extensions. -/
theorem endpointOperator_inner (L : U →L[ℝ] E) (x y : U) :
    ⟪endpointOperator S A c hc hA L x, y⟫_ℝ =
      ⟪A (endpointExtension S A c hc hA L x), endpointExtension S A c hc hA L y⟫_ℝ := by
  simp only [endpointOperator, comp_apply, adjoint_inner_left]

/-- For symmetric `A`, the endpoint operator is positive. -/
theorem endpointOperator_positive (hAs : A.IsSymmetric) (L : U →L[ℝ] E) :
    (endpointOperator S A c hc hA L).IsPositive := by
  have hp : A.IsPositive := (ContinuousLinearMap.isPositive_iff A).2
    ⟨hAs, fun x ↦ (mul_nonneg hc.le (sq_nonneg ‖x‖)).trans (hA x)⟩
  exact hp.adjoint_conj (endpointExtension S A c hc hA L)

/-- The endpoint quadratic form is at most the energy of the trial lift. -/
private theorem endpointOperator_trial_bound (hAs : A.IsSymmetric) (L : U →L[ℝ] E) (x : U) :
    ⟪endpointOperator S A c hc hA L x, x⟫_ℝ ≤ ⟪A (L x), L x⟫_ℝ := by
  rw [endpointOperator_inner]
  exact stationaryPart_minimizes S A c hc hA hAs (L x)

omit [CompleteSpace E] in
/-- A positive operator with `⟪Bx, x⟫ ≤ C‖x‖²` has norm at most `C`. -/
private theorem positive_norm_le_of_quadratic (B : E →L[ℝ] E) (hB : B.IsPositive)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ⟪B x, x⟫_ℝ ≤ C * ‖x‖ ^ 2) : ‖B‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hC
  intro x y hx hy
  have hx' : ⟪B x, x⟫_ℝ ≤ C := by simpa only [hx, one_pow, mul_one] using hb x
  have hy' : ⟪B y, y⟫_ℝ ≤ C := by simpa only [hy, one_pow, mul_one] using hb y
  have hcross := Euler.DNSelection.positive_cross_sq_le B hB x y
  have hprod := mul_le_mul hx' hy' (hB.inner_nonneg_left y) hC
  have hs : |⟪B x, y⟫_ℝ| ^ 2 ≤ C ^ 2 := by cas
  have habs := (sq_le_sq₀ (abs_nonneg _) hC).1 hs
  exact (le_abs_self _).trans habs

/-- If the trial lift has energy at most `C‖x‖²`, the endpoint operator has norm at most `C`. -/
theorem endpointOperator_norm_le (hAs : A.IsSymmetric) (L : U →L[ℝ] E)
    (C : ℝ) (hC : 0 ≤ C) (hL : ∀ x, ⟪A (L x), L x⟫_ℝ ≤ C * ‖x‖ ^ 2) :
    ‖endpointOperator S A c hc hA L‖ ≤ C := by
  apply positive_norm_le_of_quadratic _ (endpointOperator_positive S A c hc hA hAs L) C hC
  intro x
  exact (endpointOperator_trial_bound S A c hc hA hAs L x).trans (hL x)

end Euler.DirichletEndpointReduction
