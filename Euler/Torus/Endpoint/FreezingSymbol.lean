/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FreezingSymbol.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# The frozen symbol `r B r + I - r` and its inverse

Let `r` be an orthogonal projection of a real Hilbert space and `B` an operator with
`μ ‖v‖² ≤ ⟨B v, v⟩` on the range of `r`, `μ > 0`. Then `r B r + 1 - r` is invertible, and by
`TorusEuler.norm_frozenSymbol_inverse_le` its inverse has norm at most `1 / min(1, μ)`. The proof is
the coercivity `TorusEuler.frozenSymbol_coercive` on the whole space and the theorem of Lax and
Milgram. `Euler.Torus.Endpoint.FreezingOperatorBounds` and
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` use the bound for the symbols of the frozen
multipliers.

## Motivation

In the proof of Lemma A.2 of the paper (Appendix A) the coefficient is frozen at a label, and the
equation `R (B₀ v) = f` on projected fields becomes diagonal in the spatial Fourier modes. At the
frequency `n` the projection acts by its symbol `r(n)`, and the paper extends the frozen operator
to the whole value space `H` by `A₀(n) = r(n) B₀ r(n) + I - r(n)`. Is `A₀(n)` invertible, and how
large is its inverse? The paper answers with the bound `‖A₀(n)⁻¹‖ ≤ 1 / min(1, μ)`. This module
proves it for an orthogonal projection `r` of a real Hilbert space and an operator `B` that is
coercive on the range of `r`. Lemma A.2 gives Theorem A.1 and through it Theorem 4.2.

## The idea

Split a vector as `v = r v + (v - r v)`. The two parts are orthogonal, the operator
`r B r + I - r` maps the first to `r B r v` and leaves the second unchanged, and so
`⟨A₀ v, v⟩ = ⟨B r v, r v⟩ + ‖v - r v‖²`. If `⟨B w, w⟩ ≥ μ ‖w‖²` on the range of `r`, this is at
least `μ ‖r v‖² + ‖v - r v‖² ≥ min(1, μ) ‖v‖²`. A coercive operator on a Hilbert space is
invertible by the theorem of Lax and Milgram, and coercivity bounds the inverse by
`1 / min(1, μ)`. The operator `B` need not be symmetric, and nothing is asked of `B` outside the
range of `r`.

## Main results

* **definition** `TorusEuler.frozenSymbol`: the operator `r B r + (1 - r)` for two bounded
  operators `r`, `B` on a real inner product space.
* **lemma** `TorusEuler.frozenSymbol_coercive`: if `r` is an orthogonal projection and
  `μ ‖v‖² ≤ ⟨B v, v⟩` for all `v` with `r v = v`, then
  `min(1, μ) ‖v‖² ≤ ⟨(r B r + 1 - r) v, v⟩` for all `v`.
* **lemma** `TorusEuler.frozenSymbol_isUnit`: under the same hypotheses, on a Hilbert space and
  with `μ > 0`, the frozen symbol is invertible.
* **lemma** `TorusEuler.norm_frozenSymbol_inverse_le`: its inverse has norm at most
  `1 / min(1, μ)`.

## Relations

The module uses only Mathlib; the inversion is Mathlib's form of the theorem of Lax and Milgram
for coercive bilinear forms. `Euler.Torus.Endpoint.FreezingOperatorBounds` bounds the
derivatives of the inverse when `r` depends on a parameter.
`Euler.Torus.Endpoint.Complexification` extends the frozen symbol to complex coefficients, and
`Euler.Torus.Endpoint.FreezingConcreteMultipliers` and
`Euler.Torus.Endpoint.FreezingConcreteSolvability` use the invertibility and the bound for the
symbols of the frozen multipliers, with `r` the symbol of a Leray projection at a frequency.

## What stays open

The statements are about one projection and one operator: one Fourier mode and one frozen label.
The coercivity of `B` on the range of `r` is the hypothesis; for the path operator `K - ∫ Ω` it
comes from the coercivity of the endpoint energy (`Euler.Torus.Endpoint.MixedConcreteOperator`).
The paper states the coercivity of `A₀(n)` for complex vectors, by applying the real inequality
to real and imaginary parts; here the symbol is real and the complex extension is made
separately.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The frozen mode operator acts by compression on the projected space and by the identity
on its orthogonal complement: for bounded operators `r` and `B` it is `r B r + (1 - r)`. With `r`
the symbol of the projection at a frequency and `B` the coefficient frozen at a label, it is the
operator `A₀(n)` of the proof of Lemma A.2, whose inverse is the symbol of the frozen
multiplier. -/
def frozenSymbol (r B : E →L[ℝ] E) : E →L[ℝ] E := r * B * r + (1 - r)

/-- The frozen symbol sends `v` to `r (B (r v))` plus the part `v - r v` of `v` that `r`
removes. -/
theorem frozenSymbol_apply (r B : E →L[ℝ] E) (v : E) :
    frozenSymbol r B v = r (B (r v)) + (v - r v) := rfl

private theorem projection_apply_fixed {r : E →L[ℝ] E}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection) (v : E) : r (r v) = r v :=
  DFunLike.congr_fun hr.isIdempotentElem v

private theorem inner_projection_complement {r : E →L[ℝ] E}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection) (v : E) :
    ⟪r v, v - r v⟫_ℝ = 0 := by
  rw [hr.isSymmetric.apply_clm v, map_sub, projection_apply_fixed hr, sub_self, inner_zero_right]

/-- The quadratic form splits over the projection and its orthogonal complement. -/
theorem inner_frozenSymbol_eq {r B : E →L[ℝ] E}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection) (v : E) :
    ⟪frozenSymbol r B v, v⟫_ℝ = ⟪B (r v), r v⟫_ℝ + ‖v - r v‖ ^ 2 := by
  have horth := inner_projection_complement hr v
  have hsum : r v + (v - r v) = v := add_sub_cancel _ _
  have hcompl : ⟪v - r v, v⟫_ℝ = ‖v - r v‖ ^ 2 := calc
    ⟪v - r v, v⟫_ℝ = ⟪v - r v, r v + (v - r v)⟫_ℝ :=
      congrArg (fun w : E => ⟪v - r v, w⟫_ℝ) hsum.symm
    _ = _ := by
      rw [inner_add_right, real_inner_comm (r v) (v - r v), horth, zero_add,
        real_inner_self_eq_norm_sq]
  rw [frozenSymbol_apply, inner_add_left, hr.isSymmetric.apply_clm (B (r v)), hcompl]

/-- Coercivity of `B` on the projected subspace suffices for the frozen mode bound on the full
space: if `r` is an orthogonal projection of a real inner product space and
`μ ‖v‖² ≤ ⟪B v, v⟫` for every `v` with `r v = v`, then
`min(1, μ) ‖v‖² ≤ ⟪frozenSymbol r B v, v⟫` for every `v`. No sign is asked of `μ` here. This is
the coercivity of `A₀(n)` in the proof of Lemma A.2, from which invertibility and the bound for
the inverse follow. The proof splits `v` into `r v` and `v - r v`, which are orthogonal, and
uses `inner_frozenSymbol_eq`. -/
theorem frozenSymbol_coercive {r B : E →L[ℝ] E} {μ : ℝ}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection)
    (hB : ∀ v, r v = v → μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) (v : E) :
    min 1 μ * ‖v‖ ^ 2 ≤ ⟪frozenSymbol r B v, v⟫_ℝ := by
  have hnorm : ‖r v‖ ^ 2 + ‖v - r v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [pow_two]
    rw [← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (r v) (v - r v)
      (inner_projection_complement hr v), add_sub_cancel]
  calc
    min 1 μ * ‖v‖ ^ 2 = min 1 μ * ‖r v‖ ^ 2 + min 1 μ * ‖v - r v‖ ^ 2 := by
      rw [← mul_add, hnorm]
    _ ≤ μ * ‖r v‖ ^ 2 + 1 * ‖v - r v‖ ^ 2 := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    _ ≤ _ := by
      rw [inner_frozenSymbol_eq hr, one_mul]
      exact add_le_add (hB (r v) (projection_apply_fixed hr v)) le_rfl

/-- Under the coercivity of `B` on the range of the orthogonal projection `r`, the frozen symbol
is bounded from below: `min(1, μ) ‖v‖ ≤ ‖frozenSymbol r B v‖` for every `v`. -/
theorem norm_frozenSymbol_lower_bound {r B : E →L[ℝ] E} {μ : ℝ}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection)
    (hB : ∀ v, r v = v → μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) (v : E) :
    min 1 μ * ‖v‖ ≤ ‖frozenSymbol r B v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp
  rw [mul_assoc, ← pow_two]
  exact (frozenSymbol_coercive hr hB v).trans (real_inner_le_norm _ _)

private theorem frozenSymbol_isCoercive {r B : E →L[ℝ] E} {μ : ℝ}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection) (hμ : 0 < μ)
    (hB : ∀ v, r v = v → μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) :
    IsCoercive ((innerSL ℝ).comp (frozenSymbol r B)) := by
  refine ⟨min 1 μ, lt_min zero_lt_one hμ, fun v => ?_⟩
  change min 1 μ * ‖v‖ * ‖v‖ ≤ ⟪frozenSymbol r B v, v⟫_ℝ
  rw [mul_assoc, ← pow_two]
  exact frozenSymbol_coercive hr hB v

variable [CompleteSpace E]

/-- The frozen mode operator is invertible by Lax–Milgram. Precisely: on a real Hilbert space,
if `r` is an orthogonal projection and `μ ‖v‖² ≤ ⟪B v, v⟫` for every `v` with `r v = v`, where
`μ > 0`, then `frozenSymbol r B` is invertible. So the symbol of the frozen multiplier is defined
at every frequency (`Euler.Torus.Endpoint.FreezingConcreteMultipliers`). The proof applies the
theorem to the bilinear form `(v, w) ↦ ⟪frozenSymbol r B v, w⟫`, which is coercive by
`frozenSymbol_coercive`. -/
theorem frozenSymbol_isUnit {r B : E →L[ℝ] E} {μ : ℝ}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection) (hμ : 0 < μ)
    (hB : ∀ v, r v = v → μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) : IsUnit (frozenSymbol r B) := by
  let h := frozenSymbol_isCoercive hr hμ hB
  refine ⟨h.continuousLinearEquivOfBilin.toUnit, ?_⟩
  ext v
  apply ext_inner_right ℝ
  intro w
  exact h.continuousLinearEquivOfBilin_apply v w

/-- The inverse on the full space has the uniform mode bound used in Appendix A: on a real
Hilbert space, if `r` is an orthogonal projection and `μ ‖v‖² ≤ ⟪B v, v⟫` for every `v` with
`r v = v`, where `μ > 0`, then the inverse of `frozenSymbol r B` has norm at most
`1 / min(1, μ)`. This is the bound `‖A₀(n)⁻¹‖ ≤ min(1, μ)⁻¹` of the paper; it is the factor `K`
in the derivative bounds of `Euler.Torus.Endpoint.FreezingOperatorBounds` and the bound of the
frozen multiplier at the zero frequency. The proof applies the lower bound
`norm_frozenSymbol_lower_bound` to the image of a vector under the inverse. -/
theorem norm_frozenSymbol_inverse_le {r B : E →L[ℝ] E} {μ : ℝ}
    (hr : (r : E →ₗ[ℝ] E).IsSymmetricProjection) (hμ : 0 < μ)
    (hB : ∀ v, r v = v → μ * ‖v‖ ^ 2 ≤ ⟪B v, v⟫_ℝ) :
    ‖Ring.inverse (frozenSymbol r B)‖ ≤ (min 1 μ)⁻¹ := by
  have hpos : 0 < min 1 μ := lt_min zero_lt_one hμ
  apply opNorm_le_bound _ (inv_nonneg.mpr hpos.le)
  intro v
  have hright : frozenSymbol r B (Ring.inverse (frozenSymbol r B) v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (frozenSymbol_isUnit hr hμ hB)) v
  apply (le_inv_mul_iff₀ hpos).mpr
  simpa only [hright] using
    norm_frozenSymbol_lower_bound hr hB (Ring.inverse (frozenSymbol r B) v)

end TorusEuler
