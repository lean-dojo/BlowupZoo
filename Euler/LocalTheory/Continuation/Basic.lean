/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Evolution.LocalExistence
import Euler.LocalTheory.Evolution.Concatenation
public import Euler.LocalTheory.Continuation.Lifespan

/-!
# Continuation and the gradient blowup criterion

This is the first continuation criterion of §6.3, which gives the gradient assertion
`lim sup_{t↑T*} ‖∇u(t)‖_∞ = ∞` of Theorem 1.1. The local theory of §5.1, started at the final
time and concatenated, extends every smooth Euler evolution on a closed interval `[0, T]` to a
longer interval with the same initial value. So a maximal solution with finite lifespan has no
evolution on its full lifespan. A bound `‖∇u‖_∞ ≤ K` would bound the gradient integrals by
`K T*`, and `EulerOrdinarySobolev.FiniteLifespan.endpoint_of_bounded_gradient` would give such
an evolution. Hence `‖∇u‖_∞` is unbounded near the endpoint. The `lim sup` form is
`EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup` in `Euler.Breakdown.C1Limsup`.

## Main results

* `EulerOrdinarySobolev.Evolution.exists_extension`: an evolution on `[0, T]` extends past `T`.
* `EulerOrdinarySobolev.FiniteLifespan.no_endpoint`: there is no evolution on `[0, T*]`.
* `EulerOrdinarySobolev.FiniteLifespan.gradient_unbounded_near_endpoint`: after every time
  before `T*` the gradient exceeds every bound.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.3; Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped Topology

namespace Evolution

variable {T : ℝ} {hT : 0 ≤ T} (U : Evolution T hT)

/-- Every smooth Euler evolution on `[0, T]` with `T > 0` extends to a longer interval with the
same initial value, agreeing with the original on `[0, T]`. -/
private theorem exists_extension (hTpos : 0 < T) :
    ∃ (S : ℝ) (hS : 0 < S) (hTS : T < S), ∃ V : Evolution S hS.le,
      V.velocity ⟨0, le_rfl, hS.le⟩ = U.velocity ⟨0, le_rfl, hT⟩ ∧
      ∀ t : Icc (0 : ℝ) T,
        V.velocity ⟨t, t.property.1, t.property.2.trans hTS.le⟩ = U.velocity t := by
  let A := U.velocity ⟨T, hT, le_rfl⟩
  let V := localEvolution A (U.solenoidal ⟨T, hT, le_rfl⟩)
  have hmatch : U.velocity ⟨T, hT, le_rfl⟩ = V.velocity ⟨0, le_rfl, (regularizedTime_pos A).le⟩ :=
    (localEvolution_initial A (U.solenoidal ⟨T, hT, le_rfl⟩)).symm
  have hST : T < T + regularizedTime A := lt_add_of_pos_right T (regularizedTime_pos A)
  refine ⟨T + regularizedTime A, add_pos hTpos (regularizedTime_pos A), hST,
    U.concatenate V hTpos (regularizedTime_pos A) hmatch, ?_, ?_⟩
  · exact U.concatenate_initial V hTpos (regularizedTime_pos A) hmatch
  · exact U.concatenate_left V hTpos (regularizedTime_pos A) hmatch

end Evolution

/-- If a datum has an Euler evolution on `[0, T]`, it has one on a longer interval. -/
private theorem HasEulerEvolution.extend {A : SmoothL2Field ℝ^3} {T : ℝ}
    (h : HasEulerEvolution A T) : ∃ S, T < S ∧ HasEulerEvolution A S := by
  obtain ⟨hT, U, hU⟩ := h
  obtain ⟨S, hS, hST, V, hV, _hagree⟩ := U.exists_extension hT
  exact ⟨S, hST, hS, V, hV.trans hU⟩

namespace FiniteLifespan

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- A maximal solution has no Euler evolution on its full lifespan. -/
theorem no_endpoint : ¬ HasEulerEvolution A L.duration := by
  intro h
  obtain ⟨S, hS, hE⟩ := h.extend
  exact L.maximal S hS hE

/-- The velocity gradient of a maximal solution with finite lifespan exceeds every bound `K`. -/
theorem gradient_unbounded (K : ℝ) :
    ∃ (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) (t : Icc (0 : ℝ) S) (x : ℝ^3),
      K < ‖fderiv ℝ ((L.evolution S hS hSL).velocity t).field x‖ := by
  by_contra hn
  push Not at hn
  apply L.no_endpoint
  apply L.endpoint_of_bounded_gradient ((max K 0) * L.duration)
  intro S hS hSL t
  apply ((L.evolution S hS hSL).gradientIntegral_le_const (max K 0)
    (fun r x ↦ (hn S hS hSL r x).trans (le_max_left K 0)) t).trans
  exact mul_le_mul_of_nonneg_left (t.property.2.trans hSL.le) (le_max_right K 0)

/-- The partial evolutions of a maximal solution agree at every common time. -/
private theorem evolution_agrees_at (S T : ℝ) (hS : 0 < S) (hT : 0 < T)
    (hSL : S < L.duration) (hTL : T < L.duration) (t : ℝ)
    (ht0 : 0 ≤ t) (htS : t ≤ S) (htT : t ≤ T) :
    (L.evolution S hS hSL).velocity ⟨t, ht0, htS⟩ =
      (L.evolution T hT hTL).velocity ⟨t, ht0, htT⟩ := by
  rcases le_total S T with hST | hTS
  · exact (L.evolution_agrees S T hS hT hSL hTL hST ⟨t, ht0, htS⟩).1.symm
  · exact (L.evolution_agrees T S hT hS hTL hSL hTS ⟨t, ht0, htT⟩).1

/-- The velocity gradient exceeds every bound `K` after every time `τ` before the endpoint.
This is the conclusion `lim sup_{t↑T*} ‖∇u(t)‖_∞ = ∞` of §6.3. -/
theorem gradient_unbounded_near_endpoint (τ K : ℝ) (hτ : τ < L.duration) :
    ∃ (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) (t : Icc (0 : ℝ) S) (x : ℝ^3),
      τ < t ∧ K < ‖fderiv ℝ ((L.evolution S hS hSL).velocity t).field x‖ := by
  by_contra hn
  push Not at hn
  let R := (max τ 0 + L.duration) / 2
  have hm : max τ 0 < L.duration := max_lt hτ L.duration_pos
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right τ 0, L.duration_pos]
  have hRL : R < L.duration := by dsimp [R]; linarith
  have hτR : τ < R := by dsimp [R]; linarith [le_max_left τ 0]
  let C := ‖(L.evolution R hR hRL).gradientNormPath‖
  obtain ⟨S, hS, hSL, t, x, hx⟩ := L.gradient_unbounded (max C K)
  apply (not_lt_of_ge
      (show ‖fderiv ℝ ((L.evolution S hS hSL).velocity t).field x‖ ≤ max C K from ?_)) hx
  by_cases ht : (t : ℝ) ≤ R
  · have he := L.evolution_agrees_at S R hS hR hSL hRL t t.property.1 t.property.2 ht
    rw [he]
    apply ((L.evolution R hR hRL).pointwise_gradient_le ⟨t, t.property.1, ht⟩ x).trans
    apply le_trans _ (le_max_left C K)
    exact le_trans (le_abs_self _) ((L.evolution R hR hRL).gradientNormPath.norm_coe_le_norm _)
  · exact (hn S hS hSL t x (hτR.trans (lt_of_not_ge ht))).trans (le_max_right C K)

end FiniteLifespan
end EulerOrdinarySobolev
