/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Estimates for quadratic moment repair

Lemma A.2 of the paper solves `B c + A (c, c) = d` for a small correction `c`, with coefficients
depending on parameters. The quadratic term satisfies the bilinear estimates used in the
contraction, and on a compact parameter set `‖B⁻¹‖` and `‖A‖` are uniformly bounded when `B` is
invertible and both coefficients are continuous.

## Main results

* `quadratic_norm_le`, `quadratic_sub_le`: the bilinear estimates.
* `compact_inverse_quadratic_bounds`: uniform bounds on a compact parameter set.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma A.2: the bounds `β₀`, `κ₀` and the bilinear estimates of the contraction.
-/

public section

noncomputable section

open Set Function Filter
open scoped Topology ContDiff

namespace NavierStokes.SmoothMomentRepair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic growth constant is the norm of the bilinear coefficient. -/
theorem quadratic_norm_le (A : E →L[ℝ] E →L[ℝ] E) (c : E) :
    ‖A c c‖ ≤ ‖A‖ * ‖c‖ ^ 2 :=
  (A.le_opNorm₂ c c).trans_eq (by ring)

/-- The two-point quadratic estimate follows from bilinearity. -/
theorem quadratic_sub_le (A : E →L[ℝ] E →L[ℝ] E) (c e : E) :
    ‖A c c - A e e‖ ≤ ‖A‖ * (‖c‖ + ‖e‖) * ‖c - e‖ := by
  have hid : A c c - A e e = A (c - e) c + A e (c - e) := by norm_num
  rw [hid]
  calc
    _ ≤ ‖A (c - e) c‖ + ‖A e (c - e)‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖c - e‖ * ‖c‖ + ‖A‖ * ‖e‖ * ‖c - e‖ :=
      add_le_add (A.le_opNorm₂ (c - e) c) (A.le_opNorm₂ e (c - e))
    _ = _ := by ring

/-- Compactness supplies uniform bounds on the inverse linear part and
the quadratic coefficient; these bounds are not additional hypotheses. -/
theorem compact_inverse_quadratic_bounds [CompleteSpace E]
    {P : Type*} [TopologicalSpace P] (S : Set P) (hS : IsCompact S)
    (B : P → E →L[ℝ] E) (A : P → E →L[ℝ] E →L[ℝ] E)
    (hB : ContinuousOn B S) (hA : ContinuousOn A S)
    (hinv : ∀ p ∈ S, (B p).IsInvertible) :
    ∃ β K : ℝ, 0 < β ∧ 0 < K ∧
      ∀ p ∈ S, ‖(B p).inverse‖ ≤ β ∧ ‖A p‖ ≤ K := by
  have hcontinuous : ContinuousOn (fun p ↦ (B p).inverse) S := fun p hp ↦
    ((hinv p hp).contDiffAt_map_inverse (𝕜 := ℝ) (n := 0)).continuousAt.comp_continuousWithinAt
      (hB p hp)
  obtain ⟨β₀, hβ₀⟩ := hS.exists_bound_of_continuousOn hcontinuous
  obtain ⟨K₀, hK₀⟩ := hS.exists_bound_of_continuousOn (E := E →L[ℝ] E →L[ℝ] E) (f := A) hA
  exact ⟨max β₀ 1, max K₀ 1, by positivity, by positivity, fun p hp ↦
    ⟨(hβ₀ p hp).trans (le_max_left _ _), (hK₀ p hp).trans (le_max_left _ _)⟩⟩

end NavierStokes.SmoothMomentRepair
