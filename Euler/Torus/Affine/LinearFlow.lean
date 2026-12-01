/-
Copyright 2026 Anthropic, PBC
SPDX-License-Identifier: Apache-2.0

Adapted from `CCPoint/Framework/ODE/LinearODE.lean` in
`sources/ccpoint-lean`.

Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LinearFlow.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.ODE.ExistUnique

/-!
# Linear ordinary differential equations on an interval: uniqueness and its consequences

Two solutions of a linear equation `x' = A(t) x`, with `A` a continuous family of bounded operators
on an interval of times, are equal on the interval if they are equal at one time of it. This is
`TorusEuler.linearODE_unique_of_mem`, and `TorusEuler.linearODE_ne_zero_of_mem` deduces that a
solution that is nonzero at one time is nonzero at all times.
`TorusEuler.linearODE_fundamental_comp_inv` gives `Φ(t) Ψ(t) = id` when `Φ' = A Φ`, `Ψ' = -Ψ A` and
`Φ(t₀) = Ψ(t₀) = id` for one `t₀`. Eighteen other modules use the uniqueness, among them
`Euler.Torus.Affine.Propagation`.

## Motivation

Which facts about a linear equation `x' = A(t) x` does the proof use on a closed time interval,
its end points included? Lemma 2.1 of the paper (Subsection 2.1) asserts that the wave vector
and the amplitude of a wave stay nonzero, because both solve linear equations with an invertible
fundamental matrix, and Subsection 5.1 says the same of the seed of a wave. The same uniqueness
identifies the Jacobian of a flow with a propagator in the proof of Proposition 5.1, and it
underlies the comparison with the reference solution in Subsection 2.2. This module proves
uniqueness, the persistence of nonzero solutions, and one inverse identity for fundamental
solutions. Derivatives are taken within the interval, so all statements hold on closed
intervals.

## The idea

On a compact subinterval the continuous coefficient `A` is bounded, so the right side is
Lipschitz in `x`, and the uniqueness theorem for ordinary differential equations applies to
both sides of the time at which two solutions agree. The zero function is a solution, so a
solution that vanishes at one time vanishes at all times: a solution that is nonzero once is
nonzero always. If `Φ' = A Φ` and `Ψ' = -Ψ A` with `Φ(t₀) = Ψ(t₀) = id`, then `Φ Ψ` solves the
linear equation `Y' = A Y - Y A` in the space of operators, and so does the constant `id`, so
`Φ Ψ = id`.

## Main results

* **lemma** `TorusEuler.linearODE_unique_of_mem`: let `J` be an interval of times, `A` a
  continuous family of bounded operators of a real normed space on `J`, and `x`, `y` two
  solutions of `x' = A(t) x` on `J`. If `x(t₀) = y(t₀)` for one `t₀ ∈ J`, then `x = y` on `J`.
* **lemma** `TorusEuler.linearODE_ne_zero_of_mem`: under the same hypotheses on `J` and `A`, a
  solution with `x(t₀) ≠ 0` for one `t₀ ∈ J` satisfies `x(t) ≠ 0` for all `t ∈ J`.
* **lemma** `TorusEuler.linearODE_fundamental_comp_inv`: if `Φ' = A Φ` and `Ψ' = -Ψ A` on `J` and
  `Φ(t₀) = Ψ(t₀) = id`, then `Φ(t) Ψ(t) = id` for all `t ∈ J`.

## Relations

Uniqueness is Mathlib's `ODE_solution_unique_of_mem_Icc_right` and its mirror image to the left.
The statements are used in most folders. Examples: `TorusEuler.affineWave_propagation`
(`Euler.Torus.Affine.Propagation`) for the wave vector and the amplitude,
`TorusEuler.det_flow_eq_one` (`Euler.Torus.Flow.Determinant`) for the determinant of a flow,
`TorusEuler.IsLabelFlowOn.norm_forcedVariation_le` (`Euler.Torus.Flow.HigherFlowBounds`) for the
propagator of the variational equation, `Euler.Torus.Amplification.ReferenceComparison` for the
inverse of a fundamental solution, and `Euler.Torus.Hierarchy.OscillatoryHierarchySolve` for the
transverse equation. Declarations of this module are adapted from an earlier Lean development,
which the header comment of the file names.

## What stays open

Existence of solutions is proved in `Euler.Torus.Affine.LinearFlowExistence`. No bound for the
size of a solution is stated here. Only the identity `Φ Ψ = id` is stated, not `Ψ Φ = id`.
-/

@[expose] public section

open Set
open scoped NNReal

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two solutions of a continuous linear ODE on an interval agree everywhere
if they agree at any time in the interval. Precisely, let `J` be an interval of times, let `A`
be a continuous family of bounded operators of a real normed space on `J`, and let `x` and `y`
have the derivatives `A t (x t)` and `A t (y t)` within `J` at every `t ∈ J`. If `x t₀ = y t₀`
for one `t₀ ∈ J`, then `x` and `y` agree on `J`. Most statements of the library that identify
two solutions of a linear equation use this, for example the determinant of a flow and the
persistence of `k · a = 0`. On the compact interval between `t₀` and `t` the operators are
bounded, so Mathlib's uniqueness theorem applies, to the right or to the left of `t₀`. -/
theorem linearODE_unique_of_mem {A : ℝ → E →L[ℝ] E} {J : Set ℝ}
    (hJ : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hA : ContinuousOn A J)
    {x y : ℝ → E} (hx : ∀ t ∈ J, HasDerivWithinAt x (A t (x t)) J t)
    (hy : ∀ t ∈ J, HasDerivWithinAt y (A t (y t)) J t) (h₀ : x t₀ = y t₀) :
    EqOn x y J := by
  intro t ht
  have hsub : uIcc t₀ t ⊆ J := hJ.uIcc_subset ht₀ ht
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hA.mono hsub)
  let K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hLip : ∀ r ∈ uIcc t₀ t, LipschitzOnWith K (A r) univ := by
    intro r hr
    refine (LipschitzWith.of_dist_le_mul fun p q => ?_).lipschitzOnWith
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((A r).le_opNorm (p - q)).trans
      (mul_le_mul_of_nonneg_right ((hC r hr).trans (le_max_left _ _)) (norm_nonneg _))
  rcases le_total t₀ t with hle | hle
  · rw [uIcc_of_le hle] at hsub hLip
    exact ODE_solution_unique_of_mem_Icc_right (v := fun r z => A r z)
      (fun r hr => hLip r (Ico_subset_Icc_self hr))
      (fun r hr => ((hx r (hsub hr)).mono hsub).continuousWithinAt)
      (fun r hr => ((hx r (hsub (Ico_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr))
      (fun _ _ => mem_univ _)
      (fun r hr => ((hy r (hsub hr)).mono hsub).continuousWithinAt)
      (fun r hr => ((hy r (hsub (Ico_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hr))
      (fun _ _ => mem_univ _) h₀ ⟨hle, le_rfl⟩
  · rw [uIcc_of_ge hle] at hsub hLip
    exact ODE_solution_unique_of_mem_Icc_left (v := fun r z => A r z)
      (fun r hr => hLip r (Ioc_subset_Icc_self hr))
      (fun r hr => ((hx r (hsub hr)).mono hsub).continuousWithinAt)
      (fun r hr => ((hx r (hsub (Ioc_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hr))
      (fun _ _ => mem_univ _)
      (fun r hr => ((hy r (hsub hr)).mono hsub).continuousWithinAt)
      (fun r hr => ((hy r (hsub (Ioc_subset_Icc_self hr))).mono hsub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem hr))
      (fun _ _ => mem_univ _) h₀ ⟨le_rfl, hle⟩

/-- A solution of a homogeneous linear ODE that is nonzero at one time is
nonzero throughout its interval of definition. Precisely, under the hypotheses of
`linearODE_unique_of_mem` on `J` and `A`, if `x` solves `x' = A t (x t)` within `J` and
`x t₀ ≠ 0` for one `t₀ ∈ J`, then `x t ≠ 0` for all `t ∈ J`. This is the argument of Lemma 2.1
of the paper that the wave vector and the amplitude of a wave do not vanish, and
`affineWave_propagation` uses it for both. If `x` vanished at some time, it would agree there
with the zero solution, hence everywhere. -/
theorem linearODE_ne_zero_of_mem {A : ℝ → E →L[ℝ] E} {J : Set ℝ}
    (hJ : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hA : ContinuousOn A J)
    {x : ℝ → E} (hx : ∀ t ∈ J, HasDerivWithinAt x (A t (x t)) J t)
    (h₀ : x t₀ ≠ 0) : ∀ t ∈ J, x t ≠ 0 := by
  intro t ht hxt
  have hzero : ∀ r ∈ J, HasDerivWithinAt (fun _ => (0 : E)) (A r 0) J r := by
    intro r _
    simpa only [map_zero] using hasDerivWithinAt_const r J (0 : E)
  exact h₀ (linearODE_unique_of_mem hJ ht hA hx hzero hxt ht₀)

/-- A normalized fundamental solution is a left inverse of a normalized
solution of the inverse equation at every time in the interval. Precisely, under the hypotheses
of `linearODE_unique_of_mem` on `J` and `A`, let `Φ` and `Ψ` be paths of bounded operators with
`Φ' = A t ∘ Φ t` and `Ψ' = -(Ψ t ∘ A t)` within `J`, and with `Φ t₀ = Ψ t₀ = id` for one
`t₀ ∈ J`. Then `Φ t ∘ Ψ t = id` for all `t ∈ J`. `Euler.Torus.Amplification.ReferenceComparison`
uses it to write the solution of a forced linear equation by variation of constants. The
product `Φ ∘ Ψ` and the constant `id` both solve the linear equation `Y' = A Y - Y A` in the
space of operators, and they agree at `t₀`. -/
theorem linearODE_fundamental_comp_inv {A : ℝ → E →L[ℝ] E} {J : Set ℝ}
    (hJ : J.OrdConnected) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hA : ContinuousOn A J)
    {Φ Ψ : ℝ → E →L[ℝ] E}
    (hΦ : ∀ t ∈ J, HasDerivWithinAt Φ ((A t).comp (Φ t)) J t)
    (hΨ : ∀ t ∈ J, HasDerivWithinAt Ψ (-((Ψ t).comp (A t))) J t)
    (hΦ₀ : Φ t₀ = ContinuousLinearMap.id ℝ E) (hΨ₀ : Ψ t₀ = ContinuousLinearMap.id ℝ E) :
    ∀ t ∈ J, (Φ t).comp (Ψ t) = ContinuousLinearMap.id ℝ E := by
  let M (t : ℝ) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.compL ℝ E E E (A t) - (ContinuousLinearMap.compL ℝ E E E).flip (A t)
  have hM_apply (t : ℝ) (B : E →L[ℝ] E) : M t B = (A t).comp B - B.comp (A t) := by
    simp only [M, sub_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
  have hM : ContinuousOn M J :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA).sub
      ((ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp_continuousOn hA)
  have hd : ∀ t ∈ J, HasDerivWithinAt (fun r => (Φ r).comp (Ψ r)) (M t ((Φ t).comp (Ψ t))) J t := by
    intro t ht
    refine ((hΦ t ht).clm_comp (hΨ t ht)).congr_deriv ?_
    rw [hM_apply, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc, sub_eq_add_neg]
  have hId : ∀ t ∈ J, HasDerivWithinAt (fun _ => ContinuousLinearMap.id ℝ E)
      (M t (ContinuousLinearMap.id ℝ E)) J t := by
    intro t _
    simpa [hM_apply] using hasDerivWithinAt_const t J (ContinuousLinearMap.id ℝ E)
  exact linearODE_unique_of_mem hJ ht₀ hM hd hId (by simp [hΦ₀, hΨ₀])

end TorusEuler
