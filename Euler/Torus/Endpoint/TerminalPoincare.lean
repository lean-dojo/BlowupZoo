/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalPoincare.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Primitive
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Poincaré inequality in time for a path that vanishes at the final time

A path `f` on `[0, T]` that vanishes at the final time is controlled by its derivative:
`‖f(t)‖² ≤ (T - t) ∫₀ᵀ ‖f'‖²` at every time `t`. `TorusEuler.terminal_poincare_integral` integrates
this to `∫₀ᵀ ‖f‖² ≤ (T² / 2) ∫₀ᵀ ‖f'‖²`, for `T ≥ 0` and a path with values in a Banach space whose
derivative is continuous on `[0, T]`. The pointwise bound is
`TorusEuler.terminal_poincare_pointwise`. `Euler.Torus.Endpoint.Coercivity`,
`Euler.Torus.Endpoint.Norm` and `Euler.Torus.Paper.MeanStatements` use the integrated one.

## Motivation

How is a displacement that vanishes at the final time controlled by its velocity? This module
proves the two inequalities (4.5) of the paper (Section 4.1):
`|z(t)|² ≤ (T - t) ∫₀ᵀ |∂ₜz|²` and `∫₀ᵀ |z|² ≤ (T² / 2) ∫₀ᵀ |∂ₜz|²`. Applied to the displacement
`ξ = (DₐX) z`, the second one bounds `∫ H# ξ·ξ` by half of `∫ |∂ₜξ|²` when `H# ≤ Id` and `T ≤ 1`.
This is the proof of Lemma 4.1, the coercivity on which the endpoint problem rests.

## The idea

A path that vanishes at `T` is minus the integral of its derivative from `t` to `T`:
`z(t) = -∫ₜᵀ ∂ₜz`. The Cauchy-Schwarz inequality on `(t, T)` gives
`|z(t)|² ≤ (T - t) ∫ₜᵀ |∂ₜz|²`, and the integral over `(t, T)` is at most the integral over
`(0, T)`. Integrating in `t` over `(0, T)` gives the factor `∫₀ᵀ (T - t) dt = T² / 2`. Of the
two end conditions only the one at `T` is used.

## Main results

* **lemma** `TorusEuler.terminal_poincare_pointwise`: let `T ≥ 0` and let `f` be a path with
  values in a Banach space that has on `[0, T]` a derivative `f'` continuous on `[0, T]`, with
  `f T = 0`. Then `‖f t‖² ≤ (T - t) * ∫₀ᵀ ‖f'‖²` for every `t` in `[0, T]`.
* **lemma** `TorusEuler.terminal_poincare_integral`: under the same hypotheses,
  `∫₀ᵀ ‖f‖² ≤ (T² / 2) * ∫₀ᵀ ‖f'‖²`.

## Relations

The Cauchy-Schwarz inequality for an interval integral is
`TorusEuler.norm_sq_intervalIntegral_le_of_memLp` (`Euler.Torus.Endpoint.Primitive`). The second
lemma is a corollary of the first. It is used by
`TorusEuler.endpointDisplacementEnergy_coercive` (`Euler.Torus.Endpoint.Coercivity`), which is
the inequality of Lemma 4.1 for paths with a continuous derivative, by
`TorusEuler.integral_endpointVelocity_norm_sq_le` (`Euler.Torus.Endpoint.Norm`) for the
estimate (4.6), and by `TorusEuler.paper_mean_hardy` (`Euler.Torus.Paper.MeanStatements`). For
velocities that are only square integrable the corresponding bound is
`TorusEuler.norm_sq_endpointPrimitive_increment_le` (`Euler.Torus.Endpoint.Primitive`).

## What stays open

The path has a continuous derivative on the closed interval. The paper states (4.5) for paths
in the Sobolev space with zero values at both ends; that generality is reached by density in
`Euler.Torus.Endpoint.L2Coercivity`. The constant `T² / 2` is the one of the paper; it is not
the sharp constant of the Poincaré inequality.
-/

@[expose] public section

open MeasureTheory Set

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The squared pointwise bound of (4.5) for a continuously differentiable path
vanishing at the terminal time.

Let `T ≥ 0` and let `f` be a path with values in a Banach space such that `f T = 0` and `f` has
at every `t` of `[0, T]` the derivative `f' t` within `[0, T]`, with `f'` continuous on
`[0, T]`. Then `‖f t‖² ≤ (T - t) * ∫₀ᵀ ‖f'‖²` for every `t` in `[0, T]`. This is the first
inequality of (4.5) of the paper; no condition at time zero is used. The integrated inequality
follows from it. The proof writes `f t = -∫ₜᵀ f'` and applies the Cauchy-Schwarz inequality on
`(t, T)`. -/
theorem terminal_poincare_pointwise {T : ℝ} {f f' : ℝ → E} (hT : 0 ≤ T)
    (hterminal : f T = 0) (hderiv_cont : ContinuousOn f' (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ^ 2 ≤ (T - t) * ∫ s in (0 : ℝ)..T, ‖f' s‖ ^ 2 := by
  have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    fun s hs => (hderiv s hs).continuousWithinAt
  have hFTC : (∫ s in t..T, f' s) = f T - f t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 (hf_cont.mono hsub)
    · intro s hs
      exact (hderiv s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2)
    · exact (hderiv_cont.mono hsub).intervalIntegrable_of_Icc ht.2
  -- `f'` is square integrable on `(t, T]`, being continuous on `[t, T]`
  have hmem : MemLp f' 2 (volume.restrict (Ioc t T)) :=
    (memLp_two_iff_integrable_sq_norm
      (((hderiv_cont.mono hsub).aestronglyMeasurable_of_isCompact isCompact_Icc
        measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))).2
      (((hderiv_cont.mono hsub).norm.pow 2).intervalIntegrable_of_Icc ht.2).1
  calc
    ‖f t‖ ^ 2 = ‖∫ s in t..T, f' s‖ ^ 2 := by rw [hFTC, hterminal, zero_sub, norm_neg]
    _ ≤ (T - t) * ∫ s in t..T, ‖f' s‖ ^ 2 := norm_sq_intervalIntegral_le_of_memLp ht.2 hmem
    _ ≤ (T - t) * ∫ s in (0 : ℝ)..T, ‖f' s‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
        ht.1 ht.2 le_rfl (ae_of_all _ fun s => sq_nonneg ‖f' s‖)
        ((hderiv_cont.norm.pow 2).intervalIntegrable_of_Icc hT)) (sub_nonneg.mpr ht.2)

/-- The squared time-integrated bound of (4.5) with coefficient `T ^ 2 / 2`.

Let `T ≥ 0` and let `f` be a path with values in a Banach space such that `f T = 0` and `f` has
on `[0, T]` the derivative `f'`, continuous on `[0, T]`. Then
`∫₀ᵀ ‖f‖² ≤ (T² / 2) * ∫₀ᵀ ‖f'‖²`. This is the second inequality of (4.5) of the paper. For
`T ≤ 1` and `H# ≤ Id` it gives `∫ H# ξ·ξ ≤ (1/2) ∫ |∂ₜξ|²`, which is Lemma 4.1;
`endpointDisplacementEnergy_coercive` uses it in this way. The proof integrates the pointwise
bound `terminal_poincare_pointwise` over `(0, T)`, where `∫₀ᵀ (T - t) dt = T² / 2`. -/
theorem terminal_poincare_integral {T : ℝ} {f f' : ℝ → E} (hT : 0 ≤ T)
    (hterminal : f T = 0) (hderiv_cont : ContinuousOn f' (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) :
    (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ≤
      (T ^ 2 / 2) * ∫ s in (0 : ℝ)..T, ‖f' s‖ ^ 2 := by
  let energy := ∫ s in (0 : ℝ)..T, ‖f' s‖ ^ 2
  have hf_cont : ContinuousOn f (Icc 0 T) :=
    fun s hs => (hderiv s hs).continuousWithinAt
  have hbound_cont : Continuous (fun t => (T - t) * energy) :=
    (continuous_const.sub continuous_id).mul continuous_const
  calc
    (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ≤ ∫ t in (0 : ℝ)..T, (T - t) * energy :=
      intervalIntegral.integral_mono_on hT ((hf_cont.norm.pow 2).intervalIntegrable_of_Icc hT)
        (hbound_cont.intervalIntegrable 0 T)
        (fun t ht => terminal_poincare_pointwise hT hterminal hderiv_cont hderiv ht)
    _ = (T ^ 2 / 2) * energy := by
      rw [intervalIntegral.integral_mul_const,
        intervalIntegral.integral_sub (g := fun x : ℝ => x)
          (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const, integral_id]
      simp only [sub_zero, smul_eq_mul, zero_pow (by decide : 2 ≠ 0)]
      ring

end TorusEuler
