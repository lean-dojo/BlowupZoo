/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalVorticityTransfer.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.PeriodicLift
public import Euler.Torus.Limit.TerminalCurlIntegral
public import Euler.Torus.Limit.TerminalIntegrals
public import Euler.Torus.Schedule.ActivationTimes

/-!
# Bounded velocity, and the terminal conclusions from the bounds on the activation intervals

A velocity that agrees before the final time `T` with a field continuous up to `T` is bounded.
`TorusEuler.terminalVelocityBound_of_extension` says: if `w` is continuous on
`[0, T] × centeredCell` and equals `u` there for `t < T`, then `torusLInf (u t) ≤ B` on `[0, T)` for
some `B`. By `TorusEuler.finiteTimeSingularity_of_quantitative_activation_bounds`, for an odd Euler
solution with such an extension and limits away from the lattice, lower bounds for `‖curl (u s) 0‖`
and for the lengths of the intervals between the activation times give
`TorusEuler.FiniteTimeSingularity`. `Euler.Torus.Limit.InductiveStages` uses the first.

## Motivation

Why does the velocity stay bounded up to the final time, although its gradient does not? And how
do the lower bounds for the vorticity on the intervals between the activation times give the
conclusions of Theorem 1.1 at the final time? The first is the first assertion of
Proposition 8.2 of the paper (Section 8.2); the second is the way Proposition 8.2 and
Corollary 8.3 are used. This module proves the bound for the velocity and states the second step
as one implication.
Questions `euler-blowup` and `euler-singular-time` of the site.

## The idea

The stages converge uniformly on the closed interval `[0, T]`, so the solution agrees before `T`
with a field that is continuous on `[0, T] × 𝕋³`. A continuous function on a compact set is
bounded. For the periodic lift it is enough to look at the cube `[-1/2, 1/2]³`.

For the vorticity at the origin, suppose that on `[t_j, t_{j+1})` it is at least
`c μ_j^(1/8) - B μ_j^(1/32) - B`, with `μ_j → ∞` and `t_j ↑ T`. For large `j` this is at least
`(c/2) μ_j^(1/8)`. Every time close to `T` lies in one of these intervals with a large index, so
the vorticity at the origin tends to infinity as `t ↑ T`: a full limit, not only a limit along a
sequence of times. The same bounds, with the clock bounds of the waves, make the vorticity
integral infinite.

## Main results

* **lemma** `TorusEuler.terminalVelocityBound_of_extension`: for all fields `u`, `w` and every
  `T`: if `w` is continuous on `[0, T] × centeredCell` and `u t x = w t x` for `t ∈ [0, T)` and
  `x` in the cell, then there is `B` with `torusLInf (u t) ≤ B` for all `t ∈ [0, T)`.
* **family** `TorusEuler.finiteTimeSingularity_of_quantitative_activation_bounds`: let `(u, p)` be a
  smooth periodic Euler solution on `[0, T)` with `u t` odd, which agrees before `T` on the cell
  with a field continuous on `[0, T] × centeredCell`, and such that `u` and `timeDerivative T u`
  have limits away from the lattice. Let `t j` be nondecreasing with `t j < T` and `t j → T`, let
  `μ j → ∞` and `L j → ∞`, and let `c, C > 0`. If for all large `j`: `0 ≤ t j`,
  `2 (L j)² ≤ r j (t (j+1) - t j)`, `r j ≤ C (μ j)^(1/8) L j`, and
  `‖curl (u s) 0‖ ≥ c (μ j)^(1/8) - B (μ j)^(1/32) - B` on `[t j, t (j+1))`, then
  `FiniteTimeSingularity` holds.

## Relations

The vorticity integral is `TorusEuler.curlIntegral_eq_top_of_activation_bounds_with_errors` and
the absorption of the errors is `TorusEuler.eventually_half_curl_power_lower_bound`
(`Euler.Torus.Limit.TerminalCurlIntegral`). The limit at `T` from bounds on the intervals is
`TorusEuler.tendsto_atTop_of_activationBounds` (`Euler.Torus.Schedule.ActivationTimes`). The last
step is `TorusEuler.finiteTimeSingularity_of_solution_and_terminal_bounds`
(`Euler.Torus.Limit.TerminalIntegrals`).

`TorusEuler.exists_theorem11Witness_of_inductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`) uses the bound for the velocity. It does not
use the second theorem: it carries out the same steps itself, because it also returns the
solution and the convergence of the stages. The second theorem states the terminal step as a
single implication.

## What stays open

The solution, its continuous extension to the final time, the limits away from the lattice and
the bounds on the activation intervals are hypotheses. They are proved in
`Euler.Torus.Limit.PeriodicEulerLimit`, `Euler.Torus.Limit.InductiveLimitAssembly`,
`Euler.Torus.Limit.OffOriginMomentumLimits`, `Euler.Torus.Limit.InductiveVorticityBounds` and
`Euler.Torus.Limit.InductiveActivationClock`. The bound `B` for the velocity is not computed.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace TorusEuler

/-- A continuous extension to the closed centered-cell time slab gives the velocity bound
in Proposition 8.2 and Theorem 1.1.

If `w` is continuous in `(t, x)` on `[0, T] × centeredCell` and `u t x = w t x` for all
`t ∈ [0, T)` and all `x` in the centered cell, then there is a real `B` such that
`torusLInf (u t) ≤ B` for every `t ∈ [0, T)`. The limit theorem applies it with `w = u`, the limit
of the stages, which is continuous up to the final time; this gives the bounded velocity of
Theorem 1.1. The proof: `w` is bounded on the compact set `[0, T] × centeredCell`. -/
theorem terminalVelocityBound_of_extension {T : ℝ} {u w : Velocity}
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ centeredCell))
    (hagree : ∀ t ∈ Ico 0 T, ∀ x ∈ centeredCell, u t x = w t x) :
    ∃ B : ℝ, ∀ t ∈ Ico 0 T, torusLInf (u t) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_centeredCell).exists_bound_of_continuousOn hw
  refine ⟨B, fun t ht => eLpNormEssSup_le_of_ae_bound ?_⟩
  filter_upwards [ae_restrict_mem isCompact_centeredCell.measurableSet] with x hx
  rw [hagree t ht x hx]
  exact hB (t, x) ⟨Ico_subset_Icc_self ht, hx⟩

/-- Assemble the terminal conclusions directly from the quantitative activation estimates.
The constructed solution, the off-origin limits and the activation bounds are inputs.

The hypotheses: `(u, p)` is a smooth periodic Euler solution on `[0, T)` with `u s` odd for
`s ∈ [0, T)`; `u` agrees on `[0, T) × centeredCell` with a field `w` that is continuous on
`[0, T] × centeredCell`; `u` and `timeDerivative T u` have limits away from the lattice at `T`;
`c > 0`, `C > 0`; the times `t j` are nondecreasing, below `T` and tend to `T`; `μ j → ∞` and
`L j → ∞`; and for all large `j`: `0 ≤ t j`, `2 * L j ^ 2 ≤ r j * (t (j + 1) - t j)`,
`r j ≤ C * μ j ^ (1/8) * L j`, and
`c * μ j ^ (1/8) - B * μ j ^ (1/32) - B ≤ ‖curl (u s) 0‖` for `s ∈ [t j, t (j + 1))`. The
conclusion is `FiniteTimeSingularity`. The proof obtains the vorticity integral from
`curlIntegral_eq_top_of_activation_bounds_with_errors`, the blowup of the vorticity at the
origin from `tendsto_atTop_of_activationBounds`, the bound for the velocity from
`terminalVelocityBound_of_extension`, and ends with
`finiteTimeSingularity_of_solution_and_terminal_bounds`. -/
theorem finiteTimeSingularity_of_quantitative_activation_bounds {T c C B : ℝ} {u w : Velocity}
    {p : Pressure} {t μ L r : ℕ → ℝ} (hu : IsEulerSolution T u p)
    (hodd : ∀ s ∈ Ico 0 T, Function.Odd (u s))
    (hw : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ centeredCell))
    (hagree : ∀ s ∈ Ico 0 T, ∀ x ∈ centeredCell, u s x = w s x) (huLimit : HasOffOriginLimits T u)
    (hdtLimit : HasOffOriginLimits T (timeDerivative T u)) (hc : 0 < c) (hC : 0 < C)
    (ht : Monotone t) (htlim : Tendsto t atTop (𝓝 T)) (htbelow : ∀ j, t j < T)
    (hμ : Tendsto μ atTop atTop) (hL : Tendsto L atTop atTop)
    (hbounds : ∀ᶠ j in atTop, 0 ≤ t j ∧
      2 * L j ^ 2 ≤ r j * (t (j + 1) - t j) ∧
      r j ≤ C * μ j ^ (1 / 8 : ℝ) * L j ∧
      ∀ s ∈ Ico (t j) (t (j + 1)), c * μ j ^ (1 / 8 : ℝ) - B * μ j ^ (1 / 32 : ℝ) - B
        ≤ ‖curl (u s) 0‖) : FiniteTimeSingularity := by
  -- the vorticity integral is infinite
  have hcurl : (∫⁻ s in Ico 0 T, torusLInf (curl (u s))) = ⊤ := by
    apply curlIntegral_eq_top_of_activation_bounds_with_errors hc hC ht hμ hL
      (fun s hs => (hu.contDiff_velocity_slice hs).of_le (by simp))
    · filter_upwards [hbounds] with j hj
      exact ⟨hj.1, (htbelow (j + 1)).le, hj.2⟩
  -- the vorticity at the origin tends to infinity as `s ↑ T`
  have hpower : Tendsto (fun j => (c / 2) * μ j ^ (1 / 8 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).comp hμ).const_mul_atTop (half_pos hc)
  have hlower : ∀ᶠ j in atTop, ∀ s ∈ Ico (t j) (t (j + 1)),
      (c / 2) * μ j ^ (1 / 8 : ℝ) ≤ ‖curl (u s) 0‖ := by
    filter_upwards [eventually_half_curl_power_lower_bound hc (B := B) hμ, hbounds]
      with j hsmall hj
    exact fun s hs => hsmall.trans (hj.2.2.2 s hs)
  have hcentral : Tendsto (fun s => ‖curl (u s) 0‖) (𝓝[Ico 0 T] T) atTop :=
    (tendsto_atTop_of_activationBounds htlim htbelow hpower hlower).mono_left
    (nhdsWithin_mono _ Ico_subset_Iio_self)
  exact finiteTimeSingularity_of_solution_and_terminal_bounds hu hodd
    (terminalVelocityBound_of_extension hw hagree) hcentral huLimit hdtLimit hcurl

end TorusEuler
