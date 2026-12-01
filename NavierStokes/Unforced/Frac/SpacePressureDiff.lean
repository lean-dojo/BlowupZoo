/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Uniqueness.FundSolDecay
public import NavierStokes.Unforced.Uniqueness.CutoffBounds
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# The pressure term of the energy identity as stress pairings

## Motivation

The energy identity for the difference of two solutions contains the pairing of the
pressure difference with the cut difference of the velocities. Bounded energy gives no
direct control of the pressure. This module rewrites the term through the velocities alone.
It serves the uniqueness of smooth solutions in the analogue with fractional dissipation on
`ℝ³` (question `unforced`).

## The idea

By the pressure identity, `∫ ∇q · ϕ = stressPairing v v (potential (div ϕ))` for every test
field `ϕ` and every forced solution of bounded energy. Take `ϕ = χ (v - u)` with the cutoff
`χ = cutoffPow r`, for which `div ϕ = cutoffSource r (v - u)`, and subtract the identities
for the two solutions. The form `stressPairing a b θ` is bilinear in `(a, b)`, so with
`w = v - u` the difference `v ⊗ v - u ⊗ u` expands into `w ⊗ w + u ⊗ w + w ⊗ u`.

## Main results

* **all** `Breakdown.forcedPressureDifference_of`: `ForcedPressureIdentityStatement` implies
  `ForcedPressureDifferenceStatement`: for two forced solutions `(u, p, F)` and `(v, q, G)`
  on `[0, T]` with bounded energy, `r > 0` and `0 < t < T`, with `w = v t - u t` and
  `θ = FundSol.potential (cutoffSource r w)`, the integral `∫ ⟨∇q - ∇p, cutoffPow r • w⟩`
  equals `stressPairing w w θ + stressPairing (u t) w θ + stressPairing w (u t) θ`.

The 12 private declarations are smoothness of time slices, the integrand of the stress
pairing and its integrability, and the expansion of the difference.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpace`. The module uses
`NavierStokes.Unforced.Uniqueness.FundSolDecay` and
`NavierStokes.Unforced.Uniqueness.CutoffBounds`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`
(`Breakdown.FracInternal.SpaceAssembly.pressureDifference`), as a hypothesis of the
uniqueness theorem.

## What stays open

Nothing beyond `Breakdown.ForcedPressureIdentityStatement`, which
`Breakdown.forcedPressureIdentity_of` proves from three further statements.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

theorem forcedPressureDifference_of (h1 : ForcedPressureIdentityStatement) :
    ForcedPressureDifferenceStatement := by
  intro T u v p q F G hu hv hEu hEv r hr t ht
  have hti : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hvc : ContDiff ℝ ∞ (v t) := ContDiffOn.contDiff_prodMk_right hv.smooth_velocity hti
  have huc : ContDiff ℝ ∞ (u t) := ContDiffOn.contDiff_prodMk_right hu.smooth_velocity hti
  have hqc : ContDiff ℝ ∞ (q t) := ContDiffOn.contDiff_prodMk_right hv.smooth_pressure hti
  have hpc : ContDiff ℝ ∞ (p t) := ContDiffOn.contDiff_prodMk_right hu.smooth_pressure hti
  have hϕ : ContDiff ℝ ∞ (fun x => cutoffPow r x • (v t x - u t x)) :=
    ((contDiff_radialCutoff hr).pow 4).smul (hvc.sub huc)
  have hϕc : HasCompactSupport (fun x => cutoffPow r x • (v t x - u t x)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * r)) fun x hx => by
      have h2 : 2 * r ≤ ‖x‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le
      simp [cutoffPow, radialCutoff_eq_zero hr h2]
  have hdiv : divergenceAt (fun x => cutoffPow r x • (v t x - u t x)) =
      cutoffSource r (v t - u t) := rfl
  have hq0 := h1 T v q G hv hEv t ht _ hϕ hϕc
  have hp0 := h1 T u p F hu hEu t ht _ hϕ hϕc
  unfold pressureDefect at hq0 hp0
  rw [sub_eq_zero, hdiv] at hq0 hp0
  have hIq := integrable_inner_gradientAt hqc hϕ.continuous hϕc
  have hIp := integrable_inner_gradientAt hpc hϕ.continuous hϕc
  have hL : (∫ x, inner ℝ (gradientAt (q t) x - gradientAt (p t) x)
        (cutoffPow r x • (v t x - u t x))) =
      (∫ x, inner ℝ (gradientAt (q t) x) (cutoffPow r x • (v t x - u t x))) -
        ∫ x, inner ℝ (gradientAt (p t) x) (cutoffPow r x • (v t x - u t x)) := by
    rw [← integral_sub hIq hIp]
    exact integral_congr_ae (ae_of_all _ fun x => inner_sub_left _ _ _)
  rw [hL, hq0, hp0]
  have hsc : ContDiff ℝ ∞ (cutoffSource r (v t - u t)) := contDiff_divergence_field hϕ
  have hscc : HasCompactSupport (cutoffSource r (v t - u t)) :=
    hasCompactSupport_divergence_field hϕc
  have hθ := FundSol.contDiff_potential hsc hscc
  obtain ⟨K, hK⟩ := FundSol.abs_secondPartial_potential_le hsc hscc
  have hm : ∀ i j, Continuous
      (FundSol.secondPartial (FundSol.potential (cutoffSource r (v t - u t))) i j) := fun i j => by
    unfold FundSol.secondPartial
    exact (hθ.continuous_iteratedFDeriv (m := 2) (by norm_cast)).eval_const _
  obtain ⟨Av, hAv⟩ := hEv
  obtain ⟨Au, hAu⟩ := hEu
  exact stressPairing_self_sub hvc.continuous huc.continuous
    (integrable_sq_of_lintegral_le hvc.continuous (hAv t hti))
    (integrable_sq_of_lintegral_le huc.continuous (hAu t hti)) hm hK

end Breakdown
