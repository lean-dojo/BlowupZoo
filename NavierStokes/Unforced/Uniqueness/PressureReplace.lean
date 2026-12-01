/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.PressureIdentity
public import NavierStokes.Unforced.Uniqueness.Restrict

/-!
# The pressure term of the local energy identity, written through the velocities

The local energy identity for the difference `w = v - u` of two smooth solutions of bounded energy
contains the difference of their pressures, which we rewrite with the velocities alone.
`Breakdown.integral_pressure_difference` says: with `θ = potential (cutoffSource r w)`, `∫ (∇q -
∇p)·χ⁴ w = stressPairing w w θ + stressPairing u w θ + stressPairing w u θ` at every `0 < t < T`.
`Breakdown.eq_of_isSolutionOn` in `NavierStokes.Unforced.Uniqueness.SmoothUniqueness` inserts the
formula into the derivative of the local energy.

## Motivation

The local energy identity for the difference of two smooth solutions of bounded energy
contains the difference of the two pressures, about which nothing is assumed at infinity.
Can the term be written with the velocities alone? (question `unforced`) The module proves
the formula, for the uniqueness step of the chain `space`.

## The idea

For each of the two solutions the pressure gradient tested against a compactly supported
field equals the stress pairing of the velocity with itself for the potential of the
divergence of the field. Take the field `χ⁴ w` with `w = v - u`; its divergence is the source
`cutoffSource r w`. The stress pairing is bilinear in the two fields, so with `v = u + w` the
difference of the pairings of `v` with itself and of `u` with itself is the sum of the
pairings of `w` with `w`, of `u` with `w` and of `w` with `u`.

## Main results

* **all** `Breakdown.integral_pressure_difference`: for two solutions `(u, p)` and `(v, q)` on
  `[0, T]` with bounded energy, `r > 0` and `0 < t < T`, with `w = v(t) - u(t)` and
  `θ = potential (cutoffSource r w)`,
  `∫ (∇q - ∇p)·χ⁴ w = stressPairing w w θ + stressPairing u w θ + stressPairing w u θ`.

The module has no other public declaration; eleven private lemmas give the integrability
and the bilinear expansion.

## Relations

The module uses `Breakdown.pressureDefect_eq_zero` of
`NavierStokes.Unforced.Uniqueness.PressureIdentity` and
`NavierStokes.Unforced.Uniqueness.Restrict`. `Breakdown.eq_of_isSolutionOn` of
`NavierStokes.Unforced.Uniqueness.SmoothUniqueness` inserts the formula into the derivative of
the local energy, which gives `Breakdown.differenceRHS`.

## What stays open

Nothing: the formula holds for every pair of solutions of bounded energy.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The pressure term of the local energy identity is a sum of three stress pairings of the
velocities. For two solutions `(u, p)` and `(v, q)` on `[0, T]` with bounded energy, `r > 0` and
`0 < t < T`, with `w = v(t) - u(t)` and `θ = potential (cutoffSource r w)`, `∫ (∇q - ∇p)·χ⁴ w =
stressPairing w w θ + stressPairing u w θ + stressPairing w u θ`. The proof applies
`Breakdown.pressureDefect_eq_zero` to both solutions with the test field `χ⁴ w`, whose divergence is
`cutoffSource r w`, and expands the difference of the pairings of `v` and of `u` with themselves by
bilinearity. -/
theorem integral_pressure_difference {T : ℝ} {u v : ℝ → Space → Space} {p q : ℝ → Space → ℝ}
    (hu : IsSolutionOn T u p) (hv : IsSolutionOn T v q) (hEu : EnergyBoundedOn T u)
    (hEv : EnergyBoundedOn T v) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ x, inner ℝ (gradientAt (q t) x - gradientAt (p t) x) (cutoffPow r x • (v t x - u t x))) =
      stressPairing (v t - u t) (v t - u t) (FundSol.potential (cutoffSource r (v t - u t)))
      + stressPairing (u t) (v t - u t) (FundSol.potential (cutoffSource r (v t - u t)))
      + stressPairing (v t - u t) (u t) (FundSol.potential (cutoffSource r (v t - u t))) := by
  have hti : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hvc : ContDiff ℝ ∞ (v t) := hv.contDiff_velocity hti
  have huc : ContDiff ℝ ∞ (u t) := hu.contDiff_velocity hti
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
  have hq0 := pressureDefect_eq_zero hv hEv ht hϕ hϕc
  have hp0 := pressureDefect_eq_zero hu hEu ht hϕ hϕc
  unfold pressureDefect at hq0 hp0
  rw [sub_eq_zero, hdiv] at hq0 hp0
  have hIq := integrable_inner_gradientAt (hv.contDiff_pressure hti) hϕ.continuous hϕc
  have hIp := integrable_inner_gradientAt (hu.contDiff_pressure hti) hϕ.continuous hϕc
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
