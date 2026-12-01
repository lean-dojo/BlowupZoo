/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace

/-!
# The pressure defect of a forced solution of bounded energy vanishes

## Motivation

The equations alone do not say that the pressure gradient of a smooth solution is the one
given by the Newtonian potential of the second derivatives of `v ⊗ v`. For a solution of
bounded energy the uniqueness proof needs that the two agree when tested with fields of
compact support. This module derives that from three statements. It serves the
uniqueness of smooth solutions in the analogue with fractional dissipation on `ℝ³`
(question `unforced`).

## The idea

The pressure defect tested with `ϕ` does not change when `ϕ` is replaced by its average at
any scale `ρ` (mollification statement). So its integral over a time interval `[t₁, t₂]` is
the integral for the averaged field, which tends to zero as `ρ → ∞` (average statement).
Hence the integral of the defect over every subinterval is zero. The defect is continuous
in time (continuity statement), so it is zero at every time.

## Main results

* **all** `Breakdown.forcedPressureIdentity_of`: `ForcedPressureContinuityStatement`,
  `ForcedPressureMollifyStatement` and `ForcedPressureAverageStatement` imply
  `ForcedPressureIdentityStatement`: for a forced solution `(v, q, F)` on `[0, T]` with
  bounded energy, `0 < t < T` and a test field `ϕ`, `pressureDefect v q t ϕ = 0`, that is
  `∫ ⟨∇q, ϕ⟩ = stressPairing (v t) (v t) (FundSol.potential (div ϕ))`.

The private declaration states that the integral of the defect over a time interval is zero.

## Relations

The propositions are defined in `NavierStokes.Unforced.Frac.StSpace`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.forcedPressureDifference_of`.

## What stays open

The three statements are hypotheses here; `Breakdown.forcedPressureContinuity`,
`Breakdown.forcedPressureMollify_of` and `Breakdown.forcedPressureAverage_of` prove them.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

private theorem forced_integral_pressureDefect_eq_zero
    (h2 : ForcedPressureMollifyStatement) (h3 : ForcedPressureAverageStatement)
    {T : ℝ} {v : ℝ → Space → Space} {q : ℝ → Space → ℝ} {F : ℝ → Space → Space}
    (hv : IsForcedSolutionOn T v q F) (hE : EnergyBoundedOn T v)
    {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) {t₁ t₂ : ℝ}
    (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) :
    ∫ t in t₁..t₂, pressureDefect v q t ϕ = 0 := by
  have hlim := h3 T v q F hv hE ϕ hϕ hc t₁ t₂ h₁ h₁₂ h₂
  have heq : ∀ ρ : ℝ, 0 < ρ →
      ∫ t in t₁..t₂, pressureDefect v q t (FundSol.mollify ρ ϕ)
        = ∫ t in t₁..t₂, pressureDefect v q t ϕ := by
    intro ρ hρ
    rw [intervalIntegral.integral_of_le h₁₂, intervalIntegral.integral_of_le h₁₂,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    exact h2 T v q F hv hE t ⟨lt_of_le_of_lt h₁ ht.1, lt_of_lt_of_le ht.2 h₂⟩ ϕ hϕ hc ρ hρ
  have hconst : Filter.Tendsto
      (fun ρ : ℝ => ∫ t in t₁..t₂, pressureDefect v q t (FundSol.mollify ρ ϕ))
      Filter.atTop (nhds (∫ t in t₁..t₂, pressureDefect v q t ϕ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (heq ρ hρ).symm
  exact tendsto_nhds_unique hconst hlim

theorem forcedPressureIdentity_of (h1 : ForcedPressureContinuityStatement)
    (h2 : ForcedPressureMollifyStatement) (h3 : ForcedPressureAverageStatement) :
    ForcedPressureIdentityStatement := by
  intro T v q F hv hE t ht ϕ hϕ hc
  have hcont := h1 T v q F hv hE ϕ hϕ hc
  have hsub : Ioo 0 T ⊆ Icc 0 T := Ioo_subset_Icc_self
  have hcontIoo : ContinuousOn (fun s => pressureDefect v q s ϕ) (Ioo 0 T) := hcont.mono hsub
  have hint : IntervalIntegrable (fun s => pressureDefect v q s ϕ) volume 0 t := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [uIcc_of_le ht.1.le]
    exact Icc_subset_Icc le_rfl ht.2.le
  have hmeas : StronglyMeasurableAtFilter (fun s => pressureDefect v q s ϕ) (nhds t) :=
    hcontIoo.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hca : ContinuousAt (fun s => pressureDefect v q s ϕ) t :=
    hcontIoo.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint hmeas hca
  have hzero : (fun u => ∫ s in (0 : ℝ)..u, pressureDefect v q s ϕ) =ᶠ[nhds t]
      fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact forced_integral_pressureDefect_eq_zero h2 h3 hv hE hϕ hc le_rfl hu.1.le hu.2.le
  have hderiv0 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, pressureDefect v q s ϕ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero
  exact hderiv.unique hderiv0

end Breakdown
