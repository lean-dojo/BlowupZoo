/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.PressureMollify
public import NavierStokes.Unforced.Uniqueness.PressureContinuity
public import NavierStokes.Unforced.Uniqueness.PressureAverage

/-!
# The pressure of a smooth solution of bounded energy is determined by the velocity

For a smooth solution of bounded energy the pressure gradient is given by the velocity through the
Newtonian potential, in weak form, with no assumption on the pressure at infinity.
`Breakdown.pressureDefect_eq_zero` says: for a solution `(v, q)` on `[0, T]` with bounded energy,
`0 < t < T` and a smooth `ϕ` with compact support,
`∫ ∇q(t)·ϕ = stressPairing v(t) v(t) (potential (div ϕ))`. `Breakdown.integral_pressure_difference`
in `NavierStokes.Unforced.Uniqueness.PressureReplace` uses the identity.

## Motivation

Two smooth solutions of bounded energy are compared without any assumption on their
pressures at infinity. Is the pressure gradient nevertheless given by the velocity through
the Newtonian potential? (question `unforced`) The module proves this in weak form, for the
uniqueness step of the chain `space`.

## The idea

The pressure defect of a test field `ϕ` is `∫ ∇q·ϕ` minus the stress pairing of the velocity
with itself for the potential of `div ϕ`. The defect does not change when `ϕ` is replaced by
its mollification at any scale `ρ`. The time integral of the defect of the mollified field
tends to zero as `ρ → ∞`. So the integral of the defect over every time interval is zero.
The defect is continuous in time, hence it is zero at every interior time.

## Main results

* **all** `Breakdown.pressureDefect_eq_zero`: for a solution `(v, q)` on `[0, T]` with bounded
  energy, `0 < t < T` and `ϕ` smooth with compact support,
  `∫ ∇q(t)·ϕ = stressPairing v(t) v(t) (potential (div ϕ))`.

One private lemma states that the time integrals of the defect vanish.

## Relations

The module combines `Breakdown.pressureDefect_mollify` of
`NavierStokes.Unforced.Uniqueness.PressureMollify`,
`Breakdown.tendsto_integral_pressureDefect_mollify` of
`NavierStokes.Unforced.Uniqueness.PressureAverage` and
`Breakdown.continuousOn_pressureDefect` of
`NavierStokes.Unforced.Uniqueness.PressureContinuity`.
`Breakdown.integral_pressure_difference` of
`NavierStokes.Unforced.Uniqueness.PressureReplace` uses the identity.

## What stays open

Nothing: the identity holds for every solution of bounded energy in the sense of
`Breakdown.IsSolutionOn` and `Breakdown.EnergyBoundedOn`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The integral of the pressure defect of `ϕ` over every time interval `[t₁, t₂]` in `[0, T]` is
zero. Here `(v, q)` is a solution on `[0, T]` with bounded energy and `ϕ` is smooth with compact
support. The proof uses that the defect of the mollified field `FundSol.mollify ρ ϕ` equals that of
`ϕ` for every `ρ > 0`, by `Breakdown.pressureDefect_mollify`, while its time integral tends to zero
as `ρ → ∞`, by `Breakdown.tendsto_integral_pressureDefect_mollify`. -/
private theorem integral_pressureDefect_eq_zero {T : ℝ} {v : ℝ → Space → Space}
    {q : ℝ → Space → ℝ} (hv : IsSolutionOn T v q) (hE : EnergyBoundedOn T v)
    {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) {t₁ t₂ : ℝ}
    (h₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) :
    ∫ t in t₁..t₂, pressureDefect v q t ϕ = 0 := by
  have hlim := tendsto_integral_pressureDefect_mollify hv hE hϕ hc h₁ h₁₂ h₂
  have heq : ∀ ρ : ℝ, 0 < ρ →
      ∫ t in t₁..t₂, pressureDefect v q t (FundSol.mollify ρ ϕ)
        = ∫ t in t₁..t₂, pressureDefect v q t ϕ := by
    intro ρ hρ
    rw [intervalIntegral.integral_of_le h₁₂, intervalIntegral.integral_of_le h₁₂,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro t ht
    exact pressureDefect_mollify hv hE ⟨lt_of_le_of_lt h₁ ht.1, lt_of_lt_of_le ht.2 h₂⟩ hϕ hc hρ
  have hconst : Filter.Tendsto (fun ρ : ℝ => ∫ t in t₁..t₂, pressureDefect v q t (FundSol.mollify ρ ϕ))
      Filter.atTop (nhds (∫ t in t₁..t₂, pressureDefect v q t ϕ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
    exact (heq ρ hρ).symm
  exact tendsto_nhds_unique hconst hlim

/-- The pressure defect of a solution of bounded energy vanishes at every interior time. That is,
for a solution `(v, q)` on `[0, T]` with bounded energy, `0 < t < T` and `ϕ` smooth with compact
support, `∫ ∇q(t)·ϕ = stressPairing v(t) v(t) (potential (div ϕ))`. The proof differentiates the
integral of the defect from `0` to `u` at `u = t`: the derivative is the defect at `t`, which is
continuous in time by `Breakdown.continuousOn_pressureDefect`, and it is zero because the integral
vanishes for all `u` near `t`. -/
theorem pressureDefect_eq_zero {T : ℝ} {v : ℝ → Space → Space} {q : ℝ → Space → ℝ}
    (hv : IsSolutionOn T v q) (hE : EnergyBoundedOn T v) {t : ℝ} (ht : t ∈ Ioo 0 T)
    {ϕ : Space → Space} (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) :
    pressureDefect v q t ϕ = 0 := by
  have hcont := continuousOn_pressureDefect hv hE hϕ hc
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
  have hzero : (fun u => ∫ s in (0 : ℝ)..u, pressureDefect v q s ϕ) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact integral_pressureDefect_eq_zero hv hE hϕ hc le_rfl hu.1.le hu.2.le
  have hderiv0 : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, pressureDefect v q s ϕ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero
  exact hderiv.unique hderiv0

end Breakdown
