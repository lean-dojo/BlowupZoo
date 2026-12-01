/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.EnergyDefs
public import NavierStokes.Unforced.Uniqueness.FundSolDecay
public import NavierStokes.Unforced.Uniqueness.CutoffBounds

/-!
# The pressure defect is continuous in time

## Motivation

The pressure defect of a test field is shown to have vanishing time integrals. To conclude
that it vanishes at each time it must be continuous in time (question `unforced`). This
module proves the continuity, for the uniqueness step of the chain `space`.

## The idea

The defect is `∫ ∇q(t)·ϕ` minus the stress pairing of `v(t)` with itself for the potential
`θ` of `div ϕ`. The first term is continuous in `t` because `q` is smooth and `ϕ` has compact
support. In the second term the function `θ` does not depend on time, and its second
derivatives decay like `(1 + |x|)⁻³`. The velocity is continuous in time locally uniformly
and its energy is bounded, so the quadratic pairing is continuous: the part in a large ball
converges, and the part outside is small uniformly in time by the decay and the energy
bound.

## Main results

* **all** `Breakdown.continuousOn_pressureDefect`: for a solution `(v, q)` on `[0, T]` with
  bounded energy and `ϕ` smooth with compact support, `t ↦ pressureDefect v q t ϕ` is
  continuous on `[0, T]`.

The module has no other public declaration; nine private lemmas treat the two terms.

## Relations

The module uses `Breakdown.FundSol.potential_decay` of
`NavierStokes.Unforced.Uniqueness.FundSolDecay`, the cutoff of
`NavierStokes.Unforced.Uniqueness.CutoffBounds` and the definitions of
`NavierStokes.Unforced.Uniqueness.EnergyDefs`.
`NavierStokes.Unforced.Uniqueness.PressureAverage` and
`NavierStokes.Unforced.Uniqueness.PressureIdentity` use the continuity.

## What stays open

Nothing: the continuity holds for every solution of bounded energy.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown

/-- For a solution `(v, q)` on `[0, T]` with bounded energy and `ϕ` smooth with compact support,
`t ↦ pressureDefect v q t ϕ` is continuous on `[0, T]`. -/
theorem continuousOn_pressureDefect {T : ℝ} {v : ℝ → Space → Space} {q : ℝ → Space → ℝ}
    (hv : IsSolutionOn T v q) (hE : EnergyBoundedOn T v) {ϕ : Space → Space}
    (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) :
    ContinuousOn (fun t => pressureDefect v q t ϕ) (Icc 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · refine Set.Subsingleton.continuousOn ?_ _
    intro a ha b hb
    have h1 : a = 0 := le_antisymm (ha.2.trans hT) ha.1
    have h2 : b = 0 := le_antisymm (hb.2.trans hT) hb.1
    rw [h1, h2]
  have hdiv := contDiff_divergence_field hϕ
  have hdivc := hasCompactSupport_divergence_field hc
  have hθ : ContDiff ℝ ∞ (FundSol.potential (divergenceAt ϕ)) :=
    FundSol.contDiff_potential hdiv hdivc
  obtain ⟨C, hC⟩ := FundSol.potential_decay hdiv hdivc
  obtain ⟨A, hA⟩ := hE
  exact (continuousOn_integral_inner_gradient hT hv.smooth_pressure hϕ.continuous hc).sub
    (continuousOn_stressPairing_self hv.smooth_velocity.continuousOn hA hθ
      (fun x => hC 2 (by norm_num) x))

end Breakdown
