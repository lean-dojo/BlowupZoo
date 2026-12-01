/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StSpace
public import NavierStokes.Unforced.Uniqueness.EnergyDefs
public import NavierStokes.Unforced.Uniqueness.FundSolDecay
public import NavierStokes.Unforced.Uniqueness.CutoffBounds

/-!
# The pressure defect is continuous in time

## Motivation

The identification of the pressure shows first that the time average of the pressure defect
vanishes. To conclude that the defect vanishes at each time, it must be continuous in time.
This module proves the continuity. It serves the uniqueness of smooth solutions in the
analogue with fractional dissipation on `ℝ³` (question `unforced`).

## The idea

The defect is `∫ ∇q(t) · ϕ` minus the stress pairing of `v(t) ⊗ v(t)` with the second
derivatives of the potential of `div ϕ`. The first term is an integral of a jointly
continuous function over the support of `ϕ`. In the second, the second derivatives of the
potential of `div ϕ` decay at infinity. The stress pairing cut to a ball of radius `n + 1` is
continuous in `t`, and the part outside is at most a multiple of the energy bound divided
by `n + 2`, uniformly in `t`. A uniform limit of continuous functions is continuous.

## Main results

* **all** `Breakdown.forcedPressureContinuity`: `ForcedPressureContinuityStatement`: for a
  forced solution `(v, q, F)` on `[0, T]` with bounded energy and a test field `ϕ`,
  `t ↦ pressureDefect v q t ϕ` is continuous on `[0, T]`.

The 9 private declarations are smoothness and compact support of `div ϕ`, the continuity of
the gradient pairing, a bound and the continuity of the second derivatives of the potential,
and the continuity of the stress pairing.

## Relations

`Breakdown.ForcedPressureContinuityStatement` is defined in
`NavierStokes.Unforced.Frac.StSpace` and `Breakdown.pressureDefect` in
`NavierStokes.Unforced.Uniqueness.EnergyDefs`. The module uses
`NavierStokes.Unforced.Uniqueness.FundSolDecay` and
`NavierStokes.Unforced.Uniqueness.CutoffBounds`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports`, as a hypothesis of
`Breakdown.forcedPressureIdentity_of` and `Breakdown.forcedPressureAverage_of`.

## What stays open

Nothing: the statement is proved for every forced solution with bounded energy.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Set Real Filter

noncomputable section

namespace Breakdown

theorem forcedPressureContinuity : ForcedPressureContinuityStatement := by
  intro T v q F hv hE ϕ hϕ hc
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
