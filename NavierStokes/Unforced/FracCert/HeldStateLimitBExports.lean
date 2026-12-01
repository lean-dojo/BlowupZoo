/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldStateLimitB
public import NavierStokes.Unforced.FracCert.SecondOrderWeakLimit
public import NavierStokes.Unforced.FracCert.WeakPowerLimit
public import NavierStokes.Unforced.FracCert.DriftWeakLimit
public import NavierStokes.Unforced.FracCert.HeldResidualLimit
public import NavierStokes.Unforced.FracCert.DriftPowerSolenoidal

/-!
# The weak limit of held solutions along a sequence of parameters, assembled

## Motivation

The continuity of the multipliers in the parameter needs the proposition
`HeldStateLimitStatement`: held solutions at `pₙ → q` of bounded size have a subsequence
with a limit state at `q`. This module composes the parts that the folder proves into
that proposition. It serves the analogue with fractional dissipation of the step "a
certificate gives a weak profile" (question `unforced`).

## The idea

The composition has four levels. The closure statement holds because the class of second
order fields, the weak fractional power, the square integrability of the drift field and
the orthogonality of the residual all pass to weak limits. From it, weakly convergent
subsequences give an identified limit. The identified limit gives the limit with lower
semicontinuous energy. Together with the uniform bounds of the fractional power and of
the drift field this is the statement. The only input left open at the first stage, that
the drift field plus the weak fractional power is solenoidal, is then supplied.

## Main results

* **all** `Breakdown.SteadyCert.heldStateLimitProved`: the proposition
  `HeldStateLimitStatement` holds, with no hypothesis left.
* **all** `Breakdown.SteadyCert.heldStateLimit_b`: the same from
  `DriftPowerSolenoidalStatement`.

## Relations

The proof composes `Breakdown.SteadyCert.heldStateLimit_of_bounds`,
`Breakdown.SteadyCert.heldUniformBound_of`, `Breakdown.SteadyCert.heldBoundedLimit_of`,
`Breakdown.SteadyCert.heldLimitIdentify_of` and `Breakdown.SteadyCert.heldLimitClosure_of`
with `Breakdown.SteadyCert.secondOrderWeakLimit_holds`,
`Breakdown.SteadyCert.weakPowerLimit_holds`, `Breakdown.SteadyCert.driftWeakLimit_holds`,
`Breakdown.SteadyCert.heldResidualLimit_holds` and
`Breakdown.SteadyCert.driftPowerSolenoidal`. `NavierStokes.Unforced.FracCert.Main` passes
`heldStateLimitProved` to `Breakdown.SteadyCert.heldWeakLimit_of`.

## What stays open

Nothing: the statement is proved without hypotheses beyond those it states, among them
`Breakdown.SteadyCert.IsFracCert`.
-/

@[expose] public section

namespace Breakdown

namespace SteadyCert

theorem heldStateLimit_b (hs : DriftPowerSolenoidalStatement) : HeldStateLimitStatement :=
  heldStateLimit_of_bounds (heldUniformBound_of hs) (heldBoundedLimit_of (heldLimitIdentify_of
    (heldLimitClosure_of secondOrderWeakLimit_holds weakPowerLimit_holds driftWeakLimit_holds
      heldResidualLimit_holds)))

theorem heldStateLimitProved : HeldStateLimitStatement := heldStateLimit_b driftPowerSolenoidal

end SteadyCert

end Breakdown
