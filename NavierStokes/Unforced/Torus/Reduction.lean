/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.Final
public import NavierStokes.Unforced.Torus.Unique
public import NavierStokes.Unforced.Torus.KernelBound
public import NavierStokes.Unforced.Torus.Trilinear
public import NavierStokes.Unforced.Torus.TrigHs
public import NavierStokes.Unforced.Torus.VarConst
public import NavierStokes.Unforced.Torus.MovingFrame
public import NavierStokes.Unforced.Torus.CoefCalculus
public import NavierStokes.Unforced.Torus.FreqTrSeries
public import NavierStokes.Unforced.Torus.Advection
public import NavierStokes.Unforced.Torus.TimeCoef

/-!
# The breakdown statement on the torus reduced to one unbounded mild solution

Three facts about the torus close the last step: the kernel bound `‖kernel τ‖ ≤ C τ^(-3/4)`, that
smooth periodic solutions are mild solutions, and that mild solutions are unique. With them,
`Breakdown.Periodic.breakdownOnTorus_of_torusBlowup` shows that `TorusBlowup`, one mild solution
whose norm in `V` is unbounded on `[0, T)`, implies `BreakdownOnTorus`.
`NavierStokes.Unforced.Torus.Main` applies it to the result of
`Breakdown.Periodic.torusBlowup_of_parts`, and `NavierStokes.Unforced.Torus.Assembly` uses the
kernel bound `Breakdown.Periodic.kernelSharpBound_holds`.

## Motivation

The last step of the torus chain (question `unforced`) needs three facts about the torus:
the kernel bound, that smooth periodic solutions are mild, and that mild solutions are
unique. This module closes them and so reduces `Breakdown.BreakdownOnTorus` to the statement
`Breakdown.Periodic.TorusBlowup` about one mild solution.

## The idea

The module is a composition. The kernel bound follows from the trilinear bound, which follows
from an `L⁶` bound for trigonometric sums. A smooth solution with periodic velocity and
pressure is a mild solution by the rules for the Fourier coefficients of derivatives, of the
advection term and of time derivatives. With the uniqueness of mild solutions and the moving
frame reduction, `breakdownOnTorus_of_blowup` turns `TorusBlowup` into `BreakdownOnTorus`.

## Main results

* **all** `Breakdown.Periodic.kernelSharpBound_holds`: there is `C > 0` with
  `‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`.
* **all** `Breakdown.Periodic.smoothPeriodicIsMild_holds`: for every smooth solution with
  viscosity one whose velocity and pressure are periodic at every time `t ≥ 0`, the curve
  `t ↦ toV(u(t))` is a mild solution on `[0, T]` for every `T > 0`.
* **all** `Breakdown.Periodic.breakdownOnTorus_of_torusBlowup`: `TorusBlowup` implies
  `BreakdownOnTorus`.

## Relations

The module composes `Breakdown.Periodic.kernelSharpBound`,
`Breakdown.Periodic.trilinearBound`, `Breakdown.Periodic.trigHs`,
`Breakdown.Periodic.smoothPeriodicIsMild`, `Breakdown.Periodic.mildUniqueness`,
`Breakdown.Periodic.movingFrameReduction` and `Breakdown.Periodic.breakdownOnTorus_of_blowup`
with the coefficient rules of `NavierStokes.Unforced.Torus.CoefCalculus`.
`NavierStokes.Unforced.Torus.Assembly` uses the kernel bound, and
`NavierStokes.Unforced.Torus.Main` uses the implication.

## What stays open

`TorusBlowup` is a hypothesis of the third theorem. The library derives it only from a
profile, and no profile is known in Lean.
-/

@[expose] public section

namespace Breakdown.Periodic

/-- The bilinear kernel of `V` satisfies `‖kernel τ‖ ≤ C τ^(-3/4)` for `0 < τ ≤ 1`, with some
`C > 0`. This is `KernelSharpBound` with no hypothesis left. The proof is
`Breakdown.Periodic.kernelSharpBound` applied to `Breakdown.Periodic.trilinearBound`, which in turn
is applied to the `L⁶` bound `Breakdown.Periodic.trigHs` for trigonometric sums. -/
theorem kernelSharpBound_holds : KernelSharpBound :=
  kernelSharpBound (trilinearBound trigHs)

/-- A smooth solution with periodic velocity and pressure is a mild solution in `V`. This is
`SmoothPeriodicIsMild` with no hypothesis left: for a smooth solution `(u, p)` with viscosity one
such that `u t` and `p t` are periodic for all `t ≥ 0`, the curve `t ↦ toV (u t)` satisfies
`IsMildOnIcc` on `[0, T]` for every `T > 0`. The proof is `Breakdown.Periodic.smoothPeriodicIsMild`
applied to `Breakdown.Periodic.kernelSharpBound_holds` and to the rules for Fourier coefficients
`Breakdown.Periodic.coefDeriv`, `Breakdown.Periodic.coefSumSecondPartials`,
`Breakdown.Periodic.coefGradient`, `Breakdown.Periodic.freqTrSeriesSpec`,
`Breakdown.Periodic.coefAdvection`, `Breakdown.Periodic.coefTimeDeriv` and
`Breakdown.Periodic.toVContinuous`. -/
theorem smoothPeriodicIsMild_holds : SmoothPeriodicIsMild :=
  smoothPeriodicIsMild kernelSharpBound_holds coefDeriv coefSumSecondPartials coefGradient
    (freqTrSeriesSpec coefDeriv) (coefAdvection coefDeriv (freqTrSeriesSpec coefDeriv))
    coefTimeDeriv (toVContinuous coefDeriv (freqTrSeriesSpec coefDeriv))

/-- One mild solution on the torus with unbounded norm gives the breakdown statement on the torus.
If `TorusBlowup` holds, that is, some smooth periodic divergence-free `u₀` has a mild solution from
`toV u₀` on `[0, T)` whose norm in `V` is not bounded, then `BreakdownOnTorus` holds. The proof is
`Breakdown.Periodic.breakdownOnTorus_of_blowup` applied to `Breakdown.Periodic.mildUniqueness` at
`Breakdown.Periodic.kernelSharpBound_holds`, to `Breakdown.Periodic.smoothPeriodicIsMild_holds` and
to `Breakdown.Periodic.movingFrameReduction`. -/
theorem breakdownOnTorus_of_torusBlowup (hB : TorusBlowup) : BreakdownOnTorus :=
  breakdownOnTorus_of_blowup (mildUniqueness kernelSharpBound_holds) smoothPeriodicIsMild_holds
    movingFrameReduction hB

end Breakdown.Periodic
