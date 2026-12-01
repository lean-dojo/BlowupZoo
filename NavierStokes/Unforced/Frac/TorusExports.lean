/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.TorusHeat
public import NavierStokes.Unforced.Frac.TorusKernel
public import NavierStokes.Unforced.Frac.TorusKernelBound
public import NavierStokes.Unforced.Frac.TorusUnique
public import NavierStokes.Unforced.Frac.TorusPlaneWave
public import NavierStokes.Unforced.Frac.TorusSymmetry
public import NavierStokes.Unforced.Frac.TorusCoef
public import NavierStokes.Unforced.Frac.TorusMildForm
public import NavierStokes.Unforced.Frac.TorusDrift
public import NavierStokes.Unforced.Frac.TorusFinal
public import NavierStokes.Unforced.Frac.OpExports

/-!
# From an unbounded mild solution to the fractional breakdown on the torus, hypotheses closed

## Motivation

The last step of the torus chain turns an unbounded mild solution in `V` into the statement
that no global smooth solution with periodic velocity exists. That step takes three
propositions as hypotheses. This module supplies them. It serves the analogue with
fractional dissipation of the last step of the torus chain (question `unforced`).

## The idea

The module contains no analysis. For `1 < α < 5/4` it closes the heat and kernel laws on `V`,
the kernel bound, the coefficient formula of `(-Δ)^α` on periodic fields (from the plane
waves and the symmetry), the uniqueness of mild solutions and the statement that a smooth
periodic solution is mild, and feeds them, with the drift theorem, into the final step.

## Main results

* **all** `Breakdown.Periodic.fractionalBreakdownOnTorus_of_torusBlowup`: for `1 < α < 5/4`,
  if `FracTorusBlowup α` holds (smooth periodic divergence-free data with a mild solution in
  `V` whose norm is unbounded before a finite time), then `FractionalBreakdownOnTorus α`
  holds: for every viscosity there are smooth periodic divergence-free data without a
  global smooth solution with periodic velocity.

## Relations

The final step is `Breakdown.Periodic.fractionalBreakdownOnTorus_of_blowup` of
`NavierStokes.Unforced.Frac.TorusFinal`. Its hypotheses come from
`NavierStokes.Unforced.Frac.TorusUnique`, `NavierStokes.Unforced.Frac.TorusMildForm`,
`NavierStokes.Unforced.Frac.TorusDrift` and `NavierStokes.Unforced.Frac.TorusCoef`, with the
operator statements of `NavierStokes.Unforced.Frac.OpExports`.
`Breakdown.fracBreakdownOnTorus` in `NavierStokes.Unforced.Frac.TorusBlowupExports` applies
the theorem to the unbounded mild solution built from a rotating profile.

## What stays open

The hypothesis `FracTorusBlowup α`. The library derives it only from a rotating profile,
which Lean does not prove to exist.
-/

@[expose] public section

namespace Breakdown.Periodic

theorem fractionalBreakdownOnTorus_of_torusBlowup (α : ℝ) (h1 : 1 < α) (h2 : α < 5 / 4)
    (hB : FracTorusBlowup α) : FractionalBreakdownOnTorus α := by
  have h3 : α < 3 / 2 := by linarith
  have hH := fracTorusHeatAlgebra α
  have hK := fracTorusKernelAlgebra α h1.le hH
  have hS := fracTorusKernelSharpBound_of α h1 hK
  have hC := coefFractional_of α (planeWaveEigen_of α h1 h3 (symbolScalar normalizer) normalizer)
    (periodicSymmetry_of α h1 h3 remainderBound)
  exact fractionalBreakdownOnTorus_of_blowup α (fracTorusMildUniqueness_of α h1 h2 hH hK hS)
    (fracTorusSmoothIsMild_of α h1 h2 hH hK hS hC) (fracTorusDrift α) hB

end Breakdown.Periodic
