/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldExists
public import NavierStokes.Unforced.FracCert.HeldUnique

/-!
# The weak fractional power of a difference

## Motivation

The contraction of the fixed point subtracts two perturbations. The difference must have a
weak fractional power, the difference of the two powers. This module proves it for fields in
`L⁶`. It serves the step "a certificate gives a weak rotating profile" of the analogue with
fractional dissipation (question `unforced`).

## The idea

The defining identity `∫ ⟨P, φ⟩ = ∫ ⟨v, (-Δ)^α φ⟩` is linear in the pair `(v, P)`. The only
point is that each of the four integrals exists, so that the integral of the difference is
the difference of the integrals: `P` is in `L²` and `φ` has compact support, and `v` in `L⁶`
is integrable against the fractional power of a test field.

## Main results

* **all** `Breakdown.SteadyCert.weakPowerSub`: for `1 < α < 5/4`, if `v`, `v'` are in `L⁶` and
  `P`, `P'` are weak fractional powers of `v`, `v'`, then `P - P'` is a weak fractional power
  of `v - v'` (`WeakPowerSubStatement`).

## Relations

The proposition is defined in `NavierStokes.Unforced.FracCert.HeldExists`; the two
integrability lemmas come from `NavierStokes.Unforced.FracCert.HeldUnique`.
`NavierStokes.Unforced.FracCert.Main` passes the theorem to `Breakdown.SteadyCert.heldExists`.

## What stays open

Nothing: the statement is proved for all fields of `L⁶`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

open HeldUniqueInternal in
theorem weakPowerSub : WeakPowerSubStatement := by
  intro α h1 h2 v P v' P' hv hv' hP hP'
  refine ⟨hP.1.sub hP'.1, fun φ hφ => ?_⟩
  have e1 := hP.2 φ hφ
  have e2 := hP'.2 φ hφ
  simp only [inner_sub_left]
  rw [integral_sub (l2_test_int hP.1 hφ) (l2_test_int hP'.1 hφ),
    integral_sub (six_power_int h1 (by linarith) hv hφ) (six_power_int h1 (by linarith) hv' hφ),
    e1, e2]

end SteadyCert

end Breakdown
