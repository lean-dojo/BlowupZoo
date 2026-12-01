/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StProfile

/-!
# The hypothesis as a structure

## Motivation

The hypothesis `Breakdown.RotatingFractionalProfileExists` is an existential statement with
eight conjuncts. The proofs work with the structure `IsRotatingProfile α a ν U P`, which names
them. This module proves that the two are the same. It serves the step from a rotating
profile to an orbit, in the analogue with fractional dissipation (question `unforced`).

## The idea

Both directions repack the same eight facts: `ν > 0`, smoothness of `U`, of `P` and of
`(-Δ)^α U`, the profile equation, zero divergence, `U ≠ 0` at some point, and the decay
bounds.

## Main results

* **all** `Breakdown.profileExistsIff`: `ProfileExistsIff`: for every `α`,
  `RotatingFractionalProfileExists α` holds if and only if there are `U`, `P`, `a`, `ν` with
  `IsRotatingProfile α a ν U P`.

## Relations

`Breakdown.ProfileExistsIff` and `Breakdown.IsRotatingProfile` are defined in
`NavierStokes.Unforced.Frac.StProfile`. The theorem is used in
`NavierStokes.Unforced.Frac.SpaceExports` and `NavierStokes.Unforced.Frac.TorusBlowupExports`.

## What stays open

Nothing: the equivalence is proved for every `α`.
-/

@[expose] public section

namespace Breakdown

theorem profileExistsIff : ProfileExistsIff := by
  intro α
  constructor
  · rintro ⟨U, P, a, ν, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨U, P, a, ν, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · rintro ⟨U, P, a, ν, h⟩
    exact ⟨U, P, a, ν, h.pos, h.smooth, h.smooth_pressure, h.smooth_power, h.residual, h.div,
      h.nonzero, h.decay⟩

end Breakdown
