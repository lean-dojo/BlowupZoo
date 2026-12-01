/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Uniqueness.Space
public import NavierStokes.Unforced.Weak.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# From an orbit of the self-similar flow to the breakdown on `ℝ³`

## Motivation

The chain from a smooth profile goes through an orbit of the self-similar flow in the Hilbert
space. A weak profile gives such an orbit directly. This module derives the statement on `ℝ³`
from an orbit, so that the weak chain can join the main chain there. It serves the breakdown on
`ℝ³` from a weak profile (question `unforced`).

## The idea

Given an orbit in the Fourier realization, the transfer theorem gives a mild solution on
`[0, 1)` that starts from the embedding of a test field `φ` and follows the orbit in
self-similar variables at a rate `(1 - t)^κ`. If a global smooth solution of bounded energy
with viscosity one started from `φ`, it would agree with the mild solution almost everywhere on
`[0, 1)`, by the regularity of mild solutions and the uniqueness of smooth solutions. The
smooth solution is continuous on `[0, 1] × ℝ³`, so it is bounded near the origin up to time
one. This contradicts the convergence of the rescaled mild solution to an orbit that is not
zero. Scaling gives every viscosity.

## Main results

* **all** `Breakdown.WeakProfile.breakdownOnSpace_of_orbit`: if the Fourier realization has an
  orbit of the self-similar flow, periodic up to the rotation of an isometry, then the breakdown
  statement on `ℝ³` holds (`BreakdownOnSpace`).

## Relations

Uses `Breakdown.transferHolds_of_dichotomy`, `Breakdown.dichotomyHolds`,
`Breakdown.fieldReading_realization`, `Breakdown.mildRegular_realization`,
`Breakdown.agree_of_mildRegular`, `Breakdown.false_of_orbit_rate` and
`Breakdown.breakdownOnSpace_of_unit_viscosity` of the folders `Transfer`, `Spectral` and
`Uniqueness`. Used by `Breakdown.breakdownOnSpace_of_weak` in `NavierStokes.Unforced.Weak.Main`.

## What stays open

The existence of an orbit. It is the hypothesis of the theorem; the library derives an orbit
only from a profile or a weak profile.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

theorem breakdownOnSpace_of_orbit
    (h : ∃ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space),
      realization.F.IsOrbit (realization.rot R) w P) :
    BreakdownOnSpace := by
  obtain ⟨w, P, R, hw⟩ := h
  obtain ⟨u, hu0, -, hmild, C, κ, hκ, hbound⟩ :=
    transferHolds_of_dichotomy dichotomyHolds X realization.F (realization.rot R)
      (realization.rot_commutes R) w P hw realization.test realization.test_dense 1 one_pos
  obtain ⟨φ, hφ, hembed⟩ := realization.test_spec (u 0) hu0
  apply breakdownOnSpace_of_unit_viscosity
  refine ⟨φ, hφ.1, hφ.2.1, hφ.2.2, ?_⟩
  rintro ⟨v, q, hv, hE⟩
  have hcont : ContinuousOn (fun z : ℝ × Space => v z.1 z.2) (Icc 0 1 ×ˢ univ) :=
    hv.smooth_velocity.continuousOn.mono (Set.prod_mono Icc_subset_Ici_self Subset.rfl)
  exact false_of_orbit_rate fieldReading_realization hw hκ hbound hcont
    (agree_of_mildRegular mildRegular_realization hφ hmild hembed.symm hv hE)

end Breakdown.WeakProfile
