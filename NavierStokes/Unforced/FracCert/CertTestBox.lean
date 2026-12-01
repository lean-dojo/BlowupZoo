/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StHeld
public import Mathlib

/-!
# The test box of a steady fractional certificate lies in its parameter box

## Motivation

The clauses of a steady fractional certificate are stated for the parameters of the box
`|p i| ≤ radius i`. The zero of the held multiplier is searched in another set, the test
box: a box in the active coordinates and an ellipsoid in the others. To apply the clauses
there, the test box has to lie in the box. This module proves the inclusion. It serves the
analogue with fractional dissipation, in the step from a steady certificate to a weak
rotating profile (question `unforced`).

## The idea

A point `p` of the test box satisfies `|p j| ≤ radius j` for the active indices `j`, and
`∑ (slope j · p j)² ≤ ellipsoidRadius²` over the other indices. For an index `j` that is not
active, one term of the sum gives `(slope j · p j)² ≤ ellipsoidRadius²`. The clause
`ellipsoid_le` of the certificate says `ellipsoidRadius ≤ |slope j| · radius j`, and
`slope j ≠ 0`, so `|p j| ≤ radius j`.

## Main results

* **all** `Breakdown.SteadyCert.testBoxSubset`: `TestBoxSubsetStatement` holds: for every
  `α` and every certificate `IsFracCert α d`, `d.testBox ⊆ box d.radius`.

## Relations

The statement is defined in `NavierStokes.Unforced.FracCert.StHeld`, the test box in
`NavierStokes.Unforced.FracCert.Defs` through `Breakdown.Held.testSet` of
`NavierStokes.Unforced.Held.Statements`. The theorem is used in
`NavierStokes.Unforced.FracCert.Main`, as a hypothesis of
`Breakdown.SteadyCert.activeEnclosure` and of `Breakdown.SteadyCert.heldZero`.

## What stays open

Nothing: the inclusion holds for every certificate. It uses the clauses `ellipsoid_le`,
`ellipsoidRadius_nonneg` and `slope_ne_zero` of `IsFracCert`.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace SteadyCert

theorem testBoxSubset : TestBoxSubsetStatement := by
  intro α k N d hd p hp j
  unfold FracCertData.testBox Held.testSet at hp
  obtain ⟨hact, hsum⟩ := hp
  by_cases hj : j ∈ d.activeSet
  · exact hact j hj
  · have hjc : j ∈ d.activeSetᶜ := Finset.mem_compl.mpr hj
    have hsingle : (d.slope j * p j) ^ 2 ≤ ∑ i ∈ d.activeSetᶜ, (d.slope i * p i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (d.slope i * p i) ^ 2) (fun i _ => sq_nonneg _) hjc
    have hε := hd.ellipsoid_le j hj
    have hε0 := hd.ellipsoidRadius_nonneg
    have hpos : 0 < |d.slope j| := abs_pos.mpr (hd.slope_ne_zero j)
    have hb0 : 0 ≤ |d.slope j| * d.radius j := le_trans hε0 hε
    have hsq : (d.slope j * p j) ^ 2 ≤ (|d.slope j| * d.radius j) ^ 2 :=
      le_trans hsingle (le_trans hsum (pow_le_pow_left₀ hε0 hε 2))
    have habs : |d.slope j * p j| ≤ |d.slope j| * d.radius j := by
      have := sq_le_sq.mp hsq
      rwa [abs_of_nonneg hb0] at this
    rw [abs_mul] at habs
    exact le_of_mul_le_mul_left habs hpos

end SteadyCert

end Breakdown
