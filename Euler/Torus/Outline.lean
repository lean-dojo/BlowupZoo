/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Euler.Torus.Limit.PeriodicEulerUniqueness
public import Euler.Torus.Terminal.AuxiliaryTerminalSmoothness
public import Euler.Torus.FiniteTimeSingularity
public import Questions.Euler

/-!
# The torus Euler blowup: the theorems and how they fit together

## Motivation

Does a smooth solution of the three-dimensional Euler equations without a force blow up in finite
time, and is the blowup time the lifespan of its datum? These are the questions `euler-blowup`
and `euler-lifespan` of the site. Level 6 of the ladder has a forced proof on `ℝ³` (Alpöge and
Buckmaster, library `EulerBlowup`), an unforced proof on `ℝ³` (OpenAI, library `Euler`) and this
unforced proof on the torus (Alpöge, Buckmaster and Coiculescu). This module states what the torus
library proves in forms that can be compared with the other two, and proves the links between its
own theorems.

## The idea

`TorusEuler.FiniteTimeSingularity` is a statement about one solution: it is smooth and periodic on
`[0, T)`, it cannot be continued as a smooth solution, and it blows up in the listed ways. The
library also proves that two smooth periodic Euler solutions with the same datum agree on their
common interval (`IsEulerSolution.velocity_eq_on_common_interval`). Together these give a statement
about the datum alone: no smooth periodic Euler solution from this datum exists on any interval
longer than `[0, T)`. OpenAI's `Euler.euler_breakdown_R3` on `ℝ³` is also a statement about a datum
alone, with another conclusion: it excludes a global smooth solution with uniformly bounded energy,
and does not name a lifespan. The auxiliary theorem
is about the same construction, so it contains the main theorem, and its last clause adds a smooth
extension through the time `T` away from the lattice of the singular points.

## Main results

* `TorusEuler.EulerSingularityWitness.not_exists_longer` (all witnesses): the datum of a witness
  has no smooth periodic Euler solution on `[0, S)` for any `S > T`.
* `TorusEuler.EulerSingularityWitness.eq_of_solution` (all witnesses): every smooth periodic Euler
  solution from the datum, on `[0, S)`, has `S ≤ T`, and its velocity equals the velocity of the
  witness on `[0, S)`.
* `TorusEuler.breakdown` (construction): there is a smooth, periodic, odd, divergence-free velocity
  and a time `T > 0` such that a smooth periodic Euler solution from it exists on `[0, T)` and on
  no longer interval.
* `TorusEuler.theorem11WithExtension` (construction): Theorem 1.1 together with the smooth
  extension off the lattice, for one and the same solution.
* `TorusEuler.finiteTimeSingularity_of_auxiliary` (construction): the auxiliary theorem implies
  Theorem 1.1.

## Relations

`breakdown` is `breakdown_of_theorem11` applied to `finiteTimeSingularity`, and
`theorem11WithExtension` is `theorem11WithExtension_of_auxiliary` applied to
`auxiliaryTerminalSmoothness`; `FiniteTimeSingularityWithExtension.finiteTimeSingularity` forgets
the extension. So the kernel checks that the statement about the datum follows from Theorem 1.1 and
uniqueness alone, and that the auxiliary theorem is the stronger one. The library `Euler` proves a
statement about a datum on `ℝ³` (`Euler.euler_breakdown_R3`: no global smooth solution with
uniformly bounded energy), and the lifespan of its datum in
`Euler.exists_compact_smooth_euler_singularity`; the library `EulerBlowup` proves a
blowup with a force (`euler_smooth_force_blowup`). The three statements are about different
domains and classes, and no implication between them is proved here.

The theorems carry the tag `answers` with the questions of `Questions.Euler`, and
`scripts/EulerRelations.lean` writes the record of which tagged theorem uses which.

## What stays open

Nothing is proved about a rate of the blowup, about data without the odd symmetry, about `ℝ³`, or
about solutions that are not smooth. The comparison with the other two proofs of level 6 is a
table of the site, not a theorem.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

/-! The two theorems of the library and its uniqueness theorem, tagged with the questions of level
6 that they answer (`Questions.Euler`). -/

attribute [answers "euler-blowup" "euler-singular-time" : construction] finiteTimeSingularity
attribute [answers "euler-singular-time" : construction] auxiliaryTerminalSmoothness
attribute [answers "euler-lifespan" : all] IsEulerSolution.velocity_eq_on_common_interval

/-- The datum of a witness of Theorem 1.1 has no smooth periodic Euler solution on a longer
interval: for `S > T` there is no Euler solution `(v, q)` on `[0, S)` with `v 0 = u₀`. This turns
the maximality of one solution into a statement about the datum. The proof compares `v` with the
witness by uniqueness on `[0, T)`, so `v` would be a continuation, which maximality excludes. -/
@[answers "euler-lifespan" : all]
theorem EulerSingularityWitness.not_exists_longer {u₀ : Vec3 → Vec3} {T : ℝ} {u : Velocity}
    {p : Pressure} (h : EulerSingularityWitness u₀ T u p) {S : ℝ} (hS : T < S) :
    ¬ ∃ (v : Velocity) (q : Pressure), IsEulerSolution S v q ∧ v 0 = u₀ := by
  rintro ⟨v, q, hv, hv₀⟩
  obtain ⟨-, -, -, -, hMax, hu₀, -⟩ := h
  -- `v` agrees with `u` on `[0, T)`, so it continues `u` to the longer interval `[0, S)`
  refine hMax.2 S hS ⟨v, q, hv, fun t ht => ?_⟩
  exact hv.velocity_eq_on_common_interval hMax.1 (hv₀.trans hu₀.symm) t
    (by simpa only [min_eq_right hS.le] using ht)

/-- Every smooth periodic Euler solution `(v, q)` on `[0, S)` from the datum of a witness of
Theorem 1.1 has `S ≤ T`, and its velocity equals the velocity of the witness on `[0, S)`: the
velocity of the witness is the velocity of every solution of its datum, and `T` is the lifespan of
the datum. Nothing is said about the pressures. -/
@[answers "euler-lifespan" : all]
theorem EulerSingularityWitness.eq_of_solution {u₀ : Vec3 → Vec3} {T : ℝ} {u : Velocity}
    {p : Pressure} (h : EulerSingularityWitness u₀ T u p) {S : ℝ} {v : Velocity} {q : Pressure}
    (hv : IsEulerSolution S v q) (hv₀ : v 0 = u₀) : S ≤ T ∧ ∀ t ∈ Ico 0 S, v t = u t := by
  have hS : S ≤ T := not_lt.mp fun hlt => h.not_exists_longer hlt ⟨v, q, hv, hv₀⟩
  obtain ⟨-, -, -, -, hMax, hu₀, -⟩ := h
  exact ⟨hS, fun t ht => hv.velocity_eq_on_common_interval hMax.1 (hv₀.trans hu₀.symm) t
    (by simpa only [min_eq_left hS] using ht)⟩

/-- The statement of Theorem 1.1 about the datum alone: a smooth, periodic, odd, divergence-free
velocity `u₀` and a time `T > 0` such that a smooth periodic Euler solution from `u₀` exists on
`[0, T)` and on no longer interval. -/
def Breakdown : Prop :=
  ∃ (u₀ : Vec3 → Vec3) (T : ℝ),
    ContDiff ℝ ∞ u₀ ∧ SpatiallyPeriodic u₀ ∧ Function.Odd u₀ ∧ (∀ x, divergence u₀ x = 0) ∧
    (∃ (u : Velocity) (p : Pressure), IsEulerSolution T u p ∧ u 0 = u₀) ∧
    ∀ S > T, ¬ ∃ (v : Velocity) (q : Pressure), IsEulerSolution S v q ∧ v 0 = u₀

/-- Theorem 1.1 implies the statement about the datum, by uniqueness of smooth periodic Euler
solutions. -/
theorem breakdown_of_theorem11 (h : FiniteTimeSingularity) : Breakdown := by
  obtain ⟨u₀, T, u, p, hW⟩ := h
  exact ⟨u₀, T, hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, ⟨u, p, hW.2.2.2.2.1.1, hW.2.2.2.2.2.1⟩,
    fun _ hS => hW.not_exists_longer hS⟩

/-- There is a smooth, periodic, odd, divergence-free velocity on the torus whose smooth Euler
solution without a force exists on `[0, T)` and on no longer interval, for some `T > 0`. This is
the breakdown of smooth solutions for one constructed datum, as a statement about the datum
alone, with its lifespan. -/
@[answers "euler-blowup" "euler-lifespan" : construction]
theorem breakdown : Breakdown :=
  breakdown_of_theorem11 finiteTimeSingularity

/-- Theorem 1.1 together with the smooth extension of the auxiliary note: one solution that has
all the properties of Theorem 1.1 and whose velocity agrees on `[0, T)`, away from the lattice,
with a field that is smooth in time and space on all of `ℝ × (ℝ³ ∖ ℤ³)` and periodic. -/
def FiniteTimeSingularityWithExtension : Prop :=
  ∃ (u₀ : Vec3 → Vec3) (T : ℝ) (u : Velocity) (p : Pressure),
    EulerSingularityWitness u₀ T u p ∧ HasSmoothOffOriginExtension T u

/-- The auxiliary theorem gives Theorem 1.1 with the smooth extension, for the solution of one of
its schedules. Its statement also carries the two quantitative estimates on the stages, which
this corollary forgets. -/
theorem theorem11WithExtension_of_auxiliary (h : AuxiliaryTerminalSmoothness) :
    FiniteTimeSingularityWithExtension := by
  obtain ⟨b, threshold, N₁, -, hN⟩ := h
  -- the solution of the schedule with first frequency `N₁`
  obtain ⟨P, c, -, -, -, hRest⟩ := hN N₁ le_rfl
  obtain ⟨-, -, T, u, p, -, -, -, hW, hExt⟩ := hRest
  exact ⟨u 0, T, u, p, hW, hExt⟩

/-- Theorem 1.1 with the smooth extension off the lattice through the blowup time. -/
@[answers "euler-singular-time" : construction]
theorem theorem11WithExtension : FiniteTimeSingularityWithExtension :=
  theorem11WithExtension_of_auxiliary auxiliaryTerminalSmoothness

/-- Forgetting the extension gives Theorem 1.1. -/
theorem FiniteTimeSingularityWithExtension.finiteTimeSingularity
    (h : FiniteTimeSingularityWithExtension) : FiniteTimeSingularity := by
  obtain ⟨u₀, T, u, p, hW, -⟩ := h
  exact ⟨u₀, T, u, p, hW⟩

/-- The auxiliary theorem implies Theorem 1.1: it is a statement about the same construction with
more conclusions. -/
@[answers "euler-singular-time" : construction]
theorem finiteTimeSingularity_of_auxiliary (h : AuxiliaryTerminalSmoothness) :
    FiniteTimeSingularity :=
  (theorem11WithExtension_of_auxiliary h).finiteTimeSingularity

end TorusEuler
