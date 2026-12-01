/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsOrbit

/-!
# Statement: an embedded profile is an orbit

The statement on the torus needs to know which curve the orbit of a profile is, not only that one
exists. `Breakdown.EmbeddedProfileOrbit` is the proposition that in every realization `Rlz`, for a
similarity profile `W` that is not identically zero and has `W(s + P, y) = R W(s, R⁻¹y)` with
`P > 0`, the curve `s ↦ Rlz.embed (W s)` is an orbit for `Rlz.rot R` with period `P`.
`Breakdown.EmbeddedOrbitOfParts` is its reduction to five properties,
`NavierStokes.Unforced.Profile.Orbit` proves the statement, and
`NavierStokes.Unforced.Torus.Assembly` takes it as a hypothesis.

## Motivation

The step from a profile to an orbit is used in two forms. The statement on `ℝ³` needs only
that some orbit exists. The statement on the torus needs to know which curve the orbit is,
namely the embedded profile. This module states the second, stronger form, and its reduction
to five properties. It serves step 1 of the chain (question `unforced`). The chains space,
torus, weak, cell and fractional reach the module.

## The idea

`EmbeddedProfileOrbit` says: in every realization `Rlz`, for a similarity profile `(W, q)`
that satisfies `W(s + P, y) = R W(s, R⁻¹y)` with `P > 0` and is not identically zero, the curve
`s ↦ Rlz.embed (W s)` is an orbit of the self-similar flow for the isometry `Rlz.rot R` with
period `P`. `EmbeddedOrbitOfParts` is the implication from five properties to this statement:
differences of decay fields are decay fields, time slices are decay fields, the profile is
continuous in the gradient norm, the profile in physical variables is mild, and a mild
solution of the right form satisfies the flow identity.

## Main results

The module has two definitions.

* **definition** `Breakdown.EmbeddedProfileOrbit`: the statement that the embedded profile is
  an orbit, for every realization and every similarity profile as above.
* **definition** `Breakdown.EmbeddedOrbitOfParts`: the implication `DecayFieldSub →
  SliceDecay → SliceGradientContinuous → PhysicalMild → FlowOfMild → EmbeddedProfileOrbit`.

## Relations

The module imports `NavierStokes.Unforced.Profile.StatementsOrbit`.
`NavierStokes.Unforced.Profile.OrbitParts` proves the implication
(`Breakdown.embeddedOrbitOfParts_holds`), `NavierStokes.Unforced.Profile.Orbit` proves the
statement (`Breakdown.embeddedProfileOrbit_holds`), and `NavierStokes.Unforced.Torus.Assembly`
takes the statement as a hypothesis.

## What stays open

Nothing is claimed here: the module only states. The statement is about a given similarity
profile.
-/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- The proposition that the embedding `s ↦ Rlz.embed (W s)` of a similarity profile `W` is an orbit
of the realization `Rlz`. The orbit has the period `P` and the isometry `Rlz.rot R`. It is stated
for every realization and every similarity profile that is not identically zero and has
`W (s + P) y = R (W s (R.symm y))` with `P > 0`. -/
def EmbeddedProfileOrbit : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (Rlz : Realization X) (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ)
    (R : Space ≃ₗᵢ[ℝ] Space) (C : ℝ),
    0 < P → IsSimilarityProfile W q C → (∀ s y, W (s + P) y = R (W s (R.symm y))) →
    (∃ s y, W s y ≠ 0) →
    Rlz.F.IsOrbit (Rlz.rot R) (fun s => Rlz.embed (W s)) P

/-- The implication `DecayFieldSub → SliceDecay → SliceGradientContinuous → PhysicalMild →
FlowOfMild → EmbeddedProfileOrbit`, as a proposition. Its conclusion says that the embedding of a
similarity profile into a realization is an orbit. -/
def EmbeddedOrbitOfParts : Prop :=
  DecayFieldSub → SliceDecay → SliceGradientContinuous → PhysicalMild → FlowOfMild →
    EmbeddedProfileOrbit

end Breakdown
