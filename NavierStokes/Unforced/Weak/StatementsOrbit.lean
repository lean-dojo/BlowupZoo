/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Weak.StatementsTime
public import NavierStokes.Unforced.Profile.Orbit
public import PDE.Analysis.Complex.Definitions

/-!
# Statements: the continuous representative and the assembly of the orbit

The proof that a weak profile gives an orbit is split into propositions, and here we state the last
three and the assembly. The assembly is `Breakdown.WeakProfile.WeakOrbitOfParts`: if the
twenty-three propositions of the three statement modules hold and a weak profile exists, then the
self-similar flow of the Fourier realization has an orbit. `NavierStokes.Unforced.Weak.OrbitOfParts`
proves it, and `NavierStokes.Unforced.Weak.Representative` proves the other three.

## Motivation

The proof that a weak profile gives an orbit is split into propositions that are proved
separately and then assembled. This module states the last three auxiliary propositions and
the assembly itself. It serves the breakdown on `ℝ³` from a weak profile (question `unforced`).

## The idea

Each definition is a proposition, not a proof. The assembly `WeakOrbitOfParts` is an
implication: from the twenty-three propositions of the three statement modules of this folder
and from a weak profile, there is an orbit of the self-similar flow of the Fourier realization.
Stating the parts as hypotheses keeps the modules that prove them independent of each other.

## Main results

The module contains only definitions.

* **definition** `Breakdown.WeakProfile.GlobalRepresentative`: a curve in `X` with a continuous
  representative, up to null sets, on every bounded open interval has one on `ℝ`.
* **definition** `Breakdown.WeakProfile.TimeChangeNull`: a property holds for almost every `σ` if
  and only if it holds at `s₀ - log(1 - t)` for almost every `t < 1`.
* **definition** `Breakdown.WeakProfile.PhysicalCurveMeasurable`: the physical curve of a curve
  that is measurable up to a null set is measurable up to a null set on `(-∞, 1)`.
* **definition** `Breakdown.WeakProfile.WeakOrbitOfParts`: the implication from the twenty-three
  propositions and a weak profile to the existence of an orbit.

## Relations

Uses the propositions of `NavierStokes.Unforced.Weak.StatementsTime` and the definitions
imported through `NavierStokes.Unforced.Profile.Orbit`. The first three propositions are proved
in `NavierStokes.Unforced.Weak.Representative`, the last in
`NavierStokes.Unforced.Weak.OrbitOfParts`.

## What stays open

Nothing is claimed: the module has no theorem.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.WeakProfile

open Freq

/-- The proposition that a curve `x` in `X` with a continuous representative, up to null sets, on
every bounded open interval has one on `ℝ`. That is, if for all `a < b` there is `c` continuous on
`(a, b)` with `c σ = x σ` for almost every `σ` in `(a, b)`, there is a continuous `w` with
`w σ = x σ` for almost every `σ`. -/
def GlobalRepresentative : Prop :=
  ∀ x : ℝ → X, (∀ a b : ℝ, a < b → ∃ c : ℝ → X, ContinuousOn c (Ioo a b) ∧
      ∀ᵐ σ ∂(volume.restrict (Ioo a b)), c σ = x σ) →
    ∃ w : ℝ → X, Continuous w ∧ ∀ᵐ σ, w σ = x σ

/-- The proposition that a property `p` holds for almost every `σ` if and only if it holds at
`s₀ - log (1 - t)` for almost every `t < 1`, for every `s₀`. -/
def TimeChangeNull : Prop :=
  ∀ (s₀ : ℝ) (p : ℝ → Prop),
    (∀ᵐ σ, p σ) ↔ ∀ᵐ t ∂(volume.restrict (Iio 1)), p (s₀ - Real.log (1 - t))

/-- The proposition that `physicalCurve x s₀` is measurable up to a null set on `(-∞, 1)` when the
curve `x` in `X` is measurable up to a null set. -/
def PhysicalCurveMeasurable : Prop :=
  ∀ (s₀ : ℝ) (x : ℝ → X), AEStronglyMeasurable x volume →
    AEStronglyMeasurable (physicalCurve x s₀) (volume.restrict (Iio 1))

/-- The proposition that twenty-three propositions and a weak profile give an orbit of the
self-similar flow of the Fourier realization. The propositions are those of the modules
`NavierStokes.Unforced.Weak.StatementsSlice` and `NavierStokes.Unforced.Weak.StatementsTime` and
`GlobalRepresentative`, `TimeChangeNull` and `PhysicalCurveMeasurable`, and the weak profile is
`WeakPeriodicSimilarityProfileExists`. The orbit is a curve `w` in `X` with
`realization.F.IsOrbit (realization.rot R) w P` for some period `P` and some linear isometry `R` of
`ℝ³`. -/
def WeakOrbitOfParts : Prop :=
  PairingVelocity → VelocityWeakGradient → ZeroGradientSix → GradientFreqTr → SliceEmbedding →
  AdvectionByParts → PairingDilate → TrilinearDilate → SliceMeasurable → ScaledTestField →
  SliceIntegrand → SimilarityIdentity → PhysicalIdentity → ConstOfWeakDeriv → GoodTimes →
  BilinIntegrable → VarConstInner → VarConstGood → ContinuousVarConst → MildFromGood →
  GlobalRepresentative → TimeChangeNull → PhysicalCurveMeasurable →
  WeakPeriodicSimilarityProfileExists →
    ∃ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P

end Breakdown.WeakProfile
