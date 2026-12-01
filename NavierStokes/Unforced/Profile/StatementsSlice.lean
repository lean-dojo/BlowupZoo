/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Profile.StatementsField

/-!
# A similarity profile, and three statements on its time slices

The hypothesis `Breakdown.PeriodicSimilarityProfileExists` bundles a profile with its period and its
isometry, and most of the step from a profile to an orbit needs only the profile.
`Breakdown.IsSimilarityProfile` names this part: `W` and `q` are smooth,
`SimilarityResidual W q = 0` and `div W = 0` everywhere, `‖∇ʲW(s, y)‖ ≤ C/(1 + |y|)^(j+1)` for
`j ≤ 2` and `‖∇q(s, y)‖ ≤ C/(1 + |y|)³`. Three statements on the time slices `W(s)` follow, among
them `Breakdown.SliceDecay`, and `NavierStokes.Unforced.Profile.Slice` and
`NavierStokes.Unforced.Profile.SliceContinuity` prove them.

## Motivation

The hypothesis `Breakdown.PeriodicSimilarityProfileExists` bundles a profile with its period
and its isometry. Most of the proof needs only the part without the period: a smooth solution
of the self-similar equations with decay. This module names that part and states three
properties of its time slices. It serves step 1 of the chain, from a profile to an orbit
(question `unforced`). The chains space, torus, weak, cell and fractional reach the module.

## The idea

`IsSimilarityProfile W q C` asks that `W` and `q` are smooth in `(s, y)`, that
`∂ₛW + ½ W + ½ (y·∇)W - ΔW + (W·∇)W + ∇q = 0` and `div W = 0` at every point, and that
`‖∇ʲW(s, y)‖ ≤ C/(1 + |y|)^(j+1)` for `j = 0, 1, 2` and `‖∇q(s, y)‖ ≤ C/(1 + |y|)³`, with
derivatives in `y` and one constant for all `s`. The three statements say: each slice `W(s)`
is a decay field; the combination `∂ₛW + ½ W + ½ (y·∇)W` is bounded by `K/(1 + |y|)³`; and
`s ↦ W(s)` is continuous in the norm `‖∇·‖_{L²}`.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.IsSimilarityProfile`: the structure described above, with the
  fields `smooth`, `smooth_pressure`, `residual`, `div`, `decay` and `decay_pressure`.
* **definition** `Breakdown.SliceDecay`: for every similarity profile and every `s`, `W(s)` is
  a decay field.
* **definition** `Breakdown.SimilarityDerivBound`: for every similarity profile there is `K`
  with `‖∂ₛW + ½ W + ½ (y·∇)W‖ ≤ K/(1 + ‖y‖)³` at every `(s, y)`.
* **definition** `Breakdown.SliceGradientContinuous`: for every similarity profile and every
  `s₀`, `∫ ∑ᵢ ‖∂ᵢ(W(s) - W(s₀))‖² → 0` as `s → s₀`.
* **general lemma** `Breakdown.profile_const_nonneg`, in the last section of the file: basic facts
  that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Profile.StatementsField`; the residual
`Breakdown.SimilarityResidual` is defined in `NavierStokes.Unforced.Defs`.
`NavierStokes.Unforced.Profile.Slice` and `NavierStokes.Unforced.Profile.SliceContinuity` prove
the three statements. `Breakdown.IsSimilarityProfile` is used in 22 modules, among them
`NavierStokes.Unforced.Torus.StatementsApprox`.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only states and
defines. No similarity profile is constructed in the library. -/

@[expose] public section

open scoped ContDiff
open MeasureTheory Set Real

noncomputable section

namespace Breakdown

/-- A similarity profile: a smooth solution `(W, q)` of the self-similar equations with decay. `W`
and `q` are smooth in `(s, y)`, `SimilarityResidual W q s y = 0` and `divergenceAt (W s) y = 0` at
every point, `‖∇ʲW(s, y)‖ ≤ C/(1 + ‖y‖)^(j+1)` for `j ≤ 2` and `‖∇q(s, y)‖ ≤ C/(1 + ‖y‖)³`, with
derivatives in `y` and one constant `C` for all `s`. It is the hypothesis
`Breakdown.PeriodicSimilarityProfileExists` without the period, the isometry and the condition that
`W` is not zero, and `Breakdown.SliceDecay`, `Breakdown.PhysicalMild` and
`Breakdown.EmbeddedProfileOrbit` are stated for such a pair. -/
structure IsSimilarityProfile (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Space => W z.1 z.2)
  smooth_pressure : ContDiff ℝ ∞ (fun z : ℝ × Space => q z.1 z.2)
  residual : ∀ s y, SimilarityResidual W q s y = 0
  div : ∀ s y, divergenceAt (W s) y = 0
  decay : ∀ s y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W s) y‖ ≤ C / (1 + ‖y‖) ^ (j + 1)
  decay_pressure : ∀ s y, ‖fderiv ℝ (q s) y‖ ≤ C / (1 + ‖y‖) ^ 3

/-- The proposition that for every similarity profile `W` and every `s`, `W s` is a decay field. -/
def SliceDecay : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s, IsDecayField (W s)

/-- The proposition that for every similarity profile `W` there is `K` with
`‖∂ₛW + ½ W + ½ (y·∇)W‖ ≤ K/(1 + ‖y‖)³` at every `(s, y)`. -/
def SimilarityDerivBound : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∃ K : ℝ, ∀ s y, ‖deriv (fun σ => W σ y) s + (1 / 2 : ℝ) • W s y
      + (1 / 2 : ℝ) • fderiv ℝ (W s) y y‖ ≤ K / (1 + ‖y‖) ^ 3

/-- The proposition that for every similarity profile `W` and every `s₀`,
`∫ ∑ᵢ ‖∂ᵢ(W(s) - W(s₀))‖² → 0` as `s → s₀`. -/
def SliceGradientContinuous : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (C : ℝ), IsSimilarityProfile W q C →
    ∀ s₀, Filter.Tendsto
      (fun s => ∫ y, ∑ i : Fin 3, ‖fderiv ℝ (W s - W s₀) y (unitVector i)‖ ^ 2)
      (nhds s₀) (nhds 0)

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff in
/-- If `W`, `q` and `C` satisfy `IsSimilarityProfile W q C`, then `0 ≤ C`. The decay bound of order
zero at `s = 0`, `y = 0` reads `‖W 0 0‖ ≤ C`. -/
theorem profile_const_nonneg {W : ℝ → Space → Space} {q : ℝ → Space → ℝ} {C : ℝ}
    (hW : IsSimilarityProfile W q C) : 0 ≤ C := by
  have h := hW.decay 0 0 0 (by norm_num)
  have h' : ‖W 0 0‖ ≤ C := by simpa using h
  exact (norm_nonneg _).trans h'

end Breakdown
