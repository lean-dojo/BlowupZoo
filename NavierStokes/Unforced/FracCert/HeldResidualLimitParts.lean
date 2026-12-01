/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldStateLimitBParts

/-!
# Statement of the local strong convergence of a bounded sequence of second order fields

## Motivation

The limit of held solutions along a sequence of parameters uses that the fields converge
strongly on every ball, along a subsequence. This module states that fact as a
proposition. It serves the analogue with fractional dissipation of the step "a
certificate gives a weak profile" (question `unforced`).

## The idea

The fields `uₙ` are second order fields with `∫ |Gₙ|² + ∫ |Δuₙ|² ≤ B`. By Hardy's
inequality the fields `|y|⁻¹ uₙ` are bounded in `L²`; they are assumed to converge weakly
to `w₀`. The statement is a compactness theorem of Rellich type: the bound on the
gradients gives strong convergence in `L²` on balls, and the limit is the field
`|y| w₀`.

## Main results

The module has only one definition.

* **definition** `Breakdown.SteadyCert.LocalStrongSubseqStatement`: for second order fields
  `(uₙ, Gₙ, Hₙ)` with `∫ entrySq (Gₙ y) + ∫ |secondTrace (Hₙ y)|² ≤ B`, a field `w₀` in `L²`
  and weak convergence of `|y|⁻¹ uₙ` to `w₀` against every `L²` field, there is a
  subsequence with `∫_{|y| < r} |uₙ - |y| w₀|² → 0` for every `r`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.HeldStateLimitBParts`. The proposition
is proved by `Breakdown.SteadyCert.localStrongSubseq` in
`NavierStokes.Unforced.FracCert.HeldResidualLimit`, which uses it for
`Breakdown.SteadyCert.heldResidualLimit_holds`.

## What stays open

Nothing is proved here: the module has one definition.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

def LocalStrongSubseqStatement : Prop :=
  ∀ (m : ℕ) (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
    (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (w₀ : Space → Space) (B : ℝ),
    (∀ n, IsSecondOrderField m (u n) (G n) (H n)) →
    (∀ n, (∫ y, entrySq (G n y)) + (∫ y, ‖secondTrace (H n y)‖ ^ 2) ≤ B) → MemLp w₀ 2 volume →
    (∀ g : Space → Space, MemLp g 2 volume →
      Filter.Tendsto (fun n => ∫ y, inner ℝ (‖y‖⁻¹ • u n y) (g y)) Filter.atTop
        (nhds (∫ y, inner ℝ (w₀ y) (g y)))) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℝ,
      Filter.Tendsto (fun n => ∫ y in Metric.ball (0 : Space) r, ‖u (φ n) y - ‖y‖ • w₀ y‖ ^ 2)
        Filter.atTop (nhds 0)

end SteadyCert

end Breakdown
