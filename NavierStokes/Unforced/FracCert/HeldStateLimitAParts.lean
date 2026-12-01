/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.HeldLimitParts

/-!
# Statements of the pairing limits of the cross terms and of the defect

## Motivation

The residual of a weak limit of held solutions is shown to be orthogonal to solenoidal
fields term by term. This module states the limits of two of the terms as propositions:
the cross terms between the profile and the perturbation, and the defect of the profile.
It serves the analogue with fractional dissipation of the step "a certificate gives a
weak profile" (question `unforced`).

## The idea

The parameters `pₙ` converge to `q` in the box. The perturbations `uₙ` are second order
fields of bounded energy whose gradients converge weakly in `L²` and which converge in
`L²` on every ball to a second order field `u₀`. The cross terms are
`(∇W_p)u + (∇u)W_p + (∇u)u`. Both statements say that the pairing with a fixed
solenoidal `L²` field converges to the pairing of the limit object.

## Main results

The module has only definitions: two propositions.

* **definition** `Breakdown.SteadyCert.CrossPairingLimitStatement`: under the convergences
  above, for every solenoidal `L²` field `ζ` the integrals
  `∫ (d.gradProfile pₙ (uₙ) + Gₙ (d.profile pₙ) + Gₙ (uₙ)) · ζ` converge to the same
  integral with `q`, `u₀`, `G₀`.
* **definition** `Breakdown.SteadyCert.DefectPairingLimitStatement`: for `pₙ → q` in the
  box and every solenoidal `L²` field `ζ`, `∫ d.defect α pₙ · ζ → ∫ d.defect α q · ζ`.

## Relations

The module imports `NavierStokes.Unforced.FracCert.HeldLimitParts`. The propositions are
proved by `Breakdown.SteadyCert.crossPairingLimit_of` and
`Breakdown.SteadyCert.defectPairingLimit_of`, and
`NavierStokes.Unforced.FracCert.HeldResidualLimit` uses both.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace SteadyCert

def CrossPairingLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ (u : ℕ → Space → Space) (G : ℕ → Space → (Space →L[ℝ] Space))
        (H : ℕ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (u₀ : Space → Space)
        (G₀ : Space → (Space →L[ℝ] Space)) (H₀ : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (B : ℝ),
        (∀ n, IsSecondOrderField d.order (u n) (G n) (H n)) → IsSecondOrderField d.order u₀ G₀ H₀ →
        (∀ n, d.energy (G n) (H n) ≤ B) →
        (∀ E : Space → (Space →L[ℝ] Space), AEStronglyMeasurable E volume →
          Integrable (fun y => entrySq (E y)) →
          Filter.Tendsto (fun n => ∫ y, entryInner (G n y) (E y)) Filter.atTop
            (nhds (∫ y, entryInner (G₀ y) (E y)))) →
        (∀ r : ℝ, Filter.Tendsto (fun n => ∫ y in Metric.ball (0 : Space) r, ‖u n y - u₀ y‖ ^ 2)
          Filter.atTop (nhds 0)) →
        ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
          Filter.Tendsto (fun n => ∫ y, inner ℝ
            (d.gradProfile (p n) y (u n y) + G n y (d.profile (p n) y) + G n y (u n y)) (ζ y))
            Filter.atTop
            (nhds (∫ y, inner ℝ (d.gradProfile q y (u₀ y) + G₀ y (d.profile q y) + G₀ y (u₀ y)) (ζ y)))

def DefectPairingLimitStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ {k N : ℕ} (d : FracCertData k N), IsFracCert α d →
    ∀ (p : ℕ → Fin k → ℝ) (q : Fin k → ℝ), (∀ n, p n ∈ box d.radius) → q ∈ box d.radius →
      Filter.Tendsto p Filter.atTop (nhds q) →
      ∀ ζ : Space → Space, IsSolenoidalL2 ζ →
        Filter.Tendsto (fun n => ∫ y, inner ℝ (d.defect α (p n) y) (ζ y)) Filter.atTop
          (nhds (∫ y, inner ℝ (d.defect α q y) (ζ y)))

end SteadyCert

end Breakdown
