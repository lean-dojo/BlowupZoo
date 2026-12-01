/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey
import PDE.Analysis.Scalar.Inequalities

/-!
# Decay of the key fields of type two

Far from the origin a key field of type two (`κ.label.1 = 0`) has decay of order one, and on a ball
a regular field is bounded with its first two derivatives.
`Breakdown.CertCell.GivenShape.typeTwoKeyDecay_of_smooth` joins the two: `TypeTwoKeySmooth` implies
`TypeTwoKeyDecay`, the bounds `C / (1 + ‖y‖)`, `C / (1 + ‖y‖)²` and `C / (1 + ‖y‖)³` for the field
and these derivatives. The far bound is
`Breakdown.CertCell.GivenShape.Internal.farBound_typeTwoKey`.
`Breakdown.CertCell.GivenShape.shapeParts_closed` uses the theorem for its field `type_two_decay`.

## Motivation

The model profile of a certificate must decay: the field like `1 / ‖y‖`, its gradient like
`1 / ‖y‖²` and its second derivative like `1 / ‖y‖³`. For a field given by shape data this is
asked of each key field (`IsKeyFieldDecay`). This module proves it for the keys of type two,
those with angular wavenumber zero, once their regularity is known. It serves the shape step
of the cell layer (question `unforced`).

## The idea

Far from the origin the key field of type two has the decay of order one in the sense of
`FarBound`: for `‖y‖ ≥ R` the field, its derivative and the Lipschitz constant of its
derivative near `y` are at most `M / ‖y‖`, `M / ‖y‖²`, `M / ‖y‖³`. On the ball of radius `R`
a key field that is continuously differentiable with a Lipschitz gradient is bounded with
its first two derivatives by some `C₀`. An elementary inequality joins the two regions: a
quantity that is at most `C₀` for `r ≤ R` and at most `M / r^k` for `r ≥ R`, with `R ≥ 2` and
`k ≤ 3`, is at most `max(|C₀| (1 + R)³, 8 M) / (1 + r)^k` for all `r ≥ 0`.

## Main results

* **all** `Breakdown.CertCell.GivenShape.typeTwoKeyDecay_of_smooth`: `TypeTwoKeySmooth`
  implies `TypeTwoKeyDecay`: for valid shape parameters and field data and a key `κ` in
  `D.keys` with `κ.label.1 = 0`, the field `f = keyVector P κ (D.amp κ) σ` satisfies
  `‖f y‖ ≤ C / (1 + ‖y‖)`, `‖Df y‖ ≤ C / (1 + ‖y‖)²` and `‖D²f y‖ ≤ C / (1 + ‖y‖)³`.

## Relations

The far bound is `Breakdown.CertCell.GivenShape.Internal.farBound_typeTwoKey` of
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey`, and the bound on a ball is
`Breakdown.CertCell.GivenShape.IsKeyFieldSmooth.bounded_on_ball` of
`NavierStokes.Unforced.CertCell.ShapeDecayNear`. The theorem gives the field `type_two_decay`
of `Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

The module uses the shared lemmas `PDE.Analysis.le_max_div_one_add_pow` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

`TypeTwoKeySmooth` is a hypothesis of the theorem; the library proves it
(`Breakdown.CertCell.GivenShape.typeTwoKeySmooth_closed`).
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

/-- `TypeTwoKeySmooth` implies `TypeTwoKeyDecay`: the key fields with `κ.label.1 = 0` decay with
their first two derivatives. For valid shape parameters `P`, valid field data `D` and such a key `κ`
in `D.keys`, the field `f = keyVector P κ (D.amp κ) σ` satisfies `‖f y‖ ≤ C / (1 + ‖y‖)`,
`‖Df y‖ ≤ C / (1 + ‖y‖)²` and `‖D²f y‖ ≤ C / (1 + ‖y‖)³` with some `C`. The hypothesis says that
these fields satisfy `IsKeyFieldSmooth`. -/
theorem typeTwoKeyDecay_of_smooth (hs : TypeTwoKeySmooth) : TypeTwoKeyDecay := by
  intro P D κ σ hP hD hκ h0
  obtain ⟨M, R, hM, hR, hfar⟩ := (Internal.farBound_typeTwoKey P hP D hD κ hκ h0 σ).bounds_one
  obtain ⟨C0, hC0⟩ := (hs P D κ σ hP hD hκ h0).bounded_on_ball R
  refine ⟨⟨max (|C0| * (1 + R) ^ 3) (8 * M), fun y => ⟨?_, ?_, ?_⟩⟩⟩
  · have h := le_max_div_one_add_pow (k := 1) (M := M) hR (norm_nonneg y) (norm_nonneg _) (by norm_num)
      (fun h => (hC0 y h).1) (fun h => by rw [pow_one]; exact (hfar y h).1)
    rwa [pow_one] at h
  · exact le_max_div_one_add_pow (k := 2) (M := M) hR (norm_nonneg y) (norm_nonneg _) (by norm_num)
      (fun h => (hC0 y h).2.1) (fun h => (hfar y h).2.1)
  · exact le_max_div_one_add_pow (k := 3) (M := M) hR (norm_nonneg y) (norm_nonneg _) (by norm_num)
      (fun h => (hC0 y h).2.2) (fun h => (hfar y h).2.2)

end GivenShape

end CertCell

end Breakdown
