/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBoundEps
public import NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBoundMu

/-!
# The pointwise bound of all rest terms of a mode

## Motivation

The rest term `modeRest` of the split density is the sum of the base density and of the rest
terms of the two kinds of weights, and each part has a bound by squared mode amplitudes. This
module adds the three bounds into the one that the `L¹` convergence of the rest terms uses, in
the limit passage of the coercive chain and of the cell chain (question `unforced`).

## The idea

A rest bound for a family of terms says: the sum over the modes of the absolute values is at
most `K` times the sum `A(v)` of the squared amplitudes, and the sum of the absolute changes
from `v` to `u` is at most `K (1 + 1/t) D(u, v) + K t A(v)` for every `t > 0`, with `D` the sum
of the squared amplitudes of the differences. Rest bounds add up. The base density, the rest
term of the weight `epsW` and the rest term of the weight `muW` each have one, and `modeRest`
is their sum.

## Main results

* **all** `Breakdown.Coercive.Internal.DensityPassageRestBound.rest_pointwise_bound`: for
  admissible mode weights, a profile `W` that is twice continuously differentiable, periodic
  and decays, a bounded weight and fields `(v, G, H)`, there is `K ≥ 0` such that at every
  time and point `Σ_ι |modeRest(v) ι| ≤ K A(v)` and, for all `t > 0` and all `(u, Gu, Hu)`,
  `Σ_ι |modeRest(u) ι - modeRest(v) ι| ≤ K (1 + 1/t) D(u, v) + K t A(v)`. Here `A` and `D` are
  the sums over the modes of the squared amplitudes of the second derivative, the gradient of
  the curl, the gradient, the curl and the velocity divided by `1 + |y|`, for `v` and for the
  differences of the modes of `u` and `v`.

The module has this one declaration.

## Relations

The theorem unfolds `Breakdown.Coercive.Internal.DensityPassageRestBound.IsRestBound` for the
sum of `Breakdown.Coercive.Internal.DensityPassageRestBound.base_bound`,
`Breakdown.Coercive.Internal.DensityPassageRestBound.epsRest_bound` and
`Breakdown.Coercive.Internal.DensityPassageRestBound.muRest_bound`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassageRest` restates it with its own names for the
two sums and integrates it.

## What stays open

Nothing beyond the hypotheses on the weights and on the profile, which are part of the
statement.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.DensityPassageRestBound

theorem rest_pointwise_bound {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ}
    (hA : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio)
    (hWs : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2)) (hWp : IsTimePeriodic W)
    (hWdec : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwB : ∃ B, ∀ y, w y ≤ B) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ σ y, ∑' ι : ℤ × ℤ, ENNReal.ofReal (|modeRest m w W v G H ι σ y|)
        ≤ ENNReal.ofReal K * ∑' ι : ℤ × ℤ, ENNReal.ofReal (cnormSq (modeSecondDeriv ι H σ y)
          + cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y)) + cnormSq (modeGrad ι G σ y)
          + cnormSq (curlOfGrad (modeGrad ι G σ y)) + cnormSq (modeVel ι v σ y) / (1 + ‖y‖) ^ 2)) ∧
      ∀ t : ℝ, 0 < t → ∀ (u : ℝ → Space → Space) (Gu : ℝ → Space → (Space →L[ℝ] Space))
        (Hu : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) σ y,
        ∑' ι : ℤ × ℤ, ENNReal.ofReal (|modeRest m w W u Gu Hu ι σ y - modeRest m w W v G H ι σ y|)
          ≤ ENNReal.ofReal (K * (1 + 1 / t)) * ∑' ι : ℤ × ℤ, ENNReal.ofReal
              (cnormSq (modeSecondDeriv ι Hu σ y - modeSecondDeriv ι H σ y)
              + cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι Hu σ y) - curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))
              + cnormSq (modeGrad ι Gu σ y - modeGrad ι G σ y)
              + cnormSq (curlOfGrad (modeGrad ι Gu σ y) - curlOfGrad (modeGrad ι G σ y))
              + cnormSq (modeVel ι u σ y - modeVel ι v σ y) / (1 + ‖y‖) ^ 2)
            + ENNReal.ofReal (K * t) * ∑' ι : ℤ × ℤ, ENNReal.ofReal (cnormSq (modeSecondDeriv ι H σ y)
              + cnormSq (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y)) + cnormSq (modeGrad ι G σ y)
              + cnormSq (curlOfGrad (modeGrad ι G σ y)) + cnormSq (modeVel ι v σ y) / (1 + ‖y‖) ^ 2) :=
  ((base_bound hA hwB v G H).add (epsRest_bound hA hWs hWp hWdec v G H)).add (muRest_bound hA hWs hWdec v G H)

end Internal.DensityPassageRestBound

end Coercive

end Breakdown
