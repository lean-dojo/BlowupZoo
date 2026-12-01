/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit
public import PDE.Analysis.Topology.Series

/-!
# Lower semicontinuity of the positive side of the split density

The passage from smooth perturbations to all perturbations applies Fatou's lemma to the positive
side of the split lower bound, at each `(σ, y)` a series of nonnegative terms.
`Breakdown.Coercive.Internal.DensityPassage.splitLeft_le_liminf` shows that if every term converges
there, `splitLeft` of the limits is at most the lower limit of `splitLeft` of the sequences, with
the block term zero. `NavierStokes.Unforced.Cert.CoerciveDensityPassage` and the two passages for
piece weights use it.

## Motivation

The limit passage from smooth perturbations to all perturbations uses Fatou's lemma on the
positive side of the split lower bound, so the positive side of the limit has to be at most
the lower limit of the positive sides, at each time and point. This module proves this
pointwise statement, for the coercive chain and the cell chain (question `unforced`).

## The idea

The positive side at a time and a point is `Σ_ι Pos⁺ + Σ_ι Rest⁺ + J⁺`, a sum over the modes of
nonnegative terms plus one nonnegative term (`splitLeft` with the block term zero). If each
term converges, the sum of the limits is at most the lower limit of the sums: this is Fatou's
lemma for the counting measure on the modes. The positive part is a continuous function, so
the convergence of `Pos`, `Rest` and `J` gives the convergence of their positive parts.

## Main results

* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.splitLeft_le_liminf`: if at a time
  `σ` and a point `y` the sequences `Posₙ ι` and `Restₙ ι` converge for every mode `ι` and `Jₙ`
  converges, then `splitLeft` of the limits is at most the lower limit of `splitLeft` of the
  sequences.
* **general lemma** `Breakdown.Coercive.Internal.DensityPassage.splitLeft_eq`: `splitLeft` with the
  block term zero, written as one sum over the modes plus the term of `J`.

## Relations

`Breakdown.Coercive.splitLeft` is defined in
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageLimit`.
`NavierStokes.Unforced.Cert.CoerciveDensityPassage`,
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequence` and
`NavierStokes.Unforced.Cert.ExtendedCoercivePieceDensityPassage` use `splitLeft_le_liminf`. In
the first of them its conclusion is the lower limit hypothesis of
`Breakdown.Coercive.Internal.PassageLimit.isSplitLowerBound_of_liminf`.

The module uses the shared lemmas `PDE.Analysis.tsum_add_le_liminf` of
`PDE.Analysis.Topology.Series`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.DensityPassage

/-- `splitLeft` with the block term zero, written as one sum over the modes plus the term of `J`.
That is, `splitLeft Pos Rest 0 J σ y = ∑ ι, (ofReal (Pos σ y ι) + ofReal (Rest σ y ι)) + ofReal (J σ
y)` in `[0, ∞]`, where `ofReal` is `ENNReal.ofReal`. -/
theorem splitLeft_eq (Pos Rest : ℝ → Space → ℤ × ℤ → ℝ) (J : ℝ → Space → ℝ) (σ : ℝ) (y : Space) :
    splitLeft Pos Rest (fun _ _ => 0) J σ y =
      (∑' ι, (ENNReal.ofReal (Pos σ y ι) + ENNReal.ofReal (Rest σ y ι))) + ENNReal.ofReal (J σ y) := by
  simp only [splitLeft, ENNReal.ofReal_zero, add_zero]
  rw [tsum_add]

/-- At a time `σ` and a point `y`, `splitLeft` of the limits is at most the lower limit of
`splitLeft` of the sequences. This holds if `Posₙ ι` and `Restₙ ι` converge for every mode `ι` and
`Jₙ` converges at `(σ, y)`, with the block term zero. -/
theorem splitLeft_le_liminf {Pos Rest : ℕ → ℝ → Space → ℤ × ℤ → ℝ} {J : ℕ → ℝ → Space → ℝ}
    {Pos₀ Rest₀ : ℝ → Space → ℤ × ℤ → ℝ} {J₀ : ℝ → Space → ℝ} {σ : ℝ} {y : Space}
    (hp : ∀ ι, Tendsto (fun n => Pos n σ y ι) atTop (𝓝 (Pos₀ σ y ι)))
    (hr : ∀ ι, Tendsto (fun n => Rest n σ y ι) atTop (𝓝 (Rest₀ σ y ι)))
    (hj : Tendsto (fun n => J n σ y) atTop (𝓝 (J₀ σ y))) :
    splitLeft Pos₀ Rest₀ (fun _ _ => 0) J₀ σ y ≤
      liminf (fun n => splitLeft (Pos n) (Rest n) (fun _ _ => 0) (J n) σ y) atTop := by
  simp only [splitLeft_eq]
  exact tsum_add_le_liminf
    (fun ι => ((ENNReal.continuous_ofReal.tendsto _).comp (hp ι)).add ((ENNReal.continuous_ofReal.tendsto _).comp (hr ι)))
    ((ENNReal.continuous_ofReal.tendsto _).comp hj)

end Internal.DensityPassage

end Coercive

end Breakdown
