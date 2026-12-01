/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusStepApprox
public import NavierStokes.Unforced.Torus.ApproxSizes

/-!
# The cut-off field in self-similar coordinates and the statement that it is close to the profile

## Motivation

The comparison of the approximate pieces with the pieces of the orbit needs one fact about
the cutoff: in self-similar coordinates the cut-off field is close to the profile, because
the cutoff acts far out. This module defines the rescaled field and states the fact. It
serves the analogue with fractional dissipation of the construction on the torus
(question `unforced`).

## The idea

For a length `ℓ > 0` the field `fracCutAt α a U T t ℓ` is the cut-off field at the time `t`
in the coordinates `y = (x - c)/ℓ^(1/(2α))`, multiplied by `ℓ^(1 - 1/(2α))`. With `ℓ = T - t`
these are the self-similar coordinates, in which the self-similar solution is the turned
profile. The proposition has two parts. The gradient of the difference between the turned
profile and this field is small in `L²` when `T - t` is small. The `L²` norm of the field
itself may grow, but at most like a power of `T - t`.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.fracCutAt`: the field
  `y ↦ ℓ^(1 - 1/(2α)) fracApproxField α a U T t (c + ℓ^(1/(2α)) y)`.
* **definition** `Breakdown.Periodic.FracCutoffClose`: for every rotating profile with
  viscosity one: for every `η > 0` there is `ℓ₀ > 0` such that for `0 < T ≤ 1`, `0 ≤ t < T`
  and `T - t < ℓ₀`, `∫ |∇(W - fracCutAt α a U T t (T - t))|² ≤ η`, where `W` is the slice of
  the profile at the self-similar time; and there is `K` with
  `∫ |fracCutAt α a U T t (T - t)|² ≤ K (T - t)^(-(5 - 4α)/(2α))`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StTorusStepApprox` and
`NavierStokes.Unforced.Torus.ApproxSizes` (for the gradient energy).
`NavierStokes.Unforced.Frac.TorusCutoffGrad` and `NavierStokes.Unforced.Frac.TorusCutoffMass`
work on the two parts, `NavierStokes.Unforced.Frac.TorusBlowupExports` closes the proposition,
and `Breakdown.Periodic.fracApproxClose` takes it as a hypothesis.

## What stays open

Nothing is proved here: the module has definitions only.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

def fracCutAt (α a : ℝ) (U : Space → Space) (T t ℓ : ℝ) (y : Space) : Space :=
  ℓ ^ (1 - 1 / (2 * α)) • fracApproxField α a U T t (center + ℓ ^ (1 / (2 * α)) • y)

def FracCutoffClose (α : ℝ) : Prop :=
  ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P →
    (∀ η : ℝ, 0 < η → ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T → T - t < ℓ₀ →
      gradEnergy (rotatingSlice a U (similarityTime T t) - fracCutAt α a U T t (T - t)) ≤ η) ∧
    ∃ K : ℝ, ∀ T t : ℝ, 0 < T → T ≤ 1 → 0 ≤ t → t < T →
      ∫ y, ‖fracCutAt α a U T t (T - t) y‖ ^ 2 ≤ K * (T - t) ^ (-((5 - 4 * α) / (2 * α)))

end Breakdown.Periodic
