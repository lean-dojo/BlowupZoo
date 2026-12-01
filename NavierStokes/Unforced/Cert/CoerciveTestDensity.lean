/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes

/-!
# Two density statements for test fields on one period of time

Two density facts let the proofs pass from test fields to square integrable fields over one period,
and they are stated here as propositions. `Breakdown.Coercive.GradSolenoidalDensityHolds` says that
a square integrable, time periodic field that is orthogonal to all gradients of test potentials and
all divergence-free test fields vanishes almost everywhere.
`Breakdown.Coercive.CurlGraphDensityHolds` says that a solenoidal part of a `C¹`, time periodic
field of bounded support in space is a limit of test fields whose curls converge to the curl of the
field. `NavierStokes.Unforced.Cert.CoerciveTestDensityProof` proves the first and
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurl` the second.

## Motivation

The construction of the solenoidal part and the splitting of pairings need to pass from test
fields to square integrable fields. This module states the two density facts that are used.
It serves the coercive estimate of a certificate (question `unforced`); the chains coercive,
cell and fractional reach it.

## The idea

The first statement is the Helmholtz decomposition in weak form: a square integrable field of
period one in time that is orthogonal to all gradients of test potentials and to all
divergence-free test fields vanishes almost everywhere. So gradients and divergence-free test
fields together span a dense subspace of `L²` over one period. The second statement concerns
the graph of the curl. Let `F` be continuously differentiable, periodic in time and supported
in a ball of space, with solenoidal part `Q`. Then there are divergence-free test fields `ψₙ`
with `ψₙ → Q` and `curl ψₙ → curl F` in `L²` over one period. In words: the solenoidal part
has the curl of `F`, and it can be approximated together with its curl.

## Main results

The module has two definitions, both propositions, and no theorem.

* **definition** `Breakdown.Coercive.GradSolenoidalDensityHolds`: for every measurable,
  periodic, square integrable `X`, if the integral over one period of `X·∇q` vanishes for
  every periodic test potential `q` and that of `X·ψ` vanishes for every periodic test field
  `ψ`, then `X = 0` almost everywhere.
* **definition** `Breakdown.Coercive.CurlGraphDensityHolds`: for `F` of class `C¹` in
  `(σ, y)`, periodic, zero for `|y| > R`, and a solenoidal part `Q` of `F`, there is a
  sequence of periodic test fields `ψₙ` such that the integrals over one period of
  `|ψₙ - Q|²` and of `|curl ψₙ - curl F|²` tend to zero.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveNodes` for
`Breakdown.Coercive.IsSolenoidalPartOf`. `Breakdown.Coercive.gradSolenoidalDensityHolds_proof`
of `NavierStokes.Unforced.Cert.CoerciveTestDensityProof` proves the first proposition and
`Breakdown.Coercive.curlGraphDensityHolds_proof` of
`NavierStokes.Unforced.Cert.CoerciveTestDensityCurl` the second. The first is a hypothesis of
`Breakdown.Coercive.solenoidalModeHolds_of`; the second is used in
`NavierStokes.Unforced.Cert.CoercivePairingSplit`.

## What stays open

Nothing is proved here: the two definitions are propositions. The modules named under
Relations prove them.
-/

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

/-- The proposition that a measurable, periodic, square integrable `X` is zero almost everywhere if
two families of integrals over one period vanish. They are the integrals of `X·∇q` for every
periodic test potential `q` and of `X·ψ` for every periodic test field `ψ`. A periodic test field is
smooth, of period one in time, zero for large `|y|` and divergence free. -/
def GradSolenoidalDensityHolds : Prop :=
  ∀ X : ℝ → Space → Space, AEStronglyMeasurable (fun z : ℝ × Space => X z.1 z.2) volume →
    IsTimePeriodic X → periodLIntegral (fun σ y => ‖X σ y‖ ^ 2) < ⊤ →
    (∀ q, IsPeriodicTestPotential q →
      ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y) (gradientAt (q σ) y) = 0) →
    (∀ ψ, IsPeriodicTestField ψ → ∫ σ in Set.Icc (0 : ℝ) 1, ∫ y, inner ℝ (X σ y) (ψ σ y) = 0) →
    ∀ᵐ z : ℝ × Space, X z.1 z.2 = 0

/-- The proposition that a solenoidal part `Q` of `F` is a limit of periodic test fields `ψₙ` whose
curls tend to the curl of `F`. Here `F` is of class `C¹` in `(σ, y)`, periodic and zero for
`|y| > R`, `Q` satisfies `IsSolenoidalPartOf F Q`, and the limits mean that the integrals over one
period of `|ψₙ - Q|²` and of `|curl ψₙ - curl F|²` tend to zero. -/
def CurlGraphDensityHolds : Prop :=
  ∀ F Q : ℝ → Space → Space, ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2) → IsTimePeriodic F →
    (∃ R, ∀ σ y, R < ‖y‖ → F σ y = 0) → IsSolenoidalPartOf F Q →
    ∃ ψ : ℕ → ℝ → Space → Space, (∀ n, IsPeriodicTestField (ψ n)) ∧
      Filter.Tendsto (fun n => periodLIntegral (fun σ y => ‖ψ n σ y - Q σ y‖ ^ 2))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n => periodLIntegral (fun σ y =>
          ‖curlVec (fderiv ℝ (ψ n σ) y) - curlVec (fderiv ℝ (F σ) y)‖ ^ 2))
        Filter.atTop (nhds 0)

end Coercive

end Breakdown
