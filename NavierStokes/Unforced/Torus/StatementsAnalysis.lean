/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.Mild
public import PDE.Analysis.Complex.Definitions

/-!
# Statements of the analysis on the torus: kernel bound, uniqueness, trilinear bound

Three facts about the bilinear kernel of `V` are stated as propositions, so that the modules that
prove them and those that use them do not import each other. The central one is
`Breakdown.Periodic.KernelSharpBound`: there is `C > 0` with `‖kernel τ‖ ≤ C τ^(-3/4)` for all
`0 < τ ≤ 1`. `Breakdown.Periodic.MildUniqueness` says that mild solutions on `[a, b)` and on
`[a, b]` with the same value at `a` agree on `[a, b)`, and `Breakdown.Periodic.TrilinearBound` is
the estimate behind the kernel bound. `NavierStokes.Unforced.Torus.KernelBound`,
`NavierStokes.Unforced.Torus.Unique` and `NavierStokes.Unforced.Torus.Trilinear` prove them.

## Motivation

The chain `torus` treats mild solutions in the space `V` of the torus (question `unforced`).
This module states three facts about the bilinear kernel of `V` as propositions, so that the
modules that prove them and the modules that use them do not import each other.

## The idea

The kernel `kernel τ` of `V` is the heat flow for the time `τ` applied to the projected
advection term. `KernelSharpBound` is the smoothing bound `‖kernel τ‖ ≤ C τ^(-3/4)` for
`0 < τ ≤ 1`; it makes the Duhamel integral converge and is the hypothesis under which the
space `V` becomes a frame for the transfer argument. `TrilinearBound` is the estimate of the
advection coefficients tested against a sequence `φ`, by the norms of `u` and `v` in `V` and
the fourth roots of `∑ ‖φ k‖²` and `∑ weight k ‖φ k‖²`; the kernel bound follows from it.
`MildUniqueness` says that two mild solutions with the same value at the initial time agree.

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.KernelSharpBound`: there is `C > 0` with
  `‖kernel τ‖ ≤ C τ^(-3/4)` for all `0 < τ ≤ 1`.
* **definition** `Breakdown.Periodic.MildUniqueness`: if `u` is a mild solution on `[a, b)`,
  `v` is a mild solution on `[a, b]` and `u a = v a`, then `u = v` on `[a, b)`.
* **definition** `Breakdown.Periodic.TrilinearBound`: there is `C > 0` such that for all `u`,
  `v` in `V` and all absolutely summable `φ` with `∑ weight k ‖φ k‖²` finite,
  `|∑ₖ ⟨φ k, advCoef u v k⟩| ≤ C ‖u‖ ‖v‖ (∑ ‖φ k‖²)^(1/4) (∑ weight k ‖φ k‖²)^(1/4)`.

## Relations

The module uses the mild solutions of `NavierStokes.Unforced.Torus.Mild`. The propositions are
proved by `Breakdown.Periodic.trilinearBound` of `NavierStokes.Unforced.Torus.Trilinear`, by
`Breakdown.Periodic.kernelSharpBound` of `NavierStokes.Unforced.Torus.KernelBound` and by
`Breakdown.Periodic.mildUniqueness` of `NavierStokes.Unforced.Torus.Unique`.
`Breakdown.Periodic.stepFrame` of `NavierStokes.Unforced.Torus.StatementsSteps` takes
`KernelSharpBound` as an argument.

## What stays open

The module proves nothing. Each proposition is a statement to be proved by the module named
above.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

/-- The proposition that there is `C > 0` with `‖kernel τ‖ ≤ C τ^(-3/4)` for all `0 < τ ≤ 1`. Here
`kernel τ` is the bilinear term of the mild equation on the torus, a bounded bilinear map on `V`. -/
def KernelSharpBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ‖kernel τ‖ ≤ C * τ ^ (-(3 / 4 : ℝ))

/-- The proposition that if `u` is a mild solution on `[a, b)`, `v` is a mild solution on `[a, b]`
and `u a = v a`, then `u = v` on `[a, b)`. Here `u` and `v` are curves in `V`, the function space of
the torus. -/
def MildUniqueness : Prop :=
  ∀ (u v : ℝ → V) (a b : ℝ), IsMildOn u a b → IsMildOnIcc v a b → u a = v a → EqOn u v (Ico a b)

/-- The proposition that there is `C > 0` with `|∑ₖ ⟨φ k, advCoef u v k⟩| ≤ C ‖u‖ ‖v‖ (∑ ‖φ
k‖²)^(1/4) (∑ weight k ‖φ k‖²)^(1/4)`. The bound is asked for all `u`, `v` in `V` and all
`φ : Lattice → Coef` with `∑ ‖φ k‖` and `∑ weight k ‖φ k‖²` finite. -/
def TrilinearBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (u v : V) (φ : Lattice → Coef),
    Summable (fun k => ‖φ k‖) → Summable (fun k => weight k * ‖φ k‖ ^ 2) →
    ‖∑' k, inner ℂ (φ k) (advCoef u v k)‖ ≤
      C * ‖u‖ * ‖v‖ * (∑' k, ‖φ k‖ ^ 2) ^ (1 / 4 : ℝ) * (∑' k, weight k * ‖φ k‖ ^ 2) ^ (1 / 4 : ℝ)

end Breakdown.Periodic
