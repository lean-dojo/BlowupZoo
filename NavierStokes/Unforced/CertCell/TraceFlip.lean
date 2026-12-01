/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements

/-!
# The trace formula from above and the trace formula from below under a reflection

The two formulas `upperTrace` and `lowerTrace` read a value at `z = 0` from a strip above and from a
strip below, and the reflection `z ↦ -z` turns one into the other.
`Breakdown.CertCell.Bridge.traceFlip` states it: `upperTrace (z ↦ s f(-z)) (z ↦ -(s fz(-z))) h = s ·
lowerTrace f fz h` for all `f, fz : ℝ → ℂ`, all real `h` and all complex `s`. The identity is
algebra and a change of variables, so it has no hypothesis.
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses it.

## Motivation

The cell layer reads the value of a mode on the plane `z = 0` from integrals over a strip above
the plane or below it. To use the symmetry under the flip it needs the relation between the two
formulas under `z ↦ -z`. This module proves it. It serves the bridge between the fields of a
perturbation and the cell data in the cell layer (question `unforced`).

## The idea

The two formulas are `upperTrace f fz h = -∫₀ʰ (fz(z)(1 - z/h) - f(z)/h) dz` and
`lowerTrace f fz h = ∫ (fz(z)(1 + z/h) + f(z)/h) dz` over `(-h, 0)`. If `fz` is the derivative
of `f`, an integration by parts shows that both are `f(0)`. The reflected function
`z ↦ s f(-z)` has the derivative `z ↦ -s fz(-z)`. The substitution `z ↦ -z` turns the upper
formula of the reflected pair into `s` times the lower formula of the pair `(f, fz)`. The
identity is algebra and a change of variables, so it needs no hypothesis.

## Main results

* **general lemma** `Breakdown.CertCell.Bridge.traceFlip`: the proposition `TraceFlipHolds`. For all
  `f, fz : ℝ → ℂ`, all real `h` and all complex `s`,
  `upperTrace (z ↦ s f(-z)) (z ↦ -(s fz(-z))) h = s · lowerTrace f fz h`.

## Relations

The proposition and the two formulas `Breakdown.CertCell.Bridge.upperTrace` and
`Breakdown.CertCell.Bridge.lowerTrace` are defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`. The theorem is used in
`NavierStokes.Unforced.CertCell.CellLayerJunctions`.

## What stays open

Nothing: the identity is proved for all functions, without a hypothesis.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

/-- The reflection `z ↦ -z` turns the trace formula from above into the trace formula from below.
For all `f, fz : ℝ → ℂ`, all real `h` and all complex `s`, `upperTrace (fun z => s * f (-z)) (fun z
=> -(s * fz (-z))) h = s * lowerTrace f fz h`. This is the proposition `TraceFlipHolds`. -/
theorem traceFlip : TraceFlipHolds := by
  intro f fz h s
  unfold upperTrace lowerTrace
  have key : (fun z : ℝ => -(s * fz (-z)) * ((1 - z / h : ℝ) : ℂ) - s * f (-z) / (h : ℂ))
      = fun z : ℝ => -(s * (fz (-z) * ((1 + (-z) / h : ℝ) : ℂ) + f (-z) / (h : ℂ))) := by
    funext z
    push_cast
    ring
  rw [key, intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun w : ℝ => fz w * ((1 + w / h : ℝ) : ℂ) + f w / (h : ℂ)),
    neg_zero]

end Bridge

end CertCell

end Breakdown
