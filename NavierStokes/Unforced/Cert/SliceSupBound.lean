/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.SupBoundHalfSsp
import PDE.Analysis.Complex.Definitions

/-!
# The pointwise bound of the velocity of a slice, as a node

The velocity of one time slice is bounded pointwise by the norms of its gradient and of its second
derivative, and the bound of the nonlinear term takes this fact as a node.
`Breakdown.Cert.sliceSupBoundHolds_of` derives the node `SliceSupBoundHolds` from
`GraphClosedHolds`: for every `q` in `XBar` and almost every `y`, `|velocity (gradPart q)(y)|² ≤
(1/(2π)) ‖gradPart q‖ ‖secondPart q‖`. The proof is `Breakdown.Cert.sq_le_of_halfSsp` applied to the
two parts of `q`, and `Breakdown.certificate_orbit_proved` passes the node to the assembly, as a
hypothesis of `ProductBoundHolds`.

## Motivation

The bound of the nonlinear term uses that the velocity of one time slice is bounded
pointwise by the norms of its gradient and of its second derivative. This module states that
fact for an element of `XBar`, in the form of the node `SliceSupBoundHolds`. It serves the
step "the nonlinear term" of the fixed point of a certificate (question `unforced`), in the
chains certificate and cell.

## The idea

For `q` in `XBar` the second part is `2π|ξ|` times the gradient part on the Fourier side;
this is `GraphClosedHolds`. For such a pair `Breakdown.Cert.sq_le_of_halfSsp` gives the
bound. In the usual notation it is `‖v‖²_{L∞} ≤ (1/2π) ‖∇v‖_{L²} ‖Δv‖_{L²}`.

## Main results

* **all** `Breakdown.Cert.sliceSupBoundHolds_of`: from `GraphClosedHolds`, the proposition
  `SliceSupBoundHolds`: for every `q` in `XBar` and almost every `y`,
  `|velocity (gradPart q)(y)|² ≤ (1/(2π)) ‖gradPart q‖ ‖secondPart q‖`.

The module has this one declaration.

## Relations

The proof applies `Breakdown.Cert.sq_le_of_halfSsp` of
`NavierStokes.Unforced.Cert.SupBoundHalfSsp`. `NavierStokes.Unforced.Cert.Main` and
`NavierStokes.Unforced.Cert.ExtendedMain` pass the result to
`Breakdown.Cert.productBoundHolds_of`.

## What stays open

`GraphClosedHolds` is a hypothesis here; `NavierStokes.Unforced.Cert.HalfOrderGraphMem` proves
it. Nothing else is assumed.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.Cert

/-- `GraphClosedHolds` implies `SliceSupBoundHolds`. The latter says that for every `q` in `XBar`
and almost every `y`, `|velocity (gradPart q)(y)|² ≤ (1/(2π)) ‖gradPart q‖ ‖secondPart q‖`.
`GraphClosedHolds` says that the second part of every `q` in `XBar` is `2π|ξ|` times its gradient
part in frequency (`IsHalfSspOf`). -/
theorem sliceSupBoundHolds_of (h : GraphClosedHolds) : SliceSupBoundHolds :=
  fun q => sq_le_of_halfSsp (gradPart q) (secondPart q) (h q)

end Breakdown.Cert
