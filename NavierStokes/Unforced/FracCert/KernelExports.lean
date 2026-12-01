/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.KernelPiece
public import NavierStokes.Unforced.FracCert.KernelDyadicPiece
public import NavierStokes.Unforced.FracCert.KernelDyadicPieceFarBound

/-!
# The bound for the dyadic pieces of a homogeneous multiplier, without hypotheses

## Motivation

The bound for one dyadic piece is proved in two modules, each from a proposition on kernels.
This module puts them together so that the chain can use the bound with no hypothesis left. It
serves the decay of the profile in the step "a weak rotating profile is a profile" of the
analogue with fractional dissipation (question `unforced`).

## The idea

The kernel of a smooth symbol supported in a ring decays faster than every power
(`pieceKernel`). This gives the far bound (`farPieceBound`), and both give the bound for all
ranges (`dyadicPieceBound_of_far`).

## Main results

* **general lemma** `Breakdown.FracCert.dyadicPieceBound`: `DyadicPieceBoundStatement` holds. For
  `d ≥ 0`, `0 < β < 3`, a homogeneous symbol `σ` of degree `d`, a ring cutoff `θ`, `f` with
  `IsWeightedSmooth f β` and each `n` there is `C` such that, for all `l` and all `|x| ≥ 2`,
  the derivative of order `n` of `kernelConv (dyadicKernel σ θ d l) f` at `x` is at most
  `C 2^{(d+n+β) l}` if `2ˡ |x| ≤ 1`, and otherwise at most `C` times
  `2^{(d-2(⌈d⌉+1)) l} |x|^{-(β+n+2(⌈d⌉+1))} + 2^{(d-1-⌈d⌉) l} |x|^{-(1+β+⌈d⌉+n)}`.

## Relations

The proof is one line from `Breakdown.FracCert.pieceKernel`
(`NavierStokes.Unforced.FracCert.KernelPiece`), `Breakdown.FracCert.farPieceBound`
(`NavierStokes.Unforced.FracCert.KernelDyadicPieceFarBound`) and
`Breakdown.FracCert.dyadicPieceBound_of_far` (`NavierStokes.Unforced.FracCert.KernelDyadicPiece`).
`NavierStokes.Unforced.FracCert.Main` passes it to `Breakdown.FracCert.homogeneousMultiplier_of`.

## What stays open

Nothing: the statement has no hypothesis.
-/

@[expose] public section

namespace Breakdown.FracCert

theorem dyadicPieceBound : DyadicPieceBoundStatement :=
  dyadicPieceBound_of_far pieceKernel (farPieceBound pieceKernel)

end Breakdown.FracCert
