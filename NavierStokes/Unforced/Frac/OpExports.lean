/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.OpRemainder
public import NavierStokes.Unforced.Frac.OpNormalizer
public import NavierStokes.Unforced.Frac.OpIntegrable
public import NavierStokes.Unforced.Frac.OpSymbolScalar
public import NavierStokes.Unforced.Frac.OpCovariance
public import NavierStokes.Unforced.Frac.OpRemainderTransform
public import NavierStokes.Unforced.Frac.OpRemainderProduct
public import NavierStokes.Unforced.Frac.OpSymbolExchange
public import NavierStokes.Unforced.Frac.OpSymbol
public import NavierStokes.Unforced.Frac.OpSymmetry
public import NavierStokes.Unforced.Frac.OpSymmetryRapid

/-!
# The properties of the operator `(-Δ)^α`, closed

## Motivation

The modules `Op*` of the folder prove the properties of `fractionalPowerAt α` one implication
at a time. This module feeds the implications into each other and exports five statements
without hypotheses. It serves the whole analogue with fractional dissipation
(question `unforced`). The cell layer of the unforced equations also reaches it.

## The idea

Each theorem is one application. The remainder bound gives the integrability of the kernel
times the remainder. The transform of the remainder and the integrability on the product give
the exchange of the Fourier transform with the integral over `z`. The exchange, the scalar
integral and the normalizer give the symbol. The remainder bound and the integrability give
the two symmetry statements.

## Main results

* **all** `Breakdown.remainderIntegrable`: `RemainderIntegrableStatement`: for `1 < α < 3/2`
  and a smooth `v` that is square integrable or bounded, `z ↦ |z|^{-(3+2α)} R_v(x, z)` is
  integrable for every `x`, where `R_v` is the second-order remainder.
* **all** `Breakdown.symbol`: `SymbolStatement`: for `1 < α < 3/2` and a Schwartz field `φ`,
  the Fourier transform of `(-Δ)^α φ` at `ξ` is `(2π|ξ|)^{2α}` times that of `φ`.
* **all** `Breakdown.symbolExchange`: `SymbolExchangeStatement`: the same transform is `c_α⁻¹`
  times the integral over `z` of `symbolIntegrand α ξ z`, times the transform of `φ`.
* **all** `Breakdown.symmetryCompact`: `SymmetryCompactStatement`: for `1 < α < 3/2`, a smooth
  `v` that is square integrable or bounded and a smooth `φ` with compact support, both
  pairings are integrable and `∫ (-Δ)^α v · φ = ∫ v · (-Δ)^α φ`.
* **all** `Breakdown.symmetryRapid`: `SymmetryRapidStatement`: the same for a smooth `v` with
  bounded derivatives up to order three and a Schwartz field `φ`.

## Relations

The module imports the eleven modules `NavierStokes.Unforced.Frac.OpRemainder` to
`NavierStokes.Unforced.Frac.OpSymmetryRapid` and applies their end theorems. Its statements
are used by `NavierStokes.Unforced.Frac.NNiceField`, `NavierStokes.Unforced.Frac.PWeak`,
`NavierStokes.Unforced.Frac.SpaceLocalization`, `NavierStokes.Unforced.Frac.SpaceExports`, the
torus modules of the folder and the folders `FracCert` and `FracCell`.

## What stays open

Nothing: the five statements are proved without hypotheses, for `1 < α < 3/2`.
-/

@[expose] public section

namespace Breakdown

theorem remainderIntegrable : RemainderIntegrableStatement := remainderIntegrable_of remainderBound

theorem symbolExchange : SymbolExchangeStatement :=
  symbolExchange_of remainderTransform remainderProductIntegrable

theorem symbol : SymbolStatement := symbol_of symbolExchange (symbolScalar normalizer) normalizer

theorem symmetryCompact : SymmetryCompactStatement :=
  symmetryCompact_of remainderBound remainderIntegrable

theorem symmetryRapid : SymmetryRapidStatement :=
  symmetryRapid_of remainderBound remainderIntegrable

end Breakdown
