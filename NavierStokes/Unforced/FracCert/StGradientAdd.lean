/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs

/-!
# Statement: the sum of two gradient fields is a gradient field

## Motivation

The equations of the steady certificate hold up to gradient fields, and the proofs add such
fields. This module states that the class is closed under addition, as a proposition that the
proofs can take as a hypothesis. It serves the step "a certificate gives a weak rotating
profile" of the analogue with fractional dissipation (question `unforced`); the cell chain
reaches the module too.

## The idea

A gradient field `Q` in the sense of the certificate has a potential `q` with `q²` and `|Q|²`
locally integrable, `Q` measurable, and `∫ ∂ⱼφ q = -∫ φ Qⱼ` for all test functions. The sum of
two such fields has the sum of the potentials as a potential; the only point to check is the
local square integrability of the sum.

## Main results

The module has one definition.

* **definition** `Breakdown.SteadyCert.GradientAddStatement`: if `Q` and `R` are gradient
  fields, then `Q + R` is a gradient field.

## Relations

`IsGradientField` is defined in `NavierStokes.Unforced.FracCert.Defs`. The proposition is
proved in `NavierStokes.Unforced.FracCert.GradientAdd` and is a hypothesis of
`Breakdown.SteadyCert.aprioriBound` and `Breakdown.SteadyCert.heldExists`.

## What stays open

Nothing is claimed here: the module only states one proposition.
-/

@[expose] public section

namespace Breakdown.SteadyCert

def GradientAddStatement : Prop :=
  ∀ Q R : Space → Space, IsGradientField Q → IsGradientField R → IsGradientField (fun y => Q y + R y)

end Breakdown.SteadyCert
