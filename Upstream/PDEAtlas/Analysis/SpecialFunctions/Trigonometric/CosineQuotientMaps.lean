/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Calculus

/-!
# The quotient by `cos β` under a change of the coefficients

## Motivation

A certificate compares a table with real coefficients with a table of rational data, and it
bounds the change of a factor by the norm of the table of the change of the data. Both steps
need that the operations on tables commute with a map of the coefficients and are additive.
PDEAtlas has this for the quotient by `sin β`. Does it hold for the quotient by `cos β`?

## The idea

Yes. Each coefficient of `divCosβ p` is a fixed integer combination of the coefficients of
`p`, so a ring homomorphism passes through it, and the combination of a sum is the sum of the
combinations.

## Main results

* `TrigPoly2.divCosβ_add` (scope: all tables over a field): `divCosβ` is additive.
* `TrigPoly2.map_divCosβ` (all tables, all ring homomorphisms of fields): `divCosβ` commutes
  with a map of the coefficients.

## Relations

These are the twins of PDEAtlas's `TrigPoly2.divSinβ_add` and `TrigPoly2.map_divSinβ`, next
to which they belong. The certificate of the eigenpair residual of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.66)) uses them for the three quotients by `cos β` of the later columns
(`EigenResidual.ExactTables`).

## What stays open

Nothing here.
-/

@[expose] public section

namespace PDE.Analysis.TrigPoly2

open Finset

variable {Mβ Mθ : ℕ} {R : Type} [Field R]

/-- The operation `divCosβ` is additive on all tables:
`divCosβ (p + q) = divCosβ p + divCosβ q`. -/
theorem divCosβ_add (p q : TrigPoly2 Mβ Mθ R) : divCosβ (p + q) = divCosβ p + divCosβ q := by
  ext i j k l
  simp only [divCosβ, coeff_add, coeffN_add, mul_add, sum_add_distrib]

/-- Mapping the coefficients by a ring homomorphism `f` commutes with the quotient by `cos β`:
`(divCosβ p).map f = divCosβ (p.map f)`, for all tables. -/
theorem map_divCosβ {S : Type} [Field S] (f : R →+* S) (p : TrigPoly2 Mβ Mθ R) :
    (divCosβ p).map f = divCosβ (p.map f) := by
  ext i j n l
  change f ((divCosβ p).coeff i j n l) = (divCosβ (p.map f)).coeff i j n l
  simp only [divCosβ, coeffN_map]
  simp

end PDE.Analysis.TrigPoly2
