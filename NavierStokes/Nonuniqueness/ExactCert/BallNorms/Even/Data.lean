/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.NormTable.Programs
public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import CAS.Numerics.Tactic
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.Ball.NormTable.Programs
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The narrow table of the squared norms of the even ball modes

## Motivation

The diagonal matrix `B` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) holds the
energies of the `1257` even Bessel fields. Level 8 knows their squared norms to a relative width
of `4.6·10⁻⁶` at worst, which is wide against the bound `2.8·10⁻⁷` of (4.76). Which two numbers
enclose each squared norm more narrowly?

## The idea

The enclosure of level 8 is evaluated on the root interval of half width `2⁻⁴⁸` in place of
`2⁻³²`, and its two ends are rounded outward to the grid `2⁻⁶⁴`. Lean computes the two tables when
this module is elaborated; the kernel checks them in the shards.

## Main results

* `evenNormLoLit`, `evenNormHiLit`, `evenNormLo`, `evenNormHi`, `evenNormOk` (definitions; one
  example, the even sector).

## Relations

`normLoAt`, `normHiAt`, `normCheckAt` (`Exact/Ball/NormTable/Programs.lean`); level 8's
`evenRadialMode` (`Ball/RadialModeData.lean`) and its tables `evenCapMlo`, `evenCapMhi` of the
same norms on the grid `2⁻⁴⁰`. The shards are `Rows*`, the theorems are in `All.lean`.

## What stays open

Nothing here: the entries are checked elsewhere. Written by
`Computation/Exact/generate-ball-norms.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.NormTable

/-- The lower bounds of the squared norms of the even modes on the grid `2 ^ (-64)`, in slots of
`104` bits, computed during elaboration. -/
def evenNormLoLit : ℕ := computed_nat% (packSlots 104 1257 fun a ↦
  normLoAt 48 64 (evenRadialMode a).kind (evenRadialMode a).degree
    (evenRadialMode a).numerator)

/-- The upper bounds of the squared norms of the even modes on the grid `2 ^ (-64)`, in slots of
`104` bits, computed during elaboration. -/
def evenNormHiLit : ℕ := computed_nat% (packSlots 104 1257 fun a ↦
  normHiAt 48 64 (evenRadialMode a).kind (evenRadialMode a).degree
    (evenRadialMode a).numerator)

/-- The lower bound of the squared norm of the even mode `a`, times `2 ^ 64`. -/
def evenNormLo (a : ℕ) : ℕ := slot 104 a evenNormLoLit

/-- The upper bound of the squared norm of the even mode `a`, times `2 ^ 64`. -/
def evenNormHi (a : ℕ) : ℕ := slot 104 a evenNormHiLit

/-- The check of the two stored bounds of the even mode `a`, through the root interval of half
width `2 ^ (-48)`. -/
def evenNormOk (a : ℕ) : Bool :=
  normCheckAt 48 64 (evenRadialMode a).kind (evenRadialMode a).degree
    (evenRadialMode a).numerator
    (evenNormLo a) (evenNormHi a)

end NavierStokes.Nonuniqueness.Exact.November
